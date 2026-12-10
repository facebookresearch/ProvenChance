-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Continuous.Source
@[expose] public section

namespace Stochastic.ContinuousAlgorithmNativeReference
open ContinuousSampling
open ContinuousSampling.Algorithm

def rateTwo : PositiveParameter := ⟨2,by norm_num⟩
def normalParameters : LocationScaleQuantile.Parameters := ⟨0,⟨1,by norm_num⟩⟩
def shiftedParameters : LocationScaleQuantile.Parameters := ⟨13/4,⟨1/2,by norm_num⟩⟩
def exponential : Distribution := .exponential rateTwo
def normal : Distribution := .gaussian normalParameters
def laplace : Distribution := .laplace normalParameters
def shiftedNormal : Distribution := .gaussian shiftedParameters
def shiftedLaplace : Distribution := .laplace shiftedParameters

def negative (value : Float) : Bool := value.toBits >>> 63 == 1

def adaptivePair : Algorithm (List UInt64) := do
  let first ← ieeeSample[normal]
  let second ← ieeeSample[if negative first then exponential else shiftedLaplace]
  return [first.toBits,second.toBits]

theorem adaptivePair_budget : Budget adaptivePair 2 := by
  unfold adaptivePair
  apply budget_bind (second := 1) (draw_budget normal)
  intro value
  exact budget_map (draw_budget _) (fun second => [value.toBits,second.toBits])

def earlyStop : Algorithm (List UInt64) := do
  let first ← ieeeSample[laplace]
  if negative first then return [first.toBits]
  else
    let second ← ieeeSample[shiftedNormal]
    return [first.toBits,second.toBits]

theorem earlyStop_budget : Budget earlyStop 2 := by
  unfold earlyStop
  apply budget_bind (second := 1) (draw_budget laplace)
  intro value
  split
  · exact Budget.pure [value.toBits] 1
  · exact budget_map (draw_budget shiftedNormal) (fun second => [value.toBits,second.toBits])

def iidThree : Algorithm (List UInt64) :=
  (Algorithm.iid 3 exponential).map (fun values => List.ofFn (fun i => (values i).toBits))

theorem iidThree_budget : Budget iidThree 3 :=
  budget_map (budget_iid 3 exponential) _

def adaptiveStep (state : List UInt64) : Algorithm (List UInt64) := do
  let value ← ieeeSample[if state.length % 2 == 0 then shiftedLaplace else exponential]
  return state ++ [value.toBits]

theorem adaptiveStep_budget (state : List UInt64) : Budget (adaptiveStep state) 1 :=
  budget_map (draw_budget _) (fun value => state ++ [value.toBits])

def iterateThree : Algorithm (List UInt64) := Algorithm.iterate 3 adaptiveStep []

theorem iterateThree_budget : Budget iterateThree 3 := by
  simpa only [iterateThree, Nat.mul_one] using budget_iterate 3 adaptiveStep 1 adaptiveStep_budget []

/-- Deterministic replay of the actual compiled finite choices. A word outside
the declared finite draw range is an error, as is tape exhaustion. -/
def wordReplay {α : Type} : Program α → List UInt64 → Except String (α × List UInt64)
  | .pure value, words => .ok (value,words)
  | .draw _ _ _, [] => .error "compiled continuous word tape exhausted"
  | .draw bound _ next, word::words =>
      if h : word.toNat < bound then wordReplay (next ⟨word.toNat,h⟩) words
      else .error "compiled continuous word is outside the finite draw range"

def zero : EntropyVector.Words 4 := ![0,0,0,0]
def quarter : EntropyVector.Words 4 := ![0,0,0,4611686018427387904]
def half : EntropyVector.Words 4 := ![0,0,0,9223372036854775808]
def threeQuarters : EntropyVector.Words 4 := ![0,0,0,13835058055282163712]

structure Fixture where
  label : String
  program : Algorithm (List UInt64)
  count : Nat
  budget : Budget program count
  chunks : Chunks count
  expected : List UInt64
  reads : Nat

def oneDraw : Algorithm (List UInt64) := (draw exponential).map (fun value => [value.toBits])
theorem oneDraw_budget : Budget oneDraw 1 := budget_map (draw_budget exponential) _

def twoPlan : UniformPlan 2 := ⟨by decide,by decide⟩
def threePlan : UniformPlan 3 := ⟨by decide,by decide⟩

def mixedPair : Algorithm (List UInt64) := do
  let choice ← finiteSample[twoPlan]
  let value ← ieeeSample[if choice.val = 0 then normal else laplace]
  return [UInt64.ofNat choice.val,value.toBits]

theorem mixedPair_budget : Budget mixedPair 2 := by
  unfold mixedPair
  apply budget_bind (second := 1) (uniform_budget twoPlan)
  intro choice
  exact budget_map (draw_budget _) (fun value => [UInt64.ofNat choice.val,value.toBits])

def continuousThenFinite : Algorithm (List UInt64) := do
  let value ← ieeeSample[normal]
  let choice ← finiteSample[threePlan]
  return [value.toBits,UInt64.ofNat choice.val]

theorem continuousThenFinite_budget : Budget continuousThenFinite 2 := by
  unfold continuousThenFinite
  apply budget_bind (second := 1) (draw_budget normal)
  intro value
  exact budget_map (uniform_budget threePlan) (fun choice => [value.toBits,UInt64.ofNat choice.val])

def finiteThree : Algorithm (List UInt64) :=
  (drawUniform threePlan).map (fun choice => [UInt64.ofNat choice.val])

theorem finiteThree_budget : Budget finiteThree 1 := budget_map (uniform_budget threePlan) _

/-- Constants come from the retained 320/420-digit sampler reference file.
They are numerical regression inputs, not extra mathematical axioms. -/
def fixtures : List Fixture := [
  ⟨"pure without entropy",.pure [17],0,Budget.pure [17] 0,Fin.elim0,[17],0⟩,
  ⟨"pure leaves all budget unused",.pure [17],4,Budget.pure [17] 4,
    ![quarter,half,threeQuarters,zero],[17],0⟩,
  ⟨"one draw rejected ticket",oneDraw,1,oneDraw_budget,![zero],[0],1⟩,
  ⟨"one draw quarter",oneDraw,1,oneDraw_budget,![quarter],[4594350439787715474],1⟩,
  ⟨"one draw half",oneDraw,1,oneDraw_budget,![half],[4599914934686071279],1⟩,
  ⟨"one draw three quarters",oneDraw,1,oneDraw_budget,![threeQuarters],[4604418534313441775],1⟩,
  ⟨"adaptive negative branch",adaptivePair,2,adaptivePair_budget,![quarter,threeQuarters],
    [13827622519975348809,4604418534313441775],2⟩,
  ⟨"adaptive positive branch",adaptivePair,2,adaptivePair_budget,![threeQuarters,quarter],
    [4604250483120573001,4613720353848473794],2⟩,
  ⟨"adaptive zero branch",adaptivePair,2,adaptivePair_budget,![zero,half],
    [0,4614500768194494464],2⟩,
  ⟨"early return leaves one chunk unused",earlyStop,2,earlyStop_budget,![quarter,threeQuarters],
    [13827790571168217583],1⟩,
  ⟨"early return continuation",earlyStop,2,earlyStop_budget,![threeQuarters,quarter],
    [4604418534313441775,4613741360247582391],2⟩,
  ⟨"early return zero continuation",earlyStop,2,earlyStop_budget,![zero,half],
    [0,4614500768194494464],2⟩,
  ⟨"IID three chronological draws",iidThree,3,iidThree_budget,![quarter,half,threeQuarters],
    [4594350439787715474,4599914934686071279,4604418534313441775],3⟩,
  ⟨"IID rejected tickets",iidThree,3,iidThree_budget,![zero,zero,zero],[0,0,0],3⟩,
  ⟨"state-dependent iteration",iterateThree,3,iterateThree_budget,![quarter,half,threeQuarters],
    [4613720353848473794,4599914934686071279,4615281182540515134],3⟩,
  ⟨"state-dependent rejected tickets",iterateThree,3,iterateThree_budget,![zero,zero,zero],[0,0,0],3⟩,
  ⟨"finite choice selects Gaussian",mixedPair,2,mixedPair_budget,![zero,quarter],
    [0,13827622519975348809],2⟩,
  ⟨"finite choice selects Laplace",mixedPair,2,mixedPair_budget,![![1,0,0,0],threeQuarters],
    [1,4604418534313441775],2⟩,
  ⟨"Gaussian then finite choice one",continuousThenFinite,2,continuousThenFinite_budget,
    ![quarter,quarter],[13827622519975348809,1],2⟩,
  ⟨"Gaussian then finite choice two",continuousThenFinite,2,continuousThenFinite_budget,
    ![threeQuarters,half],[4604250483120573001,2],2⟩,
  ⟨"finite three zero",finiteThree,1,finiteThree_budget,![zero],[0],1⟩,
  ⟨"finite three high word quarter",finiteThree,1,finiteThree_budget,![quarter],[1],1⟩,
  ⟨"finite three high word half",finiteThree,1,finiteThree_budget,![half],[2],1⟩,
  ⟨"finite three high word three quarters",finiteThree,1,finiteThree_budget,![threeQuarters],[0],1⟩,
  ⟨"finite three low word one",finiteThree,1,finiteThree_budget,![![1,0,0,0]],[1],1⟩,
  ⟨"finite three complete maximum words",finiteThree,1,finiteThree_budget,
    ![![18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]],[0],1⟩]

def ensure (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

def checkFixture (fixture : Fixture) : IO Unit := do
  let replayed := replay fixture.program fixture.count fixture.budget fixture.chunks
  ensure (replayed == fixture.expected) s!"Continuous replay changed bits: {fixture.label}"
  let words := (List.ofFn fixture.chunks).flatMap (fun chunk => List.ofFn chunk)
  let .ok (compiled,unused) := wordReplay (compile fixture.program) words
    | throw (IO.userError s!"Compiled continuous program failed: {fixture.label}")
  ensure (compiled == fixture.expected) s!"Continuous compilation changed bits: {fixture.label}"
  ensure (unused.length+fixture.reads*4 == words.length)
    s!"Compiled continuous program changed its word consumption: {fixture.label}"
  let .ok (pureValue,pureRemaining) := runPure fixture.program
      (List.ofFn (fun i => EntropyVector.encode (fixture.chunks i)))
    | throw (IO.userError s!"Pure byte reader failed: {fixture.label}")
  ensure (pureValue == fixture.expected && pureRemaining.length+fixture.reads == fixture.count)
    s!"Pure reader refinement changed its value or consumption: {fixture.label}"
  let calls ← IO.mkRef (0 : Nat)
  let value ← runFromSource fixture.program (fun request => do
    ensure (request.toNat == 32) "Continuous algorithm requested an incorrect chunk size"
    let index ← calls.get
    if h : index < fixture.count then
      calls.modify (·+1)
      return EntropyVector.encode (fixture.chunks ⟨index,h⟩)
    else throw (IO.userError "Continuous algorithm read beyond its proved budget"))
  ensure (value == fixture.expected && (← calls.get) == fixture.reads)
    s!"Continuous source execution changed its bits or read count: {fixture.label}"
  IO.println s!"  PASS Continuous algorithm: {fixture.label}; replay, compiled choices, IO and read count"

def checkFailuresFor (program : Algorithm (List UInt64)) (label : String) : IO Unit := do
  for badSize in [31,33] do
    for badIndex in [0,1] do
      let calls ← IO.mkRef (0 : Nat)
      let failed ← try
        let _ ← runFromSource program (fun request => do
          ensure (request.toNat == 32) "Continuous malformed reader request changed"
          let index ← calls.get
          calls.modify (·+1)
          if index == badIndex then return ByteArray.mk (Array.replicate badSize 0)
          else return EntropyVector.encode quarter)
        Pure.pure false
      catch error => Pure.pure (error.toString == "seed entropy source must return exactly 32 bytes")
      ensure (failed && (← calls.get) == badIndex+1) "Continuous malformed source did not abort immediately"
  for badIndex in [0,1] do
    let calls ← IO.mkRef (0 : Nat)
    let failed ← try
      let _ ← runFromSource program (fun _ => do
        let index ← calls.get
        calls.modify (·+1)
        if index == badIndex then throw (IO.userError "continuous injected reader failure")
        return EntropyVector.encode quarter)
      Pure.pure false
    catch error => Pure.pure (error.toString == "continuous injected reader failure")
    ensure (failed && (← calls.get) == badIndex+1) "Continuous source failure was swallowed or execution continued"
  ensure ((runChunks 0 program Fin.elim0).isNone) "Unchecked continuous replay concealed insufficient fuel"
  let exhausted := match wordReplay (compile program) [] with
    | .error _ => true
    | .ok _ => false
  ensure exhausted "Compiled continuous replay concealed tape exhaustion"
  IO.println s!"  PASS {label} algorithm failures: four malformed reads, two reader exceptions, unchecked fuel and compiled tape exhaustion"


def checkUniformBoundaries : IO Unit := do
  ensure ((UniformPlan.checked 0).isNone) "Finite sampler accepted empty support"
  ensure ((UniformPlan.checked (2^127+1)).isNone) "Finite sampler accepted an unsupported cardinality"
  let plan : UniformPlan (2^127) := ⟨by positivity,le_rfl⟩
  let words : EntropyVector.Words 4 :=
    ![18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615]
  let calls ← IO.mkRef (0 : Nat)
  let value ← runFromSource (drawUniform plan) (fun request => do
    ensure (request.toNat == 32) "Finite sampler request changed"
    calls.modify (·+1)
    return EntropyVector.encode words)
  ensure (value.val == 2^127-1 && (← calls.get) == 1) "Maximum finite cardinality changed its native result"
  let .ok (pureValue,remaining) := runPure (drawUniform plan) [EntropyVector.encode words]
    | throw (IO.userError "Maximum finite cardinality pure reader failed")
  ensure (pureValue.val == value.val && remaining.isEmpty) "Maximum finite cardinality pure reader disagreed"
  IO.println "  PASS Continuous finite boundaries: empty/oversized support rejected; maximum support preserves 127 bits and one read"

def run : IO Unit := do
  let output ← IO.getStdout
  for fixture in fixtures do
    checkFixture fixture
    output.flush
  checkFailuresFor adaptivePair "Continuous"
  checkFailuresFor mixedPair "Mixed"
  checkUniformBoundaries
  IO.println s!"{fixtures.length}/26 Continuous algorithm fixtures and 16 failure cases passed"

end Stochastic.ContinuousAlgorithmNativeReference

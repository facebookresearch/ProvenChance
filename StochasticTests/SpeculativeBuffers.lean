-- Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
module
public import Stochastic.Sampling.Speculative.Source
@[expose] public section
namespace SpeculativeExtraNativeReference
open Stochastic

def observe {M : Nat} (result : Option (Speculative.Outcome M)) : Option (Nat × Nat × Bool) :=
  result.map (fun value => (value.draft.val,value.output.val,value.accepted))

def sharedBuffer (name : String) (offset : Nat) (key : Array Nat)
    (expected : Array (Option (Nat × Nat × Bool) × Nat)) (requests finalOffset : Nat) : IO Unit := do
  let p : Vector Float 3 := #v[1,2,4]
  let q : Vector Float 3 := #v[4,1,2]
  let plan ← match Speculative.prepareFloat p q 64 with
    | none => throw (IO.userError "shared-buffer profile rejected")
    | some p => pure p.toPlan
  if ho : offset<65 then
    let initial := if offset==64 then 0 else 1
    let position ← IO.mkRef initial
    let reader := fun requested : USize => do
      unless requested.toNat==8 do throw (IO.userError "shared-buffer request size differs")
      let i ← position.get
      if hi : i<key.size then
        position.set (i+1)
        pure (Entropy.encode (UInt64.ofNat key[i]))
      else throw (IO.userError "shared-buffer source unexpectedly exhausted")
    let first ← match key[0]? with
      | none => throw (IO.userError "empty shared-buffer key")
      | some word => pure word
    let mut buffer : BitProgram.Buffer := ⟨UInt64.ofNat first,⟨offset,ho⟩,7⟩
    for (value,cost) in expected do
      let result ← plan.fromSource reader buffer
      unless observe result.1.1==value && result.1.2==cost do throw (IO.userError "sequential DDG reference differs")
      buffer := result.2
    unless (← position.get)==initial+requests && buffer.requests==7+requests && buffer.offset.val==finalOffset do
      throw (IO.userError "shared buffer or consumed-prefix accounting differs")
    IO.println s!"speculative-buffer {name}"
  else throw (IO.userError "invalid shared-buffer fixture")

def denseVocabulary : IO Unit := do
  let p : Vector Float 150000 := Vector.replicate 150000 1
  let plan ← match Speculative.prepareFloat p p 64 with
    | none => throw (IO.userError "dense vocabulary profile rejected")
    | some p => pure p.toPlan
  let calls ← IO.mkRef (0 : Nat)
  let result ← plan.fromSource (fun requested => do
    unless requested.toNat==8 do throw (IO.userError "dense vocabulary entropy size differs")
    calls.modify (·+1)
    pure (Entropy.encode 0))
  unless observe result.1.1==some (0,0,true) && result.1.2==18 && result.2.offset.val==18 &&
      result.2.requests==1 && (← calls.get)==1 do throw (IO.userError "dense categorical DDG reference differs")
  IO.println "speculative-dense vocabulary-150000-uniform cost=18"

def batch0 : IO Unit := do
  sharedBuffer "partial-0-0" 0 #[2012534056453434308,15027336724289448471,2738269447618305133,4962478468445561436,10331244724541450025,10509674903437283069,2731426288683650396,5624706145572500671] #[((some (0,2,false)),2),((some (2,2,true)),2),((some (0,2,false)),2)] 0 6
  sharedBuffer "partial-0-1" 0 #[16432857432454433539,14047561174939341639,7375674306261149482,13581596097031016640,8765538165472813609,12151065679275043899,13774699486191945206,11867175726534589549] #[((some (1,1,true)),3),((some (0,2,false)),2),((some (0,2,false)),2)] 0 7
  sharedBuffer "partial-0-2" 0 #[3635007973565456035,6071139564091807722,1968693261510106861,2134023180585066039,10342884048913827743,8958588938778589734,11080242188176875429,6275462001616867798] #[((some (1,1,true)),3),((some (0,2,false)),2),((some (2,2,true)),2)] 0 7
  sharedBuffer "partial-0-3" 0 #[7259428891997474411,11350280286998477198,3126596811964739055,4706094080985329624,12599997646839883920,9377451533391556560,16320647632773821252,5065071200795010885] #[((some (1,1,true)),3),((some (2,2,true)),2),((some (1,1,true)),3)] 0 8
  sharedBuffer "partial-0-4" 0 #[10082327198109508073,13397185452841586860,7190676535791193732,8669228816846184270,2659414038258153808,11317806628828795685,10995255898087557144,16690147263931337235] #[((some (2,2,true)),2),((some (0,0,true)),3),((some (2,2,true)),5)] 0 10
  sharedBuffer "partial-0-5" 0 #[5710988858460490249,2852375044020321150,12787903677663935021,255500833879947634,2194415649392226116,8697822604802977389,4802613430588950724,219512260501457929] #[((some (2,2,true)),2),((some (0,0,true)),3),((some (0,2,false)),2)] 0 7
  sharedBuffer "partial-17-0" 17 #[7676832557062179144,5273645003407068533,11262037606512845908,6260972782954886515,13747824716839203002,7640510663512190275,1687213288016151368,1478340402770696488] #[((some (0,2,false)),2),((some (1,1,true)),3),((some (2,2,true)),5)] 0 27
  sharedBuffer "partial-17-1" 17 #[11783140036751189879,8332655008541051125,3320639031569167778,3154313417828566423,14788351416136970529,9606679001290651981,11611824385269442724,12732189097783727678] #[((some (0,1,false)),3),((some (1,1,true)),3),((some (0,0,true)),3)] 0 26
  sharedBuffer "partial-17-2" 17 #[14432568148128420039,1311000029170355866,3679702435816520499,7031078844550968989,16803303030183669496,8414729555250022226,7433487889066166887,9021075185435560371] #[((some (0,2,false)),5),((some (0,2,false)),5),((some (0,2,false)),2)] 0 29
  sharedBuffer "partial-17-3" 17 #[8303942334753331187,6165448702877816520,84411655668433279,427792215381617174,7369852176609166403,13602627384501081319,772269555755211476,13303341457840592476] #[((some (0,1,false)),3),((some (0,2,false)),2),((some (2,2,true)),2)] 0 24
  sharedBuffer "partial-17-4" 17 #[14635270412438371350,8771857517257406474,8876652152861780448,1123853263469074884,18225558122839025956,9942098440166740968,5002647355282903281,10714067587244633321] #[((some (0,1,false)),3),((some (0,0,true)),3),((some (0,0,true)),3)] 0 26
  sharedBuffer "partial-17-5" 17 #[16523582370949269319,10507145319490164555,11730847732662608565,2877534644787324251,17005323051310530236,13207332056836076853,1092381987809798990,15407150618814898750] #[((some (1,1,true)),3),((some (2,2,true)),2),((some (2,2,true)),2)] 0 24

def batch1 : IO Unit := do
  sharedBuffer "partial-63-0" 63 #[17182409701701696543,7761262780828221494,4433479008027216624,257891258559028831,11109624838582979616,7069538128993397228,5389986465675828937,5383612037478603992] #[((some (2,2,true)),2),((some (1,1,true)),3),((some (1,1,true)),3)] 1 7
  sharedBuffer "partial-63-1" 63 #[3830459828417905249,17248108461380550791,166579058525819587,5334632457936822268,8309714984446360390,4346302377215407408,17498064605287820602,15187653051865993401] #[((some (0,1,false)),3),((some (2,2,true)),2),((some (0,2,false)),2)] 1 6
  sharedBuffer "partial-63-2" 63 #[1149776014572804342,16535760619162646391,4239230692983651963,3974379551351465220,4492495075656981056,2863841161550904474,852465544459792569,8370251246028762029] #[((some (0,1,false)),3),((some (2,2,true)),2),((some (0,1,false)),6)] 1 10
  sharedBuffer "partial-63-3" 63 #[5605860551995827334,16319336026423237398,10030212688893743798,2930098822166622569,324931593653443037,9973194483028150830,17144353512824992404,2975829890913441895] #[((some (0,2,false)),2),((some (1,1,true)),3),((some (2,2,true)),2)] 1 6
  sharedBuffer "partial-63-4" 63 #[11040340229969380626,7551063948674015269,11073585333145052214,13558968521078409286,9031991510764754315,13335916986031014240,7604217661427242996,12563586512411157060] #[((some (1,1,true)),3),((some (2,2,true)),2),((some (0,0,true)),3)] 1 7
  sharedBuffer "partial-63-5" 63 #[14051535821274901090,14032300364909776533,16382186013751776414,763351671886522627,12598140053806182426,7809861377452762133,3442445165886824903,1357390689120830838] #[((some (1,1,true)),3),((some (2,2,true)),2),((some (2,2,true)),2)] 1 6
  sharedBuffer "partial-64-0" 64 #[2542205008885377300,15952094406477661016,7283670238253979711,13480769326541342340,3375967022366055320,12481370732810289618,14532897816684032716,3930395127942834091] #[((some (0,2,false)),2),((some (2,2,true)),2),((some (2,2,true)),2)] 1 6
  sharedBuffer "partial-64-1" 64 #[11036059803351765248,18167348762695706485,12265713568788065332,4522081999846616881,2620497735517242998,8788895730074767379,8290551954013561367,17459330187688026899] #[((some (0,2,false)),2),((some (0,2,false)),2),((some (0,2,false)),2)] 1 6
  sharedBuffer "partial-64-2" 64 #[6729959635465725459,15286190290143118746,4932078024572232511,16388567889166163297,6272872066342154559,11914923605839826069,7809803220733833882,11354992631317605342] #[((some (1,1,true)),3),((some (0,0,true)),3),((some (0,2,false)),2)] 1 8
  sharedBuffer "partial-64-3" 64 #[11031412281744014071,16931318657481282217,5691764700367250793,13508681606073378825,12378469018548973544,7562741811820163322,118580148291820973,8689564439097998248] #[((some (0,1,false)),6),((some (1,1,true)),3),((some (2,2,true)),2)] 1 11
  sharedBuffer "partial-64-4" 64 #[12566540689055238655,13739115126513790826,12091369716086243218,17554516035365519491,887808527319688216,1717219789978544776,2469009396286385543,10703428238093237016] #[((some (0,2,false)),11),((some (2,2,true)),2),((some (0,0,true)),3)] 1 16
  sharedBuffer "partial-64-5" 64 #[17958097357684768835,17879783911695708424,14224179043762176377,2515371528862442910,1094457281344711376,7490829229308425392,6880021580791162511,12634859072459738227] #[((some (1,1,true)),3),((some (0,2,false)),2),((some (0,0,true)),3)] 1 8

def run : IO Unit := do
  batch0
  batch1
  denseVocabulary

end SpeculativeExtraNativeReference

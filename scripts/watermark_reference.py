# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Independent exact-rational reference for the executed detector's bit output."""
from fractions import Fraction as F
from decimal import Decimal,localcontext
from functools import lru_cache
from math import factorial,ceil,nextafter,inf
import struct

D=1<<32

def logarithm_interval(x):
    assert x>0
    scale=(x.numerator//x.denominator).bit_length()-1
    reduced=x/F(1<<scale)
    t=(reduced-1)/(reduced+1)
    center=2*sum((t**j/F(j) for j in range(1,64,2)),F(0))
    radius=2*abs(t)**64/(1-abs(t))
    return center-radius,center+radius,scale

@lru_cache(maxsize=None)
def logarithm_two():
    lo,hi,_=logarithm_interval(F(2))
    # logSeries(2) is unreduced; its transformed argument is 1/3.
    t=F(1,3)
    center=2*sum((t**j/F(j) for j in range(1,64,2)),F(0))
    radius=2*t**64/(1-t)
    return center-radius,center+radius

@lru_cache(maxsize=None)
def score_word(word):
    assert 0<=word<D
    inverse=F(D,D-word)
    lo,hi,scale=logarithm_interval(inverse)
    two_lo,two_hi=logarithm_two()
    lo=max(F(0),lo+scale*two_lo)
    hi=hi+scale*two_hi
    lower=F((lo*(1<<128)).numerator//(lo*(1<<128)).denominator,1<<128)
    with localcontext() as c:
        c.prec=120
        true=-(Decimal(D-word)/Decimal(D)).ln()
        assert Decimal(lo.numerator)/Decimal(lo.denominator)<=true<=Decimal(hi.numerator)/Decimal(hi.denominator)
    return lower

def exp_bounds(x,precision):
    r=-x/(1<<18)
    center=sum((r**j/F(factorial(j)) for j in range(64)),F(0))
    radius=abs(r)**64*F(65,64*factorial(64))
    lower=max(F(0),min(F(1),center-radius))
    upper=max(F(0),min(F(1),center+radius))
    scale=1<<precision
    for _ in range(18):
        a=lower*lower*scale;b=upper*upper*scale
        lower=F(a.numerator//a.denominator,scale)
        upper=min(F(1),F(-(-b.numerator//b.denominator),scale))
    return lower,upper

@lru_cache(maxsize=None)
def gamma_upper(n,x):
    precision=2*ceil(x)+512
    lo,hi=exp_bounds(x,precision)
    term=F(1);polynomial=F(1)
    for j in range(1,n+1):
        term=term*x/j
        polynomial+=term
    return min(F(1),hi*polynomial)

def upward_bits(q):
    assert 0<=q<=1
    f=float(q)
    if F.from_float(f)<q:f=nextafter(f,inf)
    assert F.from_float(f)>=q
    return struct.unpack('<Q',struct.pack('<d',f))[0]

def pvalue(words):
    assert 1<=len(words)<=4096
    score=sum(map(score_word,words),F(0))
    result=gamma_upper(len(words)-1,score)
    threshold=F(2*len(words))
    if score>=threshold:result=min(result,gamma_upper(len(words)-1,threshold))
    bits=upward_bits(result)
    with localcontext() as c:
        c.prec=120
        ideal_score=sum((-(Decimal(D-w)/Decimal(D)).ln() for w in words),Decimal(0))
        term=Decimal(1);poly=Decimal(1)
        for j in range(1,len(words)):
            term=term*ideal_score/Decimal(j);poly+=term
        ideal_tail=(-ideal_score).exp()*poly
        value=struct.unpack('<d',struct.pack('<Q',bits))[0]
        assert Decimal.from_float(value)>=ideal_tail
    return bits

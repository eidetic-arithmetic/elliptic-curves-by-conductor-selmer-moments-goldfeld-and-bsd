"""Portable independent arithmetic smoke checks for the December 26 drafts.

Not a PARI/GP replacement: no conductor/root-number, minimal-model,
ellrank, Cassels--Tate, asymptotic, or global proof audit is performed.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from collections import Counter
from sympy import factorint, isprime, kronecker_symbol

def sqfree(n):
    return all(e == 1 for e in factorint(abs(n)).values())

def symbol(n,p):
    return int(kronecker_symbol(n,p))

def unit_square(d,p):
    return d % 8 == 1 if p == 2 else symbol(d,p)==1

def disc_short(a,b):
    return -16*(4*a**3+27*b**2)

def disc_weier(a1,a2,a3,a4,a6):
    b2 = a1*a1+4*a2
    b4 = 2*a4+a1*a3
    b6 = a3*a3+4*a6
    b8 = a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4
    return -b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6

t=412395958703
n=t*(1+432*t)
assert sqfree(n) and disc_weier(1,0,0,0,t)==-n
assert all(unit_square(-n,p) for p in range(2,32) if isprime(p))
t=7280736694871
r=1+1728*t
assert isprime(t) and sqfree(r) and disc_weier(1,0,0,-36*t,-t)==t*r*r
assert all(unit_square(-t,p) for p in range(2,32) if isprime(p))
for d in range(-31,32):
    if not d or not sqfree(d): continue
    D=d if d%4==1 else 4*d
    for N in (n,t*r*r):
        assert gcd(D,N)==1 and symbol(D,-N)==1
sel=[13,19,29,37,47,53,83]
a=Fraction(25*758537,72239)
t=Fraction(2*758537,72239)
assert a.denominator%7 and a.denominator%11
assert a.numerator*pow(a.denominator,-1,7)%7==2
assert a.numerator*pow(a.denominator,-1,11)%11==4
assert t.numerator*pow(t.denominator,-1,5)%5==1
for x,y in [(0,4),(5,9)]:
    assert y*y==x**3+a*x*x-(12+5*a)*x+16
for x,y in [(2,2*t),(3,3*(t+1))]:
    assert y*y==x**3+(t*t+6*t-2)*x*x-12*t*x
assert [d for d in range(1,1001) if sqfree(d) and all(unit_square(d,p) for p in sel)]==[1]
print("Parity arithmetic: two discriminants, 80 signed-twist symbol comparisons, selector singleton through 1000 and point coordinates.")
assert disc_short(-4,1)==3664
# Localized class checks from check_large_sha.gp, without global descents.
def cubicroots(p): return [x for x in range(p) if (x**3-4*x+1)%p==0]
for p,expect in [(7,[-1,-1]),(23,[1,-1])]:
    rs=cubicroots(p)
    assert len(rs)==1 and [symbol(-rs[0],p),symbol(2-rs[0],p)]==expect
sample=[]
for p in range(5,801):
    if not isprime(p) or p%24!=1 or p==229 or cubicroots(p):continue
    roots=[x for x in range(p) if (x**4+8*x+16)%p==0]
    assert len(roots)==1
    sample.append(symbol(roots[0],p))
assert len(sample)==7 and sample.count(-1)==5
primes=[1153,2521,4441,9817]
for p in primes:
    assert isprime(p) and p%24==1 and len(cubicroots(p))==1
assert isprime(6361) and 6361%24==1 and not cubicroots(6361)
assert all(symbol(6361,p)==1 for p in primes)
print("Large Sha arithmetic: 2 class localizations, 7 inert-prime eigenline signs (5 negative), 4 transposition and 1 final inert-prime tests; no global descents.")
# Uniform distribution of random symmetric matrices with zero row sum.
cases=0
for n in range(2,6):
    edges=list(combinations(range(n),2))
    counts={x:Counter() for x in range(1,(1<<n)-1)}
    for bits in range(1<<len(edges)):
        rows=[0]*n
        for i,(j,k) in enumerate(edges):
            if bits>>i&1:rows[j]^=1<<k;rows[k]^=1<<j
        for j in range(n):
            if rows[j].bit_count()%2:rows[j]^=1<<j
        assert all(row.bit_count()%2==0 for row in rows)
        for x,numeric in counts.items():
            y=sum(((row&x).bit_count()%2)<<j for j,row in enumerate(rows))
            numeric[y]+=1
            cases+=1
    for counts_x in counts.values():
        for y in range(1<<n):
            assert counts_x[y]==(0 if y.bit_count()%2 else 1<<(len(edges)-n+1))
c=[1]
for j in range(1,13):
    c.append(c[-1]*(1+2**j))
    assert c[j] == Fraction(c[j],2**j)+(2**j-Fraction(1,2**j))*c[j-1]
    t=2**j
    x=Fraction((t+1)**2,4*t);y=Fraction(t+1,2)
    assert ((Fraction(4,3)*x)**2 >2*y)==(j>=3)
    assert ((2*x)**3>(4*y)**2)==(j>=5)
    assert y>x
assert c[3]==135 and c[3]-7*c[2]+14*c[1]-8==64
print(f"Large additive: {cases} symmetric-matrix images, exact fixed points and threshold branches through order 12.")

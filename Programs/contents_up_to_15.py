# Lists every fermion content of up to 15 components per copy with a field that feels both SU(3) and SU(2), and tests
# the cubic anomaly of SU(3), the anomaly of Witten, and whether a mass term is allowed for every charge that solves
# the linear conditions. A cross-check of Theorems S1, S2 and Proposition B; the proofs do not use it. Needs sympy.
from fractions import Fraction as F
from collections import Counter
import sympy as sp
def d3(p,q): return (p+1)*(q+1)*(p+q+2)//2
def A3(p,q): return int(F((p-q)*(p+2*q+3)*(q+2*p+3)*(p+1)*(q+1)*(p+q+2),120))
def T3(p,q): return sp.Rational(d3(p,q)*(p*p+q*q+p*q+3*p+3*q),12)
def I2(s): return s*(s*s-1)//6
size=lambda x: d3(x[0],x[1])*x[2]
conj=lambda x: (x[1],x[0],x[2])
def contents(D):
    ty=sorted([(p,q,s) for p in range(12) for q in range(12) for s in range(1,D+1) if d3(p,q)*s<=D],key=lambda x:(size(x),x)); out=[]
    def rec(i,left,cur):
        if any(c[0]+c[1]>0 and c[2]>1 for c in cur) and sum(A3(c[0],c[1])*c[2] for c in cur)==0: out.append(tuple(cur))
        for j in range(i,len(ty)):
            if size(ty[j])<=left: rec(j,left-size(ty[j]),cur+[ty[j]])
    rec(0,D,[]); return out
even=lambda c: sum(d3(x[0],x[1])*I2(x[2]) for x in c)%2==0
def mass_without_u1(c,N):
    m=Counter(c)
    return any((conj(x)==x and (N>=2 or m[x]>=2 or x[2]%2==1)) or (conj(x)!=x and conj(x) in m) for x in m)
def mass_for_every_charge(c,N):
    V=sp.Matrix([[T3(x[0],x[1])*x[2] for x in c],[d3(x[0],x[1])*I2(x[2]) for x in c],[size(x) for x in c]]).nullspace(); n=len(c)
    z=lambda ix: all(sum(v[i] for i in ix)==0 for v in V)
    return any(conj(c[i])==c[i] and (N>=2 or c[i][2]%2==1) and z([i]) for i in range(n)) or any(conj(c[i])==c[j] and z([i,j]) for i in range(n) for j in range(i+1,n))
if __name__=='__main__':
    C=contents(15); print('contents up to 15:',len(C))
    for N in (3,2,1):
        ok=[c for c in C if N%2==0 or even(c)]
        print('copies',{3:'odd, 3 or more',2:'even',1:'one'}[N],'| pass Witten:',len(ok))
        print('  without U(1), free of masses:',[(sum(map(size,c)),c) for c in ok if not mass_without_u1(c,N)])
        print('  with U(1), can be free of masses:',[(sum(map(size,c)),c) for c in ok if not mass_for_every_charge(c,N)])
    print('without U(1), copies odd and 3 or more, up to 18:',[(sum(map(size,c)),c) for c in contents(18) if even(c) and not mass_without_u1(c,3)])

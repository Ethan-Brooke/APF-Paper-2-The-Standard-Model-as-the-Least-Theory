# Contents of SU(3) x SU(2) without a factor U(1), up to 24 components in a copy, and which of them keep both
# couplings asymptotically free for three copies. A cross-check of Theorems S2 and S5; the proofs do not use it.
from fractions import Fraction as F
def dim(p,q): return (p+1)*(q+1)*(p+q+2)//2
def cub(p,q): return F((p-q)*(p+2*q+3)*(2*p+q+3)*dim(p,q),60)
def idx(p,q): return F(dim(p,q)*(p*p+q*q+p*q+3*p+3*q),12)
MAX,N=24,3
fl=sorted((dim(p,q)*b,int(cub(p,q)*b),dim(p,q)*b*(b*b-1)//6,int(idx(p,q)*b),(p,q,b))
          for p in range(12) for q in range(12) if p!=q for b in range(1,9) if dim(p,q)*b<=MAX)
found={}
def go(i,n,A,D,I,ch,both):
    if ch and A==0 and D%2==0 and both: found.setdefault(n,[]).append((D,I,tuple(ch)))
    for j in range(i,len(fl)):
        m=fl[j]
        if n+m[0]>MAX: break
        p,q,b=m[4]
        if (q,p,b) in ch: continue
        ch.append((p,q,b)); go(j,n+m[0],A+m[1],D+m[2],I+m[3],ch,both or b>1); ch.pop()
go(0,0,0,0,0,[],False)
for n in sorted(found):
    af=[x for x in found[n] if F(22,3)-F(N,3)*x[0]>0 and 11-F(N,3)*x[1]>0]
    print(n,'components:',len(found[n]),'contents;',len(af),'with both couplings asymptotically free;',af)

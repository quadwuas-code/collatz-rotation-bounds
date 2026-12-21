"""Exact arithmetic for Figure 1, two diagnostic examples and Appendix B.

This standalone check reconstructs the printed linear combination on every
coordinate basis vector. It needs only Python 3.10+ and imports no Lean code.
"""
from math import gcd, prod
from fractions import Fraction

def verify(ok, what):
    if not ok:
        raise ValueError(what)

word = (1,1,1,1,2,2,2,3)
distances = [sum(x != y for x,y in zip(word, word[j:] + word[:j])) for j in range(1,8)]
verify(distances == [3,5,7,8,7,5,3], "symbolic rotation distances")
print("Figure 1:", distances)

def step(x):
    n = 3*x + 1
    e = 0
    while n%2 == 0:
        e += 1
        n //= 2
    return n,e

def panel(x,y):
    X,u = step(x)
    Y,v = step(y)
    f = min(u,v)
    z = 2**f
    verify(u != v and (y-x)%z == 0, "one-step mismatching panel")
    return X,Y,f,(y-x)//z,u-f,v-f

def rough(x):
    v=abs(x)
    verify(v>0, "rough part of zero")
    for p in (2,3):
        while v%p==0:
            v//=p
    return v

X,Y,_,q,dx,dy=panel(7,17)
_,_,f,q1,_,_=panel(X,Y)
pairs=[]
for u,t in [(X,dy),(Y,dx)]:
    row=(3*q,-(2**(f+t))*q1,-(2**dy)*u,2**dx*u)
    verify(sum(row)==0 and gcd(*row)==1,"one-panel tuple")
    pairs.append((max(map(abs,row)),prod(map(rough,row))))
verify(pairs==[(22,605),(26,845)],"one-panel sizes")
d=3**9
verify(605**10000 < (22*d)**9999 and 605**10000 >= 22**9999, "normalization trap")
print("Local sizes:",pairs, "and loss after division by 3^9 confirmed")

x,y,_,q,dx,dy=panel(209,157)
u=y
x,y,F1,q1,ex,ey=panel(x,y)
w=x
_,_,F2,q2,_,_=panel(x,y)
f=F1+dx
g=F2+ey
row=(9*q,-3*2**dy*u,3*2**dx*u,-2**(ey+f)*w,2**(ex+f)*w,-2**(f+g)*q2)
verify(row==(-117,-354,177,-118,472,-60) and sum(row)==0 and
       row[0]+row[2]+row[5]==0, "two-panel degeneracy")
print("Joined example:",row)

def leaf124(v):
    L,E,W,J,G=v[:5],v[5:10],v[10:15],v[15:20],v[23:28]
    x,y,eta=v[20:23]
    sigma=(1,1,0,0,0)
    F=[L[i]+E[i] for i in range(5)]
    a=sum(L)
    phase=[[x],[y]]
    for t in (0,1):
        for i in range(5):
            phase[t].append(phase[t][-1]+W[i]-F[i]-(J[i] if sigma[i]==t else 0))
    h=dict(enumerate(v))
    h[28]=a-2**20*eta
    h[29]=E[0]+eta-x
    h[30]=E[4]+eta-phase[1][4]
    h[34]=phase[1][5]-y+eta
    for i in range(5):
        h[36+4*i]=27*L[i]-17*W[i]
    h[68]=a+1000*(G[2]+2*(phase[0][3]+eta)-F[3]-(J[2] if sigma[2]==1 else 0))
    h[82]=a+1000*(G[0]+2*(phase[1][0]+eta)-W[4])
    b=[phase[0][i]+eta-G[i]-F[i] for i in range(3)]
    hw={6:268814336000,7:147080192000,8:35216384000,17:70432768000,23:107816960000,
        24:121734144000,25:41431040000,28:1370875,29:462156800000,30:171051008000,
        34:171051008000,36:15812608000,40:8651776000,44:4143104000,52:5030912000,
        68:35216384,82:85525504}
    bw=[193342464000,121734144000,76647424000]
    return 35094271237*a + sum(hw[i]*h[i] for i in hw) + sum(r*s for r,s in zip(bw,b))

for j in range(28):
    verify(leaf124([int(i==j) for i in range(28)])==0, "weight identity at "+str(j))
print("Appendix B: all 28 coefficients vanish")

for k in range(1024,2049):
    cap=lambda c,h:abs(c*k-h)+c
    verify(288*cap(1,1024)**2*cap(1,1536)**3*cap(1,2048)**2*cap(5,6144)
           <=512**4*k**4,"kernel grid at "+str(k))
verify(Fraction(1)-Fraction(9999,10000)-Fraction(4,80000)==Fraction(1,20000),"exponent")
verify(2**40>2**20*(157*41+637) and 2**40 < 20000000*(3+24*200000),"threshold")
print("Appendix A: 1025 kernel estimates passed. Exponent margin and threshold passed.")

"""Differentiate the unreduced spherical normalized Cartesian updates; no chart-model derivative is used."""
from fractions import Fraction as F
from math import isqrt
import json
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sc(a,x):return tuple(a*b for b in x)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
A=((F(1),F(0)),(F(1),F(0)),(F(-3,5),F(4,5)))
B=(A[0],A[1],(F(-4,5),F(3,5)))
V=((F(7),F(-85,6)),(F(0),F(1)))
def apply(v,vm):return tuple(dot(row,v) for row in vm)
def tang(v):return (-v[1],v[0])
def sqrtq(v):
 r=F(isqrt(v.numerator),isqrt(v.denominator));assert r*r==v;return r
def raw(S,vm):
 result=[]
 for i,x in enumerate(S):
  mean=tuple(sum(z[j] for z in S[:i+1])/(i+1) for j in range(2))
  result.append(add(x,sc(3,apply(mean,vm))))
 return result
def deriv(S,vm):
 r=raw(S,vm);t=[sc(1/sqrtq(dot(v,v)),v) for v in r]
 cols=[]
 for k in range(len(S)):
  perturb=[tang(S[j]) if j==k else (F(0),F(0)) for j in range(len(S))]
  velocity=raw(perturb,vm)
  # J(norm)(raw) gives phase derivative <tangent(output),raw_velocity>/|raw|.
  cols.append([dot(tang(t[i]),velocity[i])/sqrtq(dot(r[i],r[i])) for i in range(len(S))])
 return tuple(t),list(zip(*cols))
O1,J1=deriv(A,V);O2,J2=deriv(B,V)
assert (O1,O2)==(B,A)
eig=[sum(J2[i][j]*J1[j][i] for j in range(3)) for i in range(3)]
assert eig==[F(4,121),F(25,1936),F(8,25)]
def angular_M(M):return [[str(x) for x in row] for row in M]
invalid=0
for vm in [((F(7),F(0)),(F(0),F(1))),((F(7),F(85,6)),(F(0),F(1)))]:
 for phase,target in [(A,B),(B,A)]:
  x=raw(phase,vm)[-1]; assert x[0]*target[-1][1]!=x[1]*target[-1][0];invalid+=1
print(json.dumps({"angular_A":angular_M(J1),"angular_B":angular_M(J2),"eigen_two_steps":list(map(str,eig)),"exact_orbit_transitions":2,"symmetric_and_wrong_sign_failures":invalid},indent=2))

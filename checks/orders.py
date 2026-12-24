from itertools import product
from collections import Counter
for d in range(30,100000,2):
 h=9*d//8+1;s=16*h-18*d-1
 assert 1<=s<=15<h and d-1-14>=d//2
for d in range(196,100000,2):
 for b in (7,8):
  h=b*d//14+1;s=28*h-2*b*d-1;u=2*h-d
  assert 1<=s<=27 and d<=2*h and d-1-26>=d//2
  if b==8:assert 196<=d<7*u and 2*h-s>d and s<=u-1<d
for d in range(196,210,2):
 h=4*d//7+1;s=28*h-16*d-1;u=2*h-d
 D=list(range(d));R=list(range(d,d+u))
 H=2*h-s;cross=[set()for _ in range(2*h)]
 for i in D:cross[i].update(range(H,H+s))
 j=0
 for i in range(2*h):
  for _ in range(d-len(cross[i])):
   cross[i].add(j%H);j+=1
 assert j==d*H and all(len(v)==d for v in cross)
 assert Counter(x for v in cross for x in v)=={i:d for i in range(2*h)}
 def matching(c):
  yield d-1,c
  for x in range(1,d//2):yield (c+x)%(d-1),(c-x)%(d-1)
 fixed=set();A=set()
 for j in range(s+d-u):
  dst=fixed if j<s else A
  for x,y in matching(j):dst.add(tuple(sorted((x,y))))
 A.update(product(D,R))
 assert len(fixed)==s*d//2 and len(A)==(2*h)*d//2 and not A&fixed
 assert Counter(x for p in fixed for x in p)=={i:s for i in D}
 assert Counter(x for p in A for x in p)=={i:d for i in D+R}
 print('d',d,'h',h,'s',s,'u',u,'H',H,'ok')

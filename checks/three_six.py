from itertools import combinations,product
from collections import Counter
for d in (30,32,34,36,38,40,48):
 h=9*d//8+1
 s=16*h-18*d-1
 groups=[list(range(g*h+(s if not g else 0),(g+1)*h))for g in range(16)]
 n=18*d+1
 assert sum(map(len,groups))==n
 link=[[0]*(16*h) for i in range(16*h)]
 counts=[[0]*16 for i in range(16*h)]
 def put(x,y,c):
  assert x!=y and not link[x][y]and c
  link[x][y]=link[y][x]=c
  counts[x][c]+=1;counts[y][c]+=1
 for x,y in combinations(range(16),2):
  for u in groups[x]:
   for k in range(d):put(u,y*h+(u+k)%h,x^y)
 for i in range(1,16):
  for u in range(s):
   left=set(i*h+(u+k)%h for k in range(d));matching=[]
   while left:
    x=left.pop()
    y=next((z for z in left if not link[x][z]),None)
    if y is not None:left.remove(y);matching.append((x,y));continue
    y=left.pop()
    a,b=next((a,b)for pair in matching for a,b in (pair,pair[::-1]) if not link[x][a] and not link[y][b])
    matching.remove((a,b)if(a,b)in matching else(b,a));matching.extend(((x,a),(y,b)))
   assert len(matching)==d//2
   for a,b in matching:put(a,b,i)
 assert all(counts[u][1:]==[d]*15 for G in groups for u in G)
 assert all(n-1-sum(counts[u])==3*d for G in groups for u in G)
 print('degree',d,'vertices',n,'edges per principal colour',d*n//2)
dist=Counter()
for x,y,z in product(range(16),repeat=3):
 W={0,x^y,x^z,y^z}
 cosets={frozenset(u^v for u in W)for v in range(16)}
 cosets={C for C in cosets if 0 not in C and x not in C}
 used=set();needed=0
 for C in cosets:
  Y={x^v for v in C}
  assert not Y.intersection((x,y,z))and not Y&used
  used.update(Y)
  for i in (x,y,z):
   assert i not in C
   assert {i^j for j in Y}==C
  needed+=(-len(C))%3
 assert needed>3
 dist[len(W),needed]+=1
print(dist)

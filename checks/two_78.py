from itertools import product,combinations
from collections import Counter
G=set(product(range(3),repeat=3))
zero=(0,)*3
sub=lambda a,b:tuple((x-y)%3 for x,y in zip(a,b))
neg=lambda v:sub(zero,v)
cls=lambda v:min(v,neg(v))
indices={cls(v)for v in G if v!=zero}
assert len(indices)==13
for i in indices:
 cnt=Counter(cls(sub(i,j))for j in G if j!=zero and cls(j)!=i)
 assert cnt==Counter({j:2 for j in indices if j!=i})
dist=Counter()
for g,t in product(G,repeat=2):
 W={zero,sub(g,t),sub(t,g)}
 eligible=indices-{cls(a)for a in W}-{cls(sub(g,a))for a in W}
 seen=set();num=0
 while eligible:
  c=next(iter(eligible))
  pair={cls(sub(c,w))for w in W}
  assert len(pair)==len(W) and pair<=eligible
  eligible-=pair
  col={j for j in G if cls(sub(j,g))in pair}
  assert col.isdisjoint(seen)
  seen.update(col)
  for x in (g,t):
   assert cls(x)not in pair and x not in col and neg(x)not in col
   assert {j for j in G if cls(sub(j,x))in pair}==col
  num+=1
 assert num>=3
 dist[len(W),num]+=1
print('quotient checks',dist)

"""Finite controls for the two block constructions in tripleside.tex and twoside.tex.

No external packages. The two infinite constructions are proved symbolically in the text.
"""
from collections import Counter
from itertools import combinations, product


def require(condition):
    if not condition:
        raise ArithmeticError("failed group control")


def omitted_pairs(h, s):
    if h % 2:
        pairs = [(i, h-i) for i in range(1, (h+1)//2)]
    else:
        k = h//2
        pairs = [(d//2, h-d//2) if d%2==0 else (k-d//2, k+1+d//2)
                 for d in range(1, k)]
    part = pairs[:s//2]
    require(len({x for p in part for x in p}) == s)
    require(len({t%h for a,b in part for t in (a-b,b-a)}) == s)
    return part


def ordinary_block(h, s):
    # Two complete groups, each with the specified repaired pairs removed.
    pairs = omitted_pairs(h, s)
    distances = {t%h for a,b in pairs for t in (a-b,b-a)}
    matchings = []
    if h%2 == 0:
        matchings.append([(i*h+x, i*h+x+h//2)
                          for i in range(2) for x in range(h//2)])
    shift = 0
    for d in range(1, (h+1)//2):
        if d in distances:
            continue
        unseen = set(range(h))
        factors = [[], [], []]
        while unseen:
            x = min(unseen)
            cycle = []
            while x in unseen:
                unseen.remove(x)
                cycle.append(x)
                x = (x+d)%h
            require(x == cycle[0] and len(cycle) >= 3)
            other = [h+(v+shift)%h for v in cycle]
            order = cycle + list(reversed(other))
            for j, v in enumerate(order):
                factors[j%2].append((v, order[(j+1)%len(order)]))
            factors[2].extend([(cycle[0],cycle[-1]), (other[0],other[-1])])
            factors[2].extend(zip(cycle[1:-1], other[1:-1]))
        matchings.extend(factors)
        shift += 1
    for t in range(shift, h):
        matchings.append([(x, h+(x+t)%h) for x in range(h)])
    require(len(matchings) == 2*h-s-1)
    edges = set()
    for matching in matchings:
        require(sorted(x for e in matching for x in e) == list(range(2*h)))
        for x,y in matching:
            edges.add(tuple(sorted((x,y))))
    expected = {(x,y) for x,y in combinations(range(2*h), 2)
                if x//h != y//h or (x-y)%h not in distances}
    require(edges == expected)


def binary():
    for h in range(1, 33):
        for s in range(0, h, 2):
            ordinary_block(h, s)
            pairs = omitted_pairs(h, s)
            deleted = {x for p in pairs for x in p}
            for x in range(h):
                extra = []
                for y,z in pairs:
                    for c in range(h):
                        if x in ((c-y)%h, (c-z)%h):
                            extra.append(c)
                require(sorted(extra) == sorted((x+y)%h for y in deleted))

    # All triples of group indices, including all possible repetitions,
    # and every possible column for a deletion with infinity in a row.
    checks = 0
    for a,b,c in product(range(16), repeat=3):
        span = {0, a^b, a^c, b^c}
        avoid = {x^y for x in span for y in (0,1,a)}
        for deletion in (range(16) if 0 in (a,b,c) else (0,)):
            extra = {a^deletion^x for x in span}
            left = set(range(16)) - avoid - extra
            require(left)
            chosen = {min(left)^x for x in span}
            require(len(chosen)%3 != 0 and not chosen.intersection({0,1,a,b,c}))
            for j in range(16):
                require(sum((i^j) in chosen for i in (a,b,c)) in (0,3))
            checks += 1
    print("Paired binary groups and", checks, "row/deletion patterns passed")


def signed(p, k):
    points = list(product(range(p), repeat=k))

    def minus(x,y):
        return tuple((a-b)%p for a,b in zip(x,y))

    def packet(x):
        return min(x,tuple(-a%p for a in x))

    for x,y in product(points, repeat=2):
        delta = minus(x,y)
        span = {tuple(t*a%p for a in delta) for t in range(p)}
        forbidden = {packet(u) for u in span}
        forbidden.update(packet(minus(x,u)) for u in span)
        live = {packet(z) for z in points} - forbidden
        require(live)
        protected = {packet(minus(min(live), u)) for u in span}
        require(len(protected)%2 == 1 and not protected.intersection(forbidden))
        for z in points:
            require((packet(minus(z,x)) in protected) ==
                    (packet(minus(z,y)) in protected))

    for h,s,d in ((1,0,1), (1,0,3), (3,2,2), (5,0,2),
                  (5,2,3), (7,4,1), (7,6,2)):
        g = (h-s-1)//2
        deleted = {z for i in range(1, s//2+1) for z in (i, h-i)}
        regular = [(x,j) for x in range(h) for j in range(d)]
        short = [(x,j) for x,j in regular if x not in deleted and (x or not j)]
        require(len(short) == 2*g*d+1)
        special = {x:i for i in range(1,s//2+1) for x in ((2*i)%h,(-2*i)%h)}
        unused = [i for i in range(1,h//2+1) if i not in special]
        require(len(unused)==g)
        for x,i in regular:
            # One full group and the short group both use the same palette.
            counter = Counter((x+y)%h for y,_ in regular+short)
            other = Counter()
            for y,j in regular:
                if x==y and i==j:
                    continue
                if x==y or (x-y)%h in special:
                    counter[((x+y)*((h+1)//2))%h] += 1
                else:
                    other[min((x-y)%h,(y-x)%h)] += 1
            require(counter == {t:2*d for t in range(h)})
            require(other == {t:2*d for t in unused})
    print("Signed groups for", p, "to the power", k, "passed")


if __name__ == "__main__":
    binary()
    signed(3,3)
    signed(5,2)

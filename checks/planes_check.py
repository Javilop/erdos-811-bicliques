"""First-moment exclusion on F_3^2 x F_p for the two balanced bicliques.
Python 3.8 or later. No external dependencies.
"""
from functools import lru_cache
from itertools import combinations, product

POINTS = tuple(range(9))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def plus(x, y):
    return (x + y) % 3 + 3 * ((x//3 + y//3) % 3)


def linear_maps():
    for i, j in product(POINTS, repeat=2):
        if not i or not j or i == j or not plus(i, j):
            continue
        yield tuple(plus((0, i, plus(i, i))[x % 3], (0, j, plus(j, j))[x//3])
                    for x in POINTS)


LINEAR = tuple(linear_maps())
AFFINE = tuple(tuple(plus(v, shift) for v in m) for m in LINEAR for shift in POINTS)
LINES = tuple(tuple((a*(x % 3) + b*(x//3)) % 3 for x in POINTS)
              for a, b in ((0, 1), (1, 0), (1, 1), (1, 2)))


def compositions(total, n, cap):
    if n == 1:
        if 0 <= total <= cap:
            yield (total,)
        return
    for v in range(min(total, cap)+1):
        for rest in compositions(total-v, n-1, cap):
            yield (v,) + rest


def canonical(a, mode):
    # In mode 2 translations of the projected counts are also allowed.
    for m in (AFFINE if mode == 2 else LINEAR):
        for i, j in enumerate(m):
            if a[i] < a[j]:
                return False
            if a[i] > a[j]:
                break
    return True


@lru_cache(maxsize=None)
def line_choices(mode, p, totals, count):
    # In one dimension the three target counts are 3p each.
    result = []
    for b in compositions(count, 3, count):
        for t in range(3):
            mass = sum(totals[i]*b[(t-i) % 3] for i in range(3))
            if mode != 0:
                mass += totals[(-t) % 3]
            if mode == 2:
                mass += b[(-t) % 3]
            if mode != 2 and t == 0:
                mass -= 1
            if mass != 3*p:
                break
        else:
            result.append(b)
    return result


def partners(mode, p, a, count):
    # A point belongs to its own four lines. Every other point occurs once.
    choices = []
    for proj in LINES:
        totals = tuple(sum(a[x] for x in POINTS if proj[x] == i) for i in range(3))
        choices.append(line_choices(mode, p, totals, count))
    for four in product(*choices):
        triple = tuple(sum(four[i][L[x]] for i, L in enumerate(LINES)) - count
                       for x in POINTS)
        if any(t < 0 or t > 3*p or t % 3 for t in triple):
            continue
        b = tuple(t//3 for t in triple)
        if mode == 0 and not b[0]:
            continue
        require(sum(b) == count, "size of second side")
        yield b


def slots(a):
    return [x for x in POINTS for _ in range(a[x])]


def labels(mode, a, b):
    # Each entry (i,j) represents the linear form X_i+X_j, allowing i=j.
    coords = slots(a) + slots(b)
    f = sum(a)
    A, B = range(f), range(f, len(coords))
    groups = [[] for _ in POINTS]
    for i, j in product(A, B):
        if mode == 0 and i == 0 and j == f:
            continue
        groups[plus(coords[i], coords[j])].append((i, j))
    if mode != 0:
        for i in A:
            if mode != 1 or i != 0:
                groups[plus(coords[i], coords[i])].append((i, i))
    if mode == 2:
        for j in B:
            groups[plus(coords[j], coords[j])].append((j, j))
    return groups


def moment_rows(groups, n, pinned):
    rows = []
    for i in pinned:
        row = [0]*n
        row[i] = 1
        rows.append(row)
    for group in groups:
        row = [0]*n
        for i, j in group:
            row[i] += 1
            row[j] += 1
        rows.append(row)
    return rows


def kernel(rows, p):
    # Reverse pivot order. Coordinates on the kernel use increasing free columns.
    A = [[t % p for t in row] for row in rows]
    n = len(A[0])
    pivots = {}
    for j in reversed(range(n)):
        i = len(pivots)
        candidate = next((r for r in range(i, len(A)) if A[r][j]), None)
        if candidate is None:
            continue
        A[i], A[candidate] = A[candidate], A[i]
        inv = pow(A[i][j], -1, p)
        A[i] = [(x*inv) % p for x in A[i]]
        for r, row in enumerate(A):
            if r != i and row[j]:
                A[r] = [(x-row[j]*y) % p for x, y in zip(row, A[i])]
        pivots[j] = i
    free = [j for j in range(n) if j not in pivots]
    forms = [tuple((-A[pivots[i]][j]) % p if i in pivots else int(i == j)
                   for j in free) for i in range(n)]
    for row in rows:
        for col in zip(*forms):
            require(sum(r*c for r, c in zip(row, col)) % p == 0, "nullspace")
    return forms


def avoid_zero(p, dim, constraints):
    # A form with last nonzero coefficient at j forbids one value for u_j.
    forbidden = [set() for _ in range(dim)]
    for form in constraints:
        j = next((i for i in reversed(range(dim)) if form[i] % p), None)
        if j is None:
            return False, 0
        mult = -pow(form[j], -1, p)
        forbidden[j].add(tuple((mult*x) % p for x in form[:j]))
    visits = 0

    def choose(values):
        nonlocal visits
        visits += 1
        j = len(values)
        if j == dim:
            return True
        # The forms are homogeneous. Normalize the first nonzero value to 1.
        available = set(range(p)) if any(values) else {0, 1}
        for row in forbidden[j]:
            available.discard(sum(a*b for a, b in zip(row, values)) % p)
            if not available:
                return False
        return any(choose(values+(v,)) for v in available)

    ok = choose(())
    return ok, visits


def lift(mode, p, a, b):
    groups = labels(mode, a, b)
    require(all(len(group) == p for group in groups), "projected colour counts")
    pinned = (0, sum(a)) if mode == 0 else (0,)
    rows = moment_rows(groups, sum(a)+sum(b), pinned)
    forms = kernel(rows, p)
    dim = len(forms[0])
    constraints = []
    for group in groups:
        values = [tuple(x+y for x, y in zip(forms[i], forms[j])) for i, j in group]
        constraints.extend(tuple(x-y for x, y in zip(u, v)) for u, v in combinations(values, 2))
    ok, visits = avoid_zero(p, dim, constraints)
    require(not ok, "admissible lift")
    return dim, visits


def run(k, p, mode):
    first = pairs = forced = max_dim = visits = 0
    for a in compositions(k-(mode == 2), 9, p):
        if not a[0] or not canonical(a, mode):
            continue
        first += 1
        for b in partners(mode, p, a, k-(mode != 0)):
            pairs += 1
            dim, n = lift(mode, p, a, b)
            max_dim = max(max_dim, dim)
            forced += n == 0
            visits += n
    result = first, pairs, max_dim, forced, visits
    print(k, mode, *result, flush=True)
    return result


def controls():
    require(len(set(LINEAR)) == 48 and len(set(AFFINE)) == 432, "symmetries")
    for x, y in combinations(POINTS, 2):
        require(sum(L[x] == L[y] for L in LINES) == 1, "line incidence")
    for p in (7, 11):
        # The lines u = t*v for t in F_p, together with v = 0, cover the plane.
        lines = [(1, -t) for t in range(p)] + [(0, 1)]
        require(not avoid_zero(p, 2, lines)[0], "negative control")
        for i in range(len(lines)):
            require(avoid_zero(p, 2, lines[:i]+lines[i+1:])[0], "positive control")


if __name__ == "__main__":
    controls()
    print("k mode first pairs max_dim forced visits")
    expected = iter(((195, 1, 6, 0, 21), (195, 3, 5, 0, 448), (37, 24, 6, 6, 507),
                     (643, 2, 9, 0, 1125), (643, 2, 9, 0, 78495), (106, 2, 9, 0, 93733)))
    for k, p in ((8, 7), (10, 11)):
        for mode in range(3):
            require(run(k, p, mode) == next(expected), "search counts")
    print("Passed both exclusions and controls")

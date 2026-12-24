"""Check the K2,b data by components of the undirected colour graph."""
from pathlib import Path


def require(condition):
    if not condition:
        raise ValueError("failed colour graph check")


def label_row(q, offsets):
    result = [None] * q
    for d, s in enumerate(offsets, start=1):
        require(0 < s < q)
        # Column d in row zero is the first endpoint in its matching.
        result[d] = (-s) % q
        result[q-d] = (-s-d) % q
    require(sorted(result[1:]) == list(range(1, q)))
    return result


def odd_components(row, other):
    q = len(row)
    # Row zero, then a second finite row or infinity. Values in the
    # column of the other row are omitted from both parts.
    outside = [z for z in range(1, q+1) if z != other]
    left = [0 if z == q else row[z] for z in outside]
    right = ([z for z in outside] if other == q else
             [other if z == q else (other+row[(z-other) % q]) % q for z in outside])
    expected = set(range(q)) - {0 if other == q else row[other]}
    require(set(left) == set(right) == expected)
    adj = {x: [] for x in left}
    for x, y in zip(left, right):
        require(x != y)
        adj[x].append(y)
        adj[y].append(x)
    require(all(len(s) == 2 for s in adj.values()))
    odd = 0
    unseen = set(adj)
    while unseen:
        stack = [unseen.pop()]
        size = 0
        while stack:
            z = stack.pop()
            size += 1
            for y in adj[z]:
                if y in unseen:
                    unseen.remove(y)
                    stack.append(y)
        odd += size % 2
    return odd


def grouped(b):
    return any((r-1)*h < 4*b+1 <= r*h
               for r in (25, 27) for h in range(1, 53, 2))


def main():
    q = 19
    ordinary = [(-d*10) % q for d in range(1, 10)]
    require(odd_components(label_row(q, ordinary), 1) == 0)
    expected = [b for b in range(10, 301) if not grouped(b)]
    lines = Path(__file__).with_name("twoside_starters.txt").read_text().splitlines()
    require(len(lines) == len(expected) == 92)
    count = 0
    for b, line in zip(expected, lines):
        index, *s = map(int, line.split())
        require(b == index and len(s) == b-1)
        q = 2*b-1
        row = label_row(q, s)
        # Translating and interchanging the rows normalizes the distance.
        for other in [q, *range(1, b)]:
            require(odd_components(row, other) >= 2)
            count += 1
    require(count == 7935)
    print("All 92 starters passed for 7935 normalized pairs")


if __name__ == "__main__":
    main()

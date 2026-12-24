"""Verify the projective coordinates and the symmetry proof from the square."""
from itertools import combinations as choose
from rectangles import read_table, require


def digits(s):
    return [int(x, 16) for x in s]


def run():
    old = read_table()
    A = digits("012a738b5964")
    C = digits("1596274b8a03")
    T = [[C.index(old[x][y]) for y in A] for x in A]
    S = range(12)
    F = range(11)
    infinity = 11
    Q = {x*x % 11 for x in range(1,11)}
    require(Q == {1,3,4,5,9} and set(range(1,11)) == Q | {11-x for x in Q})
    for c in F:
        require(T[c][infinity] == c and T[c][c] == infinity)
        require(all(T[(c+r)%11][(c+2*r)%11] == c for r in Q))
    inv = [11]+[-pow(i,-1,11)%11 for i in range(1,11)]+[0]
    perm = [0,9,6,3,5,4,2,8,7,1,10,11]
    require(all(T[inv[i]][inv[j]] == perm[T[i][j]] for i in S for j in S))
    cycle = [inv[(i-1)%11]for i in F]+[0]
    require([cycle[i] for i in [11,0,1]] == [0,1,11])
    for m in Q:
        for t in F:
            f = [(m*i+t)%11 for i in F]+[11]
            require(all(T[f[i]][f[j]] == f[T[i][j]] for i in S for j in S))
    cols = [{T[i][j] for i in [11,0,1]} for j in S]
    require(cols[0] == {0,11,10})
    require([j for j in S if 1 in cols[j] and not cols[j] & cols[0]] == [6])
    require(cols[6] == {6,1,7})
    free = [j for j in S if not cols[j] & (cols[0] | cols[6])]
    require(free == [3,8] and cols[3] & cols[8] == {5,8})
    require(all(len(set().union(*(cols[j] for j in J))) <= 11 for J in choose(S,4)))
    print("Verified coordinates, permutations and the triple obstruction.")


if __name__ == "__main__":
    run()

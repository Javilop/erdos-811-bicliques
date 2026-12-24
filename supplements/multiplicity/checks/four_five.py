"""Finite check for the 19-colour quotient excluding rainbow K(4,5)."""
from itertools import combinations
from math import comb

ROWS = [
    "sjlrqponmtckihgfedab", "jskqprnmoltahgiedfbc",
    "lksprqmonbjtgihdfeca", "rqpsmolkjihgtfncbade",
    "qprmsnkjlhgiotdbacef", "prqonsjlkgihemtacbfd",
    "onmlkjsprfedcbatiqgh", "nmokjlpsqedfbacrtghi",
    "monjlkrqsdfeacbhptig", "tlbihgfedsacrqponmjk",
    "ctjhgiedfasbqprnmokl", "katgihdfecbsprqmonlj",
    "ihgtoecbarqpsdflkjmn", "hgiftmbacqprdsekjlno",
    "gihndtacbprqfesjlkom", "fedcbatrhonmlkjsgipq",
    "edfbacitpnmokjlgshqr", "dfeacbqgtmonjlkihsrp",
    "abcdefghijklmnopqrst", "bcaefdhigkljnomqrpts",
]
T = [[ord(c)-97 for c in r] for r in ROWS]
N = 20
S = range(N)
H = 18
STAR = 18
ALL = (1<<20)-1-(1<<STAR)


def check(test):
    if not test:
        raise ArithmeticError("Failed K(4,5) certificate.")


def verify():
    check(len(T) == N)
    check(all(sorted(r) == list(S) for r in T))
    check(all(T[x][y] == T[y][x] for x,y in combinations(S,2)))
    check(all(T[x][x] == STAR for x in S))
    totals = [0]*5
    targets = [0]*3
    for A in combinations(S,4):
        columns = []
        forbidden = set()
        for y in S:
            if y not in A:
                columns.append(sum(1 << T[x][y] for x in A))
            for z in A:
                if y in A:
                    if y != z:
                        continue
                    kind = 0
                elif z == H:
                    kind = 1
                elif y == H:
                    kind = 2
                else:
                    continue
                short = sum(1 << T[x][y] for x in A if x != z)
                check(short.bit_count() == 3 and not (short & (1<<STAR)))
                forbidden.add(short)
                targets[kind] += 1
        check(len(columns) == 16)
        check(all(m.bit_count() == 4 and not m & (1<<STAR) for m in columns))

        def extend(start, used, size):
            totals[size] += 1
            if size == 4:
                if (ALL ^ used) in forbidden:
                    raise ArithmeticError(f"Forbidden projection on {A}.")
                return
            for j in range(start,len(columns)):
                m = columns[j]
                if not (used & m):
                    extend(j+1,used|m,size+1)
        extend(0,0,0)
    check(totals == [comb(20,4),77520,284715,233118,14688])
    check(targets == [4*comb(20,4),16*comb(19,3),4*comb(19,4)])
    print("Short columns by case",targets)
    print("Disjoint full-column sublists of lengths 0 to 4",totals)
    print("No forbidden K(4,5) projection.")
    return totals


if __name__ == "__main__":
    verify()

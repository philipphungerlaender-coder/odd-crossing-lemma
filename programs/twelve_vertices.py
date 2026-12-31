"""The example with twelve vertices in Section 10 of the paper (paragraph "Larger degrees").

T is the tournament with the vertices 1, ..., 12 and with u -> v for u < v, except for the four
arcs 12 -> 2, 11 -> 4, 10 -> 8 and 7 -> 5.

Part 1. For each of the 462 partitions of the vertices into two sets L and R of six vertices the
program determines the smallest number of entries 1 that remain in the matrix T[L, R] if some rows
and columns are replaced by their complements. It tries all 64 sets of columns; then the best choice
for every row is clear. If L and R are exchanged, the matrix is transposed and replaced by its
complement, so this number does not change. The largest value is 8.

Part 2. For L = {1, 2, 3, 5, 8, 9} the pairing C_{L,R} for i = j = i' = j' = 3 has rank 8 if the
variable of the vertex v is the element of the field F_2[z]/(z^4 + z + 1) whose coordinates in the
basis 1, z, z^2, z^3 are the binary digits of v, beginning with the lowest one.

Run it with: python3 twelve_vertices.py (a few seconds, no packages are necessary)
"""
from collections import Counter
from itertools import combinations

REVERSED = {(12, 2), (11, 4), (10, 8), (7, 5)}


def arc(u, v):
    """1 if u -> v, otherwise 0"""
    if (u, v) in REVERSED:
        return 1
    if (v, u) in REVERSED:
        return 0
    return int(u < v)


def fewest_ones(left, right):
    rows = [sum(arc(p, u) << k for k, u in enumerate(right)) for p in left]
    best = 36
    for columns in range(64):
        weights = [bin(row ^ columns).count("1") for row in rows]
        best = min(best, sum(min(w, 6 - w) for w in weights))
    return best


def mul(a, b):
    """product in the field with 16 elements"""
    c = 0
    for k in range(4):
        if b >> k & 1:
            c ^= a << k
    for k in (6, 5, 4):
        if c >> k & 1:
            c ^= 0b10011 << (k - 4)
    return c


INVERSE = {a: b for a in range(1, 16) for b in range(1, 16) if mul(a, b) == 1}


def power(a, k):
    c = 1
    for _ in range(k):
        c = mul(c, a)
    return c


def coefficient(p, vertices):
    """the coefficient c_p for the set of vertices: the inverse of the product of the x_p + x_q"""
    c = 1
    for q in vertices:
        if q != p:
            c = mul(c, p ^ q)
    return INVERSE[c]


def rank(matrix):
    rows, r = [list(row) for row in matrix], 0
    for k in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][k]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        inv = INVERSE[rows[r][k]]
        rows[r] = [mul(inv, x) for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][k]:
                f = rows[i][k]
                rows[i] = [x ^ mul(f, y) for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def pairing(left, right):
    """the matrix of the pairing in the basis of the monomials"""
    monomials = [(a, b) for a in range(3) for b in range(3)]
    matrix = [[0] * 9 for _ in range(9)]
    for p in left:
        for u in right:
            if arc(p, u):
                c = mul(coefficient(p, left), coefficient(u, right))
                values = [mul(power(u, a), power(p, b)) for a, b in monomials]
                for i in range(9):
                    for k in range(9):
                        matrix[i][k] ^= mul(c, mul(values[i], values[k]))
    return matrix


count = Counter()
for left in combinations(range(1, 13), 6):
    if 1 in left:
        right = [v for v in range(1, 13) if v not in left]
        count[fewest_ones(left, right)] += 1
print("partitions:", sum(count.values()))
print("number of remaining entries 1 -> number of partitions:", dict(sorted(count.items())))
assert sum(count.values()) == 462 and max(count) == 8

left = [1, 2, 3, 5, 8, 9]
right = [v for v in range(1, 13) if v not in left]
r = rank(pairing(left, right))
print("rank of the pairing for L =", left, "at the chosen points:", r, "(the spaces have dimension 9)")
assert r == 8

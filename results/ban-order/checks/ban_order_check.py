"""Checks two worked examples exactly, and tests the size rule on random metagames."""
import itertools, random
from fractions import Fraction as F

def strength(w, th, L, x): return sum(w[x][y] - th for y in L if y != x)
def moves(w, th, V, L):
    out = [(('ban', x), L - {x}) for x in L if strength(w, th, L, x) > 0]
    return out + [(('unban', x), L | {x}) for x in V - L if strength(w, th, L, x) <= 0]

# Example 1: an endless loop. A beats B always, B beats C always, A against C is even. Cutoff 60%.
h = F(1, 2)
w = {'A': dict(A=h, B=1, C=h), 'B': dict(A=0, B=h, C=1), 'C': dict(A=h, B=0, C=h)}
L = frozenset('ABC'); V = frozenset('ABC')
for r in range(4):
    for S in itertools.combinations('ABC', r):
        assert moves(w, F(3, 5), V, frozenset(S)), S
print("Example 1: every one of the 8 formats leads to another decision")
for _ in range(6):
    m = moves(w, F(3, 5), V, L); print("  ", ''.join(sorted(L)), [a for a, _ in m]); L = m[0][1]

# Random test of (a-b)^2 > a+b, and of 'some decision leads closer' at 50%
random.seed(3); pairs = 0; steps = 0
for th in (h, F(11, 20), F(3, 5), F(3, 4), F(9, 10)):
    for _ in range(150):
        n = 6; D = random.choice((1, 2, 10))
        w = [[h] * n for _ in range(n)]
        for i in range(n):
            for j in range(i):
                w[i][j] = F(random.randint(0, D), D); w[j][i] = 1 - w[i][j]
        V = frozenset(range(n))
        fmts = [frozenset(c) for r in range(n + 1) for c in itertools.combinations(range(n), r)]
        nxt = {L: [M for _, M in moves(w, th, V, L)] for L in fmts}
        fin = [L for L in fmts if not nxt[L]]
        for S, T in itertools.combinations(fin, 2):
            a, b = len(S - T), len(T - S); pairs += 1
            assert (a - b) ** 2 > a + b and S & T
        if th == h:
            assert len(fin) <= 1
            for S in fin:
                for L in fmts:
                    if L != S: steps += 1; assert any(len(M ^ S) < len(L ^ S) for M in nxt[L])
print("Random tests passed:", pairs, "pairs of final formats,", steps, "formats at the 50% cutoff")

# Example 2, cutoff 60%: seven ordinary Pokemon, four abusers, one culprit
th = F(3, 5); O = range(7); Ab = range(7, 11); c = 11
w = [[h] * 12 for _ in range(12)]
def put(i, j, p): w[i][j] = p; w[j][i] = 1 - p
for i in O:
    put(c, i, F(1))
    for a in Ab: put(a, i, F(9, 14))
for a in Ab: put(a, c, F(1))
V = frozenset(range(12))
assert ('ban', c) in [m for m, _ in moves(w, th, V, V)]
good = V - {c}; assert not moves(w, th, V, good)
L = V
for x in list(Ab) + [c]:
    assert strength(w, th, L, x) > 0; L = L - {x}
assert L == frozenset(O) and not moves(w, th, V, L)
ok = [r for r in range(1, 6) for P in itertools.combinations(list(Ab) + [c], r)
      if all(strength(w, th, L | set(P), x) <= 0 for x in L | set(P))]
assert ok == [4]
print("Example 2: 1 ban or 5 bans; the only group retest that passes is all four abusers together")

# Proof sketches

The complete proofs are in [`lean/`](lean/). Write θ for the cutoff and δ = 2θ − 1. Let m(x, y) be the win rate of x against y, minus θ, so m(x, y) + m(y, x) = −δ. With equal usage, x is too strong in L exactly when the sum of m(x, y) over the other legal y is positive. Call that sum the strength of x in L.

## Answers 1 and 2

Let S be final and L ≠ S. Let A = L \ S and B = S \ L, with a and b elements. Suppose no decision at L leads towards S. Then:

- each x in A has strength at most 0 in L, and more than 0 in S, so its total against A is less than its total against B;
- each x in B has strength more than 0 in L, and at most 0 in S, so its total against B is less than its total against A.

Add this up over A and B. The left side is −δ(a(a−1)/2 + b(b−1)/2), and the right side is −δab. So δ((a − b)² − (a + b)) > 0.

If θ = 1/2 then δ = 0, which is impossible. So some decision always leads towards S, and S is the only final format. If θ > 1/2 and L is final too, then no decision leads anywhere, so (a − b)² > a + b. With usage weights u, the same sum gives (u(A) − u(B))² > the sum of u² over A and B.

Two final formats also share an element. If they did not, each would have positive total strength against the other, but those two totals add up to at most 0.

## Answer 3

Take a < b. Use N ordinary elements, a group A and a group B, each even among themselves. Choose the strengths against the ordinary elements so that A and B each sit exactly at the cutoff. Each member of A has advantage p against each member of B. Both formats are final when −(a−1)δ/(2b) < p < (b−1)δ/(2a) − δ. Such a p exists exactly when (a − b)² > a + b. A large N keeps all win rates between 0 and 1.

## Answer 4

Use ordinary elements, a first ban, n abusers in order, a last abuser, and a culprit. The table is chosen so that without the culprit everyone sits exactly at the cutoff. Each ban raises the strength of the next abuser at least as much as that of the culprit, so the culprit is never strictly the strongest until all the others are gone. The numbers are in `lean/BanOrder/Params.lean`.

## Answer 5

Use N ordinary elements, n abusers that are even with each other, and a culprit. Against the ordinary elements each abuser has total strength (n−1)δ/2. With p abusers back and no culprit, each has strength (n−p)δ/2, which is positive until p = n. The culprit is too strong whenever it is legal, because N is large. Removing a few ordinary elements changes too little to matter.

## Answer 6

Let A always beat B, B always beat C, and A beat C with probability θ. In each of the eight formats, some ban or retest is available.

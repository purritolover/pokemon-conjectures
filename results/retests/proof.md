# Proof sketches

The complete proofs are in [`lean/`](lean/). Write r(p, j) for how often the mix p beats team j, and r(p, q) for the average of r(p, j) when j is drawn from the mix q. Then r(p, q) + r(q, p) = 1. If p is settled, then r(p, j) ≥ 1/2 for every team j, so r(c, p) ≤ 1/2 for every mix c.

## Result 1

Let p be settled, and let s be the suspect's share in p. The answer c beats p at least s(1/2 + g) + (1 − s)(1/2 − b) of the time, and at most 1/2. So s(g + b) ≤ b.

## Result 2

Give each team with the suspect the value 1 − u and every other team the value −u. The average value of a mix is the suspect's share minus u. For a mix p, let loss(p) be the best win rate of any single team against p, minus 1/2. It is at least 0, and it is 0 only if p is settled.

On the mixes with share at least u, none is settled, so the loss has a positive minimum there. So for some small slope s > 0, every mix has loss at least s times its average value. By the minimax theorem, a single mix c scores at least 1/2 + s · value(j) against every team j. It is an answer with g = s(1 − u) and b = su, and b / (b + g) = u.

## Result 3

Use the suspect x, a field of n teams that are even with each other, and n untried teams that are even with each other. The field beats the untried teams 1/2 + b of the time, for a small b > 0. The suspect beats the field a of the time.

- Without x, playing the field evenly is settled. Every settled mix scores at most 1/2 against it, and that forces the share of the untried teams to be 0.
- In the first metagame, x also beats the untried teams a of the time. Then x beats everything, so every settled mix is all x.
- In the second, the untried teams beat x with probability 1/2 + g. Playing them evenly is an answer to x, so by result 1 the share of x is at most b / (b + g), which is as small as we like when b is small. Suspect, field and untried teams form a cycle, and mixing them in the right proportions is settled. With n large, every single team's share is small.

## Result 4

The three teams form a cycle: the suspect beats the standard team by e = a − 1/2, the tweaked team beats the suspect by g, and the standard team beats the tweaked team by b. The only settled mix has shares proportional to b, g and e. So the suspect's settled usage is s₀ = b / (b + g + e).

Against a mix with a share s of the suspect and the rest standard teams, the tweaked team scores s(1/2 + g) + (1 − s)(1/2 − b), and the standard team scores s(1/2 − e) + (1 − s)/2. The first is larger exactly when s(g + e + b) > b, which is s > s₀.

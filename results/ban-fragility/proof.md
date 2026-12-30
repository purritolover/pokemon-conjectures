# Proof

The sections up to "An open case" are about banning single teams, and there k is the number of teams left after a ban. The later sections are about banning Pokémon, and there k is the number of Pokémon on a team and j the number of teams left. Parts that are not checked in Lean say so here or in the [README](README.md).

## Setting

A metagame is a tournament on n teams. Write s(a, b) = 1 if a beats b, −1 if b beats a, and s(a, a) = 0. For a mixed strategy q, let q·b = Σ q(a) s(a, b) be its average score against b. A strategy on the allowed teams is optimal if it scores at least 0 against every allowed team.

Known facts (Fisher–Ryan; Laffond–Laslier–Le Breton), also proved in the Lean files:

1. There is exactly one optimal strategy, and it uses an odd number of teams. The reason is that the score matrix of an even number of teams has odd determinant.
2. It scores exactly 0 against each team it uses, and strictly more than 0 against each allowed team it does not use.

Let p be the optimal strategy of a healthy metagame. Then p(a) > 0 and p·a = 0 for every a.

## The main inequality

Let v be a team that p uses least. Ban v. Let q be the new optimal strategy, C the set of teams it uses, and N a positive integer such that all the numbers N q(a) are integers. Let R be the set of teams other than v that are not in C.

Since s is antisymmetric and p·a = 0 for all a, we have Σ p(w) (q·w) = 0, summing over all teams w. Teams in C contribute 0, so

    Σ over w in R of p(w) (q·w)  =  p(v) · (−q·v)  ≤  p(v).

Each q·w with w in R is positive and a multiple of 1/N, so it is at least 1/N. Also p(w) ≥ p(v). So |R| p(v) / N ≤ p(v), which gives |R| ≤ N, that is

    n ≤ N + |C| + 1.

## At most three teams left

If |C| = 1, then N = 1 and n ≤ 3. If |C| = 3, then q uses three teams in a cycle, a third of the time each, so N = 3 and n ≤ 7. Since n is odd, and n = 1 leaves nothing after a ban, n is 3, 5 or 7.

For n = 3 and n = 5, a ban leaves two or four teams, and the new strategy uses an odd number of them, so at most three.

**n = 7.** Here |C| = |R| = 3 and every step above is an equality. So v beats all of C, every w in R has p(w) = p(v), and q·w = 1/3. Now p·v = 0 says that the weight of the teams beating v equals the weight of those it beats. So C has weight at most 3p(v), and the total weight 1 is at most 7p(v). As p(v) is the smallest weight, all weights are 1/7.

So every team is a least-used team, and the conclusions hold for every v. Uniform weights mean that every team beats exactly three others, so C is the set of teams that v beats. The scores 0 on C and 1/3 on R say that every team w ≠ v beats exactly one team that v beats. So any two teams have exactly one common victim. A short case check shows that this determines the metagame: if v beats a, b, c with a → b → c → a, the three other teams x, y, z are forced to satisfy

- x → a, y → b, z → c, and x → z → y → x, and x, y, z all beat v;
- a → y, z; b → x, z; c → x, y.

This is the metagame in which i beats i+1, i+2 and i+4 modulo 7. It has the property by the last section, with t = 1.

## At most k teams left

Fix a team u in C and let B be the score matrix of the other teams of C, which has nonzero determinant. By Cramer's rule, q is proportional to an integer vector whose entries are, up to sign, determinants of matrices of size |C| − 1 with entries 0, 1 and −1. Each is at most (|C| − 1)! in absolute value. Taking N to be the sum of their absolute values gives N ≤ |C|!, so n ≤ k! + k + 1.

## Examples with 2k + 1 teams

Call a metagame balanced if every team beats exactly k = 2t + 1 others and every two teams have exactly t common victims. Counting gives n = 4t + 3 = 2k + 1. The uniform strategy scores 0 against everyone, so the metagame is healthy. Ban v and play the k teams that v beats equally often. Against any other team w, exactly t of these lose to w. So at least t beat w, and the score is at least 0. The new optimal strategy therefore uses at most k teams.

For a prime q ≡ 3 (mod 4), the quadratic residue tournament on q vertices is balanced (a classical fact), so this happens for infinitely many k.

## An open case

Let f(k) be the largest size of a healthy metagame in which every ban leaves at most k teams. Then f(1) = 3 and f(3) = 7. For k = 5, the optimal strategies on five teams have N = 5 or N = 9, so 11 ≤ f(5) ≤ 15. We do not know whether f(5) is 11, 13 or 15, or whether f(k) can ever exceed 2k + 1.

## Banning a Pokémon

Now each team has at most k Pokémon, and banning a Pokémon removes every team that has it. Let x be the optimal strategy of the whole metagame. It need not use every team. The usage of a Pokémon is the total x-weight of the teams that have it. Let c have the least positive usage e. Ban c, and let q, C and N be as before.

Every team scores at most 0 against x, so Σ x(w) (q·w) ≤ 0. Teams in C contribute 0. Legal teams outside C contribute at least x(w)/N. Banned teams have weight e and contribute at least −e. So the legal teams outside C have weight at most N e, and all teams outside C have weight at most (N + 1) e.

The teams in C have at most k|C| Pokémon. Any other viable Pokémon has usage at least e, all of it from teams outside C. Those teams supply at most k (N + 1) e usage in total, so there are at most k (N + 1) such Pokémon. Altogether there are at most k (|C| + N + 1). This is 3k if |C| = 1 and 7k if |C| = 3. In general N ≤ |C|!, which gives (j! + j + 1) k.

If banning c leaves no legal team, then c is on every team and e = 1. Then every viable Pokémon is on every team in use, so there are at most k.

**Reaching 7k.** Take 7k Pokémon split into seven teams of k that beat each other as in the seven-team metagame, and let every other choice of k Pokémon lose to all seven. A ban removes exactly one of the seven, and playing the three teams it beat equally often is optimal.

## Banning a most-used Pokémon

Take a team u, a team v and a cycle R of 2m + 1 teams in which each team beats the next m. Let v beat u, u beat all of R, and all of R beat v. Give these 2m + 3 teams k Pokémon each, with none shared, and let every other choice of k Pokémon lose to all of them.

Playing u a third of the time, v a third, and R evenly for the rest scores 0 against each of these teams, so it is optimal. The Pokémon of u and v have usage 1/3. Those of R have usage 1/(3(2m + 1)), which is no more.

- Ban a Pokémon of v. Then u beats every team that is left, so one team is viable.
- Ban a Pokémon of u. Then playing R evenly scores 0 within R and wins against the rest, so all 2m + 1 teams of R are viable.

**Without the tie** (not checked in Lean, m ≥ 1). Put one Pokémon of v on one team of R as well. It is now strictly the most used, and banning it still leaves only u. For the harmless ban, instead replace v by three teams in a cycle that share no Pokémon. Each has usage 1/9, so the k Pokémon of u are strictly ahead of all others, and banning one of them leaves R.

## Making a Pokémon mandatory

**Example.** Take teams A, B, Z with A beating B, B beating Z and Z beating A, and a cycle F of 2m + 1 teams in which each beats the next m. Let A and B beat all of F, and all of F beat Z. Playing A, B and Z a third of the time each scores 1/3 against F, so only these three are viable. Let A and B share a Pokémon c, let all of F share a Pokémon g, and let there be no other sharing. Banning c leaves Z and F. Playing F evenly scores 0 within F and 1 against Z, so exactly the 2m + 1 teams of F are viable, and g is on all of them. Its usage goes from 0 to 1. Here c has usage 2/3.

**Limit.** Ban c, and suppose every team in C, the set of viable teams afterwards, has g. By the inequality used for Pokémon bans, the teams outside C had weight at most (N + 1) usage(c). The teams in C had weight at most usage(g). The two add up to at least 1:

    usage(g) + (N + 1) usage(c) ≥ 1.

Here N ≤ 3 if |C| ≤ 3, and N ≤ |C|! in general.

**The limit is reached** (not checked in Lean). In a balanced metagame with 2k + 1 teams, let c be only on team v, and g on exactly the k teams that v beats. Before the ban, c has usage 1/(2k + 1) and g has usage k/(2k + 1). After it, those k teams are the viable ones, so g has usage 1. The weights are all 1/k, so N = k, and both sides of the inequality are equal. For k = 3 this is the seven-team metagame. For large k, a Pokémon with usage close to 0 is banned and one with usage just under 1/2 becomes mandatory.

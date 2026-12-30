# How many Pokémon can a fragile metagame have?

Here a *team* means one complete build that a player could bring to a match. Every matchup between two different teams is assumed to have a clear winner. A Pokémon or team is *viable* if the optimal strategy uses it.

**Question** (posed by August Norman and Claude, not taken from a paper). How many viable Pokémon can a metagame have if banning **any one** of them leaves at most three viable teams?

**Answer.** With teams of six, at most 42, and 42 is reached. With teams of k Pokémon, the maximum is 7k.

Three viable teams is just the threshold we started from, not a claim about what makes a metagame healthy.

**Other thresholds.** If any ban leaves at most j viable teams, there are at most (j! + j + 1)k viable Pokémon. So for any threshold, a metagame with enough viable Pokémon has a ban that leaves more viable teams than that. "Enough" grows very fast: with teams of six, the formula gives 756 Pokémon for j = 5 and more than 21 million for j = 10. The proof shows that banning the least-used viable Pokémon is such a ban. This general bound is probably far from the best possible.

**Banning a most-used Pokémon.** Here there is no limit, and usage says nothing about the damage. For every k ≥ 1 and m ≥ 0 there is a metagame with (2m + 3)k viable Pokémon in which two Pokémon are tied for the highest usage, a third each. Banning one leaves a single viable team. Banning the other leaves 2m + 1 viable teams. Compare the least-used viable Pokémon: once a metagame has enough viable Pokémon, banning that one is always safe in the sense above, which only counts viable teams.

**A ban can add variety and still make one Pokémon mandatory.** For every odd n there is a metagame with three viable teams in which some ban leaves n viable teams, all sharing a Pokémon that no viable team had before. With freely chosen matchups this is easy to arrange. The limit is more interesting: if a ban leaves at most three viable teams and Pokémon g is on all of them, then before the ban

usage(g) + 4 · usage(banned) ≥ 1.

So a Pokémon with usage u can only become mandatory in this way if the banned one had usage at least (1 − u)/4. This is best possible. If the ban leaves at most j viable teams, 4 becomes j! + 1, which is probably far from best possible.

**Banning single teams.** If instead any ban of one team leaves at most three viable teams, and every team was viable, there were at most seven teams. Those with three or five teams all have this property. With seven there is exactly one: team i beats teams i+1, i+2 and i+4, counting modulo 7. If any such ban leaves at most j viable teams, there were at most j! + j + 1 teams.

The proof is in [`proof.md`](proof.md).

## What the model leaves out

- Every matchup is a certain win or loss. Real matchups are probabilities, and the bound does not apply to them as stated.
- Even matchups are not allowed. With them the limit disappears for a trivial reason: if every matchup is even, any mixture of teams is optimal.
- The example with 42 Pokémon is abstract. We have not tried to build it with real Pokémon.
- The statement is about *every* ban. For *one* well-chosen ban there is no limit on the size. Take teams u and v and any healthy metagame R, where v beats u, u beats all of R, and every team in R beats v. Banning v leaves u beating everything.

## Status

- **Lean:** Checked: the bound 7k, that it is reached, the bound (j! + j + 1)k, the statement about most-used Pokémon, the two statements about mandatory Pokémon, the team versions above, that there is always exactly one optimal strategy, and that "balanced" metagames (defined in the proof) reach 2k + 1 teams. The statements are in [`lean/MetaBan/Statement.lean`](lean/MetaBan/Statement.lean). Not checked in Lean: that the least-used Pokémon is always a safe ban (the Lean statement says that *some* ban is safe), that balanced metagames exist for infinitely many sizes (a classical fact), that the factor 4 is best possible, the parts of the proof marked "not checked in Lean", the section "An open case", and the remarks under "What the model leaves out". There is no `sorry`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`. A build from a clean checkout passed on 30 December 2026.
- **Human review:** No human mathematician has reviewed the proof, as far as we know.
- **Earlier answers:** We searched the web on 30 December 2026 and found none. It was not a full literature review. We also searched the text of a recent paper on the same optimal strategies, [arXiv:2612.25125](https://arxiv.org/abs/2612.25125), and found nothing on this question.

## How this was made

August Norman suggested looking for a question in Pokémon and chose the question about bans from three proposals. August then pointed out that a metagame should be measured in Pokémon, not teams, which led to the main question. Claude (Opus 5.6, Anthropic) worded the question, found the proof, and wrote the text, the scripts and the Lean proof.

## What is new and what is not

- The game itself is well studied under the name *tournament game*. That its optimal strategy is unique and uses an odd number of teams is due to D. C. Fisher and J. Ryan, and to G. Laffond, J.-F. Laslier and M. Le Breton. The set of teams used is called the *bipartisan set*.
- The seven-team example is the quadratic residue (Paley) tournament. "Balanced" metagames are known as doubly regular tournaments.
- What appears to be new is the question about bans and its answer.

## How to run the checks

These test the team version only.

The script lists every metagame with 3, 5, 7 or 9 teams up to renaming and tests each one. Run it in this folder. It needs a C++ compiler, Python 3 and `gentourng` from [nauty](https://pallini.di.uniroma1.it/) (Debian and Ubuntu call it `nauty-gentourng`), and takes under a minute.

```
g++ -O2 -o ban_filter checks/ban_filter.cpp
for n in 3 5 7 9; do gentourng -q $n | ./ban_filter $n | python3 checks/healthy_filter.py $n; done
```

It finds 1, 2, 1 and 0 metagames.

## How to check the Lean proof

Install Lean through [elan](https://github.com/leanprover/elan). The first `lake` command downloads several gigabytes, and the build then takes a few minutes.

```
cd lean
lake exe cache get
lake build
```

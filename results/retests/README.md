# Can a healthy Pokémon fail a suspect test?

**Question** (posed by August Norman and Claude, not taken from a paper). A suspect test runs for a limited time. Could a Pokémon that would be fine once everyone has adapted look exactly like a broken one during the test?

**Answer.** Yes, in the model below, if nobody brings the right answer to it during the test.

This will not surprise players: it is a precise version of "give the metagame time to settle". It does not show that any real suspect test went wrong.

## The model

- Players pick whole teams, and each pair of teams has a win probability.
- A mix of teams is **settled** if no team beats it more than half the time.
- The suspect's **settled usage** is the total share of the teams that carry it in a settled mix.

## Results

1. **One good answer caps usage.** Suppose some team, or mix of teams, beats every team with the suspect at least 50% + g of the time, and every other team at least 50% − b. Then the suspect's settled usage is at most b / (b + g). How well the suspect does against anything else does not matter. For example, 70% against the suspect and at least 48% against the rest gives at most 1/11, about 9%.
2. **Such an answer always exists.** If the suspect's settled usage is always below u, some team or mix proves through result 1 that it is at most u.
3. **Same test, opposite truth.** Take any early win rate above 50% and any small edge g > 0. There are two metagames that agree on every matchup, except the suspect against certain teams that no settled mix used before the suspect arrived. In both, the suspect beats every other team at that early win rate.
   - In the first metagame, the suspect takes over completely.
   - In the second, each of the unused teams beats the suspect 50% + g of the time. The suspect's settled usage is as small as you like, and there is a settled mix in which every team is used and none has more than a tiny share.
4. **Adapting pays off only after overuse.** Take three teams: one with the suspect, a standard team, and the standard team with a tweak that beats the suspect but costs a little elsewhere. Before anyone has the tweak, it does better than the standard team exactly when the suspect's usage is above its settled usage.

**What result 3 means.** If nobody brings the unused teams during the test, the results have the same probabilities in both metagames. So no voting rule based only on those results can be right in both. This last step is a remark in words and is not part of the Lean statement.

Proof sketches are in [`proof.md`](proof.md), and the full proofs are in [`lean/`](lean/).

## What the model leaves out

- **Time.** It does not say how long a test should run. That needs a rate at which players switch teams, and we have no data for one.
- **People.** Real voters also use experience, theory and discussion, not only results.
- **Reality.** The two metagames in result 3 are built on purpose. They say nothing about how often this happens.

## Status

- **Lean:** results 1 to 4 are checked. The statements are in [`lean/Retest/Statement.lean`](lean/Retest/Statement.lean). There is no `sorry`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`. A build from a clean checkout passed on 30 December 2026.
- **Human review:** No human mathematician has reviewed the proof, as far as we know.
- **Earlier answers:** We only did a short web search, in December 2026. It was not a literature review.

## What is new and what is not

- Results 1 and 2 are linear programming duality applied to a symmetric game. Result 4 is short algebra.
- We have not found result 3 stated elsewhere, but it is a simple construction.

## How to check the Lean proof

Install Lean through [elan](https://github.com/leanprover/elan). The first `lake` command downloads several gigabytes, and the build then takes a few minutes.

```
cd lean
lake exe cache get
lake build
```

## How this was made

August Norman asked how a healthy Pokémon could fail a suspect test, and described how players adapt. Claude (Opus 5.6, Anthropic) set up the model, found the proofs, and wrote the text and the Lean proof.

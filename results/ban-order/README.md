# Does the order of bans matter?

**This is a fun result about a simple model. It is not advice for Smogon or any other tiering council.** Real tiering decisions depend on much that the model leaves out.

**Question** (posed by August Norman and Claude). Two tiering councils start from the same metagame and follow the same rules, but ban things in a different order. Can they end with different ban lists? How different?

## The model

- There is a finite set of elements, each legal or banned (simple bans only).
- Every pairing has a win probability, and every element has a fixed usage weight.
- An element is **too strong** in a format if its usage-weighted average win rate against the other legal elements is above a cutoff, such as 60%.
- A council may ban one element that is too strong, or retest one banned element and free it if it would not be too strong.
- A format is **final** if nothing legal is too strong and every single retest fails.

## Answers

All six are proved in Lean. The first two hold for any usage weights. The examples in 3 to 6 use equal usage.

1. **At a cutoff of exactly 50%, order cannot change the ending.** There is at most one final format. If it exists, then from any format some ban or retest leads one step closer to it.
2. **Above 50%, two endings can differ, but not by a small trade.** If `a` elements are legal only in the first ending and `b` only in the second, and usage is equal, then (a − b)² > a + b. So no one-for-one swap leads from one ending to another. If one ban has to be traded for unbans, at least four elements must come back.
3. **That rule is exact.** Every pair (a, b) allowed by it occurs, for every cutoff strictly between 50% and 100%.
4. **Banning the strongest element first is no protection.** For every such cutoff and every n, there is a metagame that one ban settles, but where always banning a strongest element, one at a time, ends in a final format with at least n bans.
5. **Small packages do not repair it.** For every such cutoff and every n, there is a metagame where one council needs one ban and another makes at least n. From the second ending, any set of fewer than n simultaneous changes that brings something back leaves something too strong.
6. **Bans and retests can go on forever.** For every cutoff from 50% up to but not including 100%, there are three elements for which no format is final.

## Two examples at a 60% cutoff

**One ban or five.** Seven ordinary Pokémon are even with each other. A culprit always beats all seven. Four abusers beat the ordinary ones 9/14 of the time (about 64%), are even with each other, and always beat the culprit. Banning the culprit settles the format. Banning the four abusers first leaves the culprit too strong, so it goes too. Then every single retest fails, and so does every retest of two or three abusers together. All four together pass.

**An endless loop.** A always beats B, B always beats C, and A against C is even. Ban A, then B. Now A is fine, so free A. Now B is fine, so free B. Now A is too strong again.

## Where the question came from

Smogon's coverage of the [Tera Blast suspect test](https://www.smogon.com/articles/ou-suspect-terablast) says that the move "contributed to the bans of at least four Pokémon from OU" in Scarlet and Violet. Tera Blast was later banned itself. Regieleki was then freed straight away, while retests of [Volcarona](https://www.smogon.com/articles/sv-volcarona-retest) and [Roaring Moon](https://www.smogon.com/articles/2026-ou-rmoon) failed, with 37.4% and 55% of the votes where 60% was needed. That made us wonder what would happen in a model where the culprit is banned last. Nothing here says that any of those decisions was wrong: the articles give other reasons to keep both Pokémon banned.

## What the model leaves out

- Real elements appear in teams of six. The model gives each pair of elements a win rate, so it does not describe moves, items or abilities well, and Tera Blast is a move.
- Usage does not shift after a ban, apart from rescaling.
- Smogon has no win-rate cutoff. Councils and voters use judgement, and a suspect test is a vote.
- The gaps in 4 and 5 are worst cases, built on purpose. They say nothing about how often this happens.
- Answer 2 compares final formats. A swap can still be a useful step on the way to one.

## Status

- **Lean:** answers 1 to 6 are checked. The statements are in [`lean/BanOrder/Statement.lean`](lean/BanOrder/Statement.lean). There is no `sorry`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`. A build from a clean checkout passed on 30 December 2026. The two examples were checked by the script instead. The weighted inequality in [`proof.md`](proof.md) is part of the Lean statement.
- **Human review:** none so far.
- **Earlier answers:** a short web search on 30 December 2026 found none. It was not a full literature review.

## What is new and what is not

- With an arbitrary rule for "too strong", this is an *asynchronous Boolean network*, a well-studied model in biology. Known theorems there ([this paper](https://arxiv.org/abs/1509.07702) describes them) say that several endings need a "positive" cycle of influences, and that having no ending needs a "negative" one.
- If "too strong" just means "part of a forbidden combination", ban lists are hitting sets, and the n against 1 gap is the well-known star graph.
- What appears to be new is taking "too strong" from win rates, and answers 1 to 5 in that setting. The proofs of 1 and 2 are short: they add up win rates, using that the two sides of a matchup sum to 1.

## Open

- When a final format exists above 50%, can it always be reached? We do not know.
- Is there a simple rule that always gets close to the fewest bans?

## How to run

The script needs only Python 3. For the Lean proof, install Lean through [elan](https://github.com/leanprover/elan). The first `lake` command downloads several gigabytes, and the build then takes a few minutes.

```
python3 checks/ban_order_check.py
cd lean && lake exe cache get && lake build
```

## How this was made

August Norman raised the question, chose simple bans only, and asked for retests to be included. Claude (Opus 5.6, Anthropic) set up the model, found the proofs, and wrote the text, the script and the Lean proof.

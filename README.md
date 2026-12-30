# Pokémon conjectures

Maths questions inspired by competitive Pokémon, with proofs. August Norman and Claude, an AI model made by Anthropic, came up with these questions themselves. **They are not published open problems**, and nobody was waiting for the answers. We just thought they were fun.

## Results

| Question | Short answer | Checked in Lean |
|---|---|---|
| [How many Pokémon can a fragile metagame have?](results/ban-fragility/) | If banning any one viable Pokémon always leaves at most three viable teams, there are at most 42 viable Pokémon. A made-up metagame reaches 42 | Yes, the main results. Some extra remarks are proved only by hand |
| [Does the order of bans matter?](results/ban-order/) | Yes. One council can need a single ban where another, following the same rules, needs as many as you like. Some councils ban and unban forever | Yes, all six results. The two worked examples are checked by a script |
| [Can a healthy Pokémon fail a suspect test?](results/retests/) | Yes. A healthy Pokémon and a broken one can look exactly the same if nobody brings the right answer during the test | Yes, all four results |

There are also some [charts of what happened when Chien-Pao was banned](charts/) from Gen 9 OU, made from Smogon's public stats. Those are data, not proofs.

There is also a [comparison of skill in chess and VGC](charts/chess-vs-vgc/). August guessed that one game of chess is worth a best of three in VGC. For one rapid game between players in the same event, which is the case August had in mind, the data fits the guess. Other comparisons, such as strong players only, put one chess game at anywhere from best of 5 to best of 17. All of this compares two groups of players as well as two games, so it doesn't settle the question.

## A little more detail

**Fragile metagames.** Banning the *least* used viable Pokémon is safe once a metagame is big enough, if all you count is viable teams. Banning a *most* used one can do almost anything: two Pokémon can be tied for the top spot, where banning one leaves a single viable team and banning the other leaves hundreds. What matters is what a Pokémon was holding back, and usage does not show that. A ban can also add viable teams and still make one Pokémon mandatory.

**Ban order.** This is a fun result about a simple model, not advice for Smogon. In one example, banning the culprit first settles everything with one ban. Banning its four abusers first leads to five bans, and after that every single retest fails.

**Failed retests.** Players already say "give the metagame time to settle". This makes that precise, and gives a formula for how good an answer to a Pokémon has to be to keep its usage down.

## What the models assume

These are models, and real Pokémon is messier. Each one simplifies in its own way:

| Result | What it assumes |
|---|---|
| Fragile metagames | Every matchup between two different teams is a certain win or loss. "Viable" means that the best overall strategy uses it |
| Ban order | Every *pair of Pokémon* has a win rate, and teams of six are ignored. "Too strong" means an average win rate above a fixed cutoff, which is not how Smogon decides |
| Failed retests | Every pair of teams has a win probability, and players end up at a mix of teams that no team beats more than half the time |

The extreme examples are built on purpose. They show what can happen in the model, not how often it happens in a real metagame.

## What "checked in Lean" means

A computer has verified every step of the proof, using the [Lean](https://lean-lang.org/) proof assistant. The proofs have no gaps (`sorry`) and use only Lean's three standard axioms. Lean checks that the maths is right. It does not check that the model fits real Pokémon. The checks were run within this project, and no human mathematician has reviewed the proofs, as far as we know. Each result's page says which parts are not checked.

We searched the web for earlier answers, but only briefly, so something here may already be known.

## How this is made

August Norman directs the project, chooses the questions and brings the Pokémon knowledge. Claude (Anthropic) finds the proofs and writes the text, Lean files and scripts. Each page says who did what.

August's other project, [open-problems](https://github.com/purritolover/open-problems), has answers to questions that mathematicians published.

## Corrections

Corrections are welcome, about the maths or about Pokémon: please [open an issue](https://github.com/purritolover/pokemon-conjectures/issues).

## License

Code, including Lean files, is under the Apache License 2.0, see [`LICENSE`](LICENSE). Text and charts are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The usage stats come from [Smogon](https://www.smogon.com/stats/).

This is a fan project. It is not affiliated with Smogon, Nintendo, Game Freak or The Pokémon Company.

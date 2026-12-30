# Is one game of chess worth a best of three in VGC?

August Norman guessed that one game of chess tells you as much about who is better as a best of three in VGC, the official Pokémon doubles format. This is a data comparison, not a proof.

**Answer: the guess fits the comparison it was about.** Among players in the same event, the skill gap is 1.4 times wider in one rapid chess game than in one VGC game (95% range 1.2 to 1.6). A best of three needs about 1.5. That agrees with the guess but doesn't prove it, because this compares two groups of players as well as two games.

**When this was chosen:** August clarified that the guess meant one rapid game between players in the same event after seeing all the results below. It is the closest match to how VGC tournaments are played, but it is also the only comparison here whose best estimate agrees with the guess. The best estimates from the others put one chess game at best of 5 to best of 17.

![How many VGC games equal one chess game, for strong players and for tournament entrants. Players in the same event, rapid chess: best of 3. The others run from best of 5 to best of 17](chart.png)

"Skill gap" means the standard deviation of player skill, in log-odds of winning. The guess needs the gap to be about 1.5 times wider in a chess game than in a VGC game.

## Tournament players

The first row is the main comparison. Only the ladder row uses Showdown.

| Comparison | Chess game | VGC game | Ratio (95%, chance only) |
|---|---|---|---|
| Rapid, players in the same event | 0.96 | 0.69 | 1.4 (1.2 to 1.6) |
| Blitz, players in the same event | 1.38 | 0.69 | 2.0 (1.7 to 2.4) |
| Rapid, all entrants together | 1.37 | 0.57 | 2.4 (2.1 to 2.7) |
| Blitz, all entrants together | 1.94 | 0.57 | 3.4 (3.0 to 3.8) |
| Ladders (rough) | 1.2 to 1.3 | 0.35 to 0.53 | 2.3 to 3.7 |

How firm is the 1.4?
- The 1.2 to 1.6 range covers chance only, not the difference between the two groups of players.
- Dropping new chess accounts gives 1.2. Keeping only chess events of 40 or more players gives 1.3.
- **Against real best of three sets, chess comes out slightly ahead.** The gap on whole VGC sets was 0.78, so one rapid game shows a gap 1.2 times wider than a real set (95% range 1.05 to 1.44). An exact match would be 1.0.

## Strong players only

Showdown may have more children and beginners than chess sites do, so this version keeps only games where both players were highly rated. Ratings on the two sites don't mean the same thing, so the cutoffs are the same top share of each ladder, counted by games played.

| Games where both players are in the | Against | Ratio (95%, chance only) | One chess game is about |
|---|---|---|---|
| Top 25% | Rapid | 2.8 (2.1 to 3.7) | best of 11 (7 to 21) |
| Top 25% | Blitz | 3.3 (2.6 to 4.2) | best of 17 (9 to 27) |
| Top 10% | Rapid | 2.7 (1.7 to 4.2) | best of 11 (3 to 27) |
| Top 10% | Blitz | 3.2 (2.0 to 4.7) | best of 15 (5 to 35) |

- **Removing beginners did not bring the games closer.** Dropping the lower-rated half of Showdown accounts shrank the gap between a top 1% and a top 10% account, from 0.34 to 0.24 in Reg F and from 0.30 to 0.24 in Reg I. A smaller VGC gap means a larger ratio.
- **Cutoffs:** about 1484 and 1589 on Showdown Reg F, 1394 and 1474 on Reg I, 1739 and 1923 on Lichess rapid, 1880 and 2073 on Lichess blitz.
- **How skill was judged:** by current rating plus the account's own earlier average and peak. Showdown ratings are noisy, and this found more real skill than the current rating alone.
- **Correction:** on simulated ladders this method made the ratio 20% (top 25%) and 13% (top 10%) too big, so the ratios above are divided by that. Uncorrected they are 3.3, 4.0, 3.0 and 3.6. The size of the correction depends on how realistic the simulation is.

## Turning a ratio into a number of games

If every game is independent, a best of N multiplies a small edge by N·C(N−1, (N−1)/2) / 2^(N−1).

| Set | Best of 3 | 5 | 7 | 9 | 11 | 15 | 17 | 21 |
|---|---|---|---|---|---|---|---|---|
| Multiplier | 1.50 | 1.88 | 2.19 | 2.46 | 2.71 | 3.14 | 3.34 | 3.70 |

For all tournament entrants this gives best of 9 (7 to 11) for rapid and best of 17 (15 to 21) for blitz. For players in the same event it gives best of 3 (1 to 3) and best of 5 (3 to 9).

**Real sets would need more games.** Players keep the same team for a whole set, so a bad matchup can carry over. A simple model of that, matched to the 58.8% of sets that end 2-0, predicts a best of three multiplier of 1.36 to 1.39, close to the 1.39 measured. In that model a best of 11 only reaches about 1.9 to 2.0, and even a best of 101 only reaches about 2.3 to 2.6. If it is right, a single fixed-team set may never match a chess game for strong players. You would need separate sets with fresh teams or opponents.

## The 1.5 prediction
- If games are independent, a best of three multiplies the log-odds by 1.50 for tiny edges and 1.56 at a 90% match win rate.
- In real VGC sets the multiplier was 1.39 (95% range 1.21 to 1.44). Skills were fitted on half the events and tested on the other half. 58.8% of sets ended 2-0. The likely cause is that a set keeps the same two teams, so a bad matchup carries over. That cause was not tested.
- Skill gap measured directly on whole VGC sets: 0.71 (all entrants), 0.78 (same event).

## Data
- VGC: 53 of the largest events on the Limitless tournament API, July to December 2026; 37,591 best-of-three sets with game scores. These are online community events, not official regionals.
- Chess: the first 2.1 million rated games of November 2026 from database.lichess.org (under a day of play). It contains 205 usable Swiss events, 11,957 games.
- Ladder: about 400,000 VGC 2026 replays (Reg F and Reg I) from the public Hugging Face dataset HolidayOugi/pokemon-showdown-replays.

## Method
Bradley-Terry model, skills normally distributed, fitted by MCMC. Pairings in a Swiss event depend on earlier results, which this method allows for when all results are included. Chess pairings also use ratings, so the chess fits include them. A chess draw counts as half a win. In six simulated tests, the 95% range contained the true value every time, though the simple Swiss fits were imprecise.

Two simpler methods failed the simulated tests and were dropped. Ladder fits still came out 16 to 29% too small in simulation, which is why the ladder row is only rough. The strong-player comparison uses a different method that conditions on the ratings the ladders pair by.

## What could change the answer
- **Who plays.** The result compares two sets of players as well as two games. Chess entrants may simply vary more in ability. No data here links the two groups.
- Dropping new accounts from rapid chess gives 3.0 (all entrants) and 1.2 (same event). Keeping only rapid events of 40 or more players gives 2.1 and 1.3.
- Keeping only VGC players with 3 or more events lowers the VGC gap to 0.43, which would raise the ratio.
- 7,100 VGC sets with no game scores were left out of the main fits. Including them lowers the whole-set gap from 0.71 to 0.60.
- The top 10% and top 25% are shares of each site's own players. If one site has stronger players overall, the same share still means different things.
- Saved Showdown replays are not a random sample of ladder games.

## Earlier work
- Duersch, Lambrecht and Oechssler, ["Measuring skill and chance in games"](https://www.awi.uni-heidelberg.de/md/awi/professuren/with2/duersch_lambrecht_oechssler_2017_dp0643.pdf) (2017 working paper), compares games by rating spread. It says that poker contains about as much skill as chess when 3 out of 4 chess games are replaced by a coin flip. Pokémon is not included.
- A short search found no chess and VGC comparison like this one.

## Code

The scripts in `code/` are the ones used for the analysis, kept as a record. They are not a one-command pipeline: they expect the downloaded data in the working folder, and we have not rerun them from scratch. The raw data is not stored here because it contains player names.

| Script | What it does |
|---|---|
| `lim.py`, `liparse.py`, `psparse.py`, `ps0.py` | download or read the Limitless, Lichess and Showdown data |
| `mc.py`, `main1.py` | the skill model, and the main tournament fits |
| `amp.py`, `p15.py` | the best-of-three multiplier in real sets, and in theory |
| `sens.py`, `lad2.py` | the checks under "What could change the answer", and the ladder fits |
| `hi.py`, `hisim.py`, `hisim2.py`, `hireal.py`, `hi2.py`, `hi3.py` | the strong-player comparison and its simulated tests |
| `bestof.py` | turns a ratio into a set length, with and without carried-over matchups |
| `mctest.py`, `ladsim.py`, `ladsim2.py` | tests on simulated players |
| `bt.py`, `core.py`, `fe.py`, `sw.py`, `sw2.py` | shared code, and simpler methods that were dropped |
| `chart.py` | draws the chart from the fitted numbers |

`p15.py` needs only Python, `bestof.py` needs numpy and scipy, and `chart.py` needs those and matplotlib. All three run without the data.

## How this was made

August Norman made the guess, and asked for the strong-player comparison and the number of games. Claude (Opus 5.6, Anthropic) collected the data, chose the method, wrote the code and drew the chart. No statistician has reviewed it, as far as we know.

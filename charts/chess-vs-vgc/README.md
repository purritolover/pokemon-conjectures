# Is one game of chess worth a best of three in VGC?

August Norman guessed that one game of chess tells you as much about who is better as a best of three in VGC, the official Pokémon doubles format. This is a data comparison, not a proof.

**Answer: probably worth more, but the data can't settle it.** It compares two groups of players as well as two games, and chess events may simply attract a wider mix of beginners and experts.

![In four tournament comparisons the skill gap in one chess game is 1.4, 2.0, 2.4 and 3.4 times the gap in one VGC game. The guess needs 1.5](chart.png)

The skill gap is 1.4 to 3.4 times wider in a chess game than in a VGC game in the four main tournament comparisons. The guess needs about 1.5. Only one of the four comparisons agrees with it.

"Skill gap" means the standard deviation of player skill, in log-odds of winning.

| Comparison | Chess game | VGC game | Ratio (95%, chance only) |
|---|---|---|---|
| Rapid, players in the same event | 0.96 | 0.69 | 1.4 (1.2 to 1.6) |
| Blitz, players in the same event | 1.38 | 0.69 | 2.0 (1.7 to 2.4) |
| Rapid, all entrants together | 1.37 | 0.57 | 2.4 (2.1 to 2.7) |
| Blitz, all entrants together | 1.94 | 0.57 | 3.4 (3.0 to 3.8) |
| Ladders (rough) | 1.2 to 1.3 | 0.35 to 0.53 | 2.3 to 3.7 |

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

Two simpler methods failed the simulated tests and were dropped. Ladder fits still came out 16 to 29% too small in simulation, which is why the ladder row is only rough.

## What could change the answer
- **Who plays.** The result compares two sets of players as well as two games. Chess entrants may simply vary more in ability. No data here links the two groups.
- Dropping new accounts from rapid chess gives 3.0 (all entrants) and 1.2 (same event). Keeping only rapid events of 40 or more players gives 2.1 and 1.3.
- Keeping only VGC players with 3 or more events lowers the VGC gap to 0.43, which would raise the ratio.
- 7,100 VGC sets with no game scores were left out of the main fits. Including them lowers the whole-set gap from 0.71 to 0.60.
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
| `mctest.py`, `ladsim.py`, `ladsim2.py` | tests on simulated players |
| `bt.py`, `core.py`, `fe.py`, `sw.py`, `sw2.py` | shared code, and simpler methods that were dropped |
| `chart.py` | draws the chart from the fitted numbers |

`p15.py` needs only Python, and `chart.py` needs numpy and matplotlib. Both run without the data.

## How this was made

August Norman made the guess. Claude (Opus 5.6, Anthropic) collected the data, chose the method, wrote the code and drew the chart. No statistician has reviewed it, as far as we know.

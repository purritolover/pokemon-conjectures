# What happened when Chien-Pao was banned?

These charts use Smogon's public ladder stats. They are data, not proofs. The question behind them came from August Norman: did banning Chien-Pao from Gen 9 OU push Kingambit towards being mandatory?

![Kingambit went from 23% of high-rated OU teams in January 2023 to 45% in March, while it stayed at 8% in Anything Goes](kingambit.png)

Chien-Pao was on 29% of high-rated OU teams in January 2023. It was banned in February and is absent from the March stats.

- **Kingambit nearly doubled in OU**, from 23% of teams in January to 45% in March. In Anything Goes, where Chien-Pao stayed legal, it was at 8% in both months, then rose to 16% in April and fell again.
- **Teams became more offensive.** Teams that Smogon's stats label offense or hyper offense went from 45% to 64% over the same months. With the 1500 cutoff the change is much smaller, from 57% to 61%.
- **The mix of Pokémon did not get wider.** Half of all OU team slots went to 13 Pokémon in January and 12 in March.

**This does not prove that the ban was the cause.** Kingambit was already climbing, [Espathra was banned](https://www.smogon.com/forums/threads/espathra-is-banned-from-sv-ou.3716059/) from OU in the same month, and Kingambit faces very different Pokémon in Anything Goes. The later moves are even harder to read: Chien-Pao came back for a short time and was [banned again in June](https://www.smogon.com/forums/threads/chien-pao-zamazenta-crowned-are-banned-from-sv-ou.3722636/), close to several other bans.

![Among high-rated players, about 9 Pokémon fill half of all team slots in Anything Goes, against about 16 in OU](top-heavy.png)

Over the 12 months to November 2026, about 9 Pokémon filled half of all team slots in Anything Goes, against about 16 in OU. **With the 1500 cutoff this flips**, to about 33 in Anything Goes and 21 in OU. So only stronger players' teams are more top-heavy there.

One more number: in November 2026, the only month published so far, Alomomola was the most used Pokémon in Champions National Dex, on 37% of high-rated teams. Landorus-Therian was next at 29%.

## About the numbers

- The source is [smogon.com/stats](https://www.smogon.com/stats/), read on 30 December 2026.
- "High-rated" means Smogon's highest rating cutoff: 1825 in OU, 1760 in the other formats. These stats count strong players' teams more. They are not a list of only those players' teams.
- Each point is a whole month, so February 2023 mixes days before and after the ban.
- The stats count Pokémon, not sets or whole teams. They cannot show whether teams became harder to prepare for.
- The part-month files for the two DLC releases are left out.

## Files

| File | What it is |
|---|---|
| `usage.csv` | for each month, format and rating cutoff: Kingambit's usage, how many Pokémon fill half of all team slots, and the most used Pokémon |
| `styles.csv` | the share of OU teams labelled offense or hyper offense, December 2022 to August 2023 |
| `champions-natdex.csv` | the six most used Pokémon in Champions National Dex, November 2026 |
| `fetch_stats.py` | downloads the stats and writes the three files. Needs only Python 3 |
| `draw_charts.py` | draws the two charts from `usage.csv`. Needs matplotlib |

```
python3 fetch_stats.py
python3 draw_charts.py
```

August Norman asked for the charts and suggested the comparison with Anything Goes. Claude (Opus 5.6, Anthropic) collected the data, wrote the scripts and drew the charts.

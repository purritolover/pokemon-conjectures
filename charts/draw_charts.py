"""Draws the two charts from usage.csv. Needs matplotlib."""
import csv, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
OU, AG, INK, MUTED, GRID = "#257de0", "#f47230", "#191919", "#666666", "#dedede"
plt.rcParams.update({"font.size": 11, "text.color": INK, "axes.edgecolor": GRID,
                     "xtick.color": MUTED, "ytick.color": MUTED,
                     "xtick.major.size": 0, "ytick.major.size": 0})
rows = list(csv.DictReader(open(os.path.join(HERE, "usage.csv"))))
NAMES = "Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split()

def series(tier, cut, col):
    return [float(r[col]) for r in rows if (r["format"], r["rating_cutoff"]) == (tier, cut)]

months = [r["month"] for r in rows if (r["format"], r["rating_cutoff"]) == ("gen9ou", "1825")]

def axes(title, note, top):
    fig, ax = plt.subplots(figsize=(8.4, 4.4))
    fig.subplots_adjust(left=.07, right=.84, top=.80, bottom=.17)
    fig.text(.02, .93, title, fontsize=14, weight="bold")
    fig.text(.02, .865, note, color=MUTED)
    fig.text(.02, .03, "Source: Smogon monthly usage stats, smogon.com/stats. "
             "Rating cutoffs: 1825 in OU, 1760 in Anything Goes.", color=MUTED, fontsize=9)
    ax.set_ylim(0, top); ax.grid(axis="y", color=GRID); ax.set_axisbelow(True)
    for side in ("top", "right", "left"): ax.spines[side].set_visible(False)
    return fig, ax

def lines(ax, ou, ag, marker):
    for y, colour, name in ((ou, OU, "OU"), (ag, AG, "Anything Goes")):
        ax.plot(y, color=colour, lw=2, marker=marker, ms=8, mec="white", mew=1.5)
        ax.annotate(name, (len(y) - 1, y[-1]), (10, 0), textcoords="offset points", va="center")

# 1. Kingambit around the first Chien-Pao ban
n = 10
fig, ax = axes("Kingambit nearly doubled in OU around the Chien-Pao ban",
               "Share of teams using Kingambit, by month, among high-rated players", 60)
ou, ag = (series(t, c, "kingambit_usage_pct")[:n] for t, c in
          (("gen9ou", "1825"), ("gen9anythinggoes", "1760")))
ax.axvspan(2.5, 3.5, color="#efefef", zorder=0)
ax.text(3, 57, "Chien-Pao\nbanned", ha="center", va="top", color=MUTED, fontsize=9)
lines(ax, ou, ag, "o")
for i in (2, 4): ax.annotate(f"{ou[i]:.0f}%", (i, ou[i]), (0, 9), textcoords="offset points", ha="center")
ax.set_xticks(range(n), [NAMES[int(m[5:]) - 1] + ("\n" + m[:4] if i in (0, 2) else "")
                         for i, m in enumerate(months[:n])])
ax.yaxis.set_major_formatter("{x:.0f}%")
fig.savefig(os.path.join(HERE, "kingambit.png"), dpi=200)

# 2. How top-heavy each format is
fig, ax = axes("Among strong players, Anything Goes is more top-heavy than OU",
               "Number of Pokémon that fill half of all team slots, by month (fewer = more top-heavy)", 25)
lines(ax, *(series(t, c, "pokemon_filling_half_of_slots") for t, c in
            (("gen9ou", "1825"), ("gen9anythinggoes", "1760"))), None)
ticks = [i for i, m in enumerate(months) if m.endswith("-01")]
ax.set_xticks(ticks, ["Jan " + months[i][:4] for i in ticks])
fig.savefig(os.path.join(HERE, "top-heavy.png"), dpi=200)

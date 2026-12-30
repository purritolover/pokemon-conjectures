"""Downloads Smogon's monthly usage stats and writes usage.csv, styles.csv and
champions-natdex.csv. Standard library only. About 350 small requests, a minute or two."""
import csv, os, re, urllib.request
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = "https://www.smogon.com/stats/"
MONTHS = [f"{y}-{m:02d}" for y in range(2022, 2027) for m in range(1, 13)
          if "2022-11" <= f"{y}-{m:02d}" <= "2026-11"]
CUTS = {"gen9ou": (1500, 1695, 1825), "gen9anythinggoes": (1500, 1630, 1760)}

def get(path):
    for attempt in range(4):
        try:
            with urllib.request.urlopen(BASE + path, timeout=30) as r:
                return r.read().decode()
        except OSError:
            if attempt == 3:
                raise

def usage(text):
    """(Pokemon, usage %) in the order of the table."""
    return [(n.strip(), float(u)) for n, u in
            re.findall(r"^ ?\| \d+ +\| (.+?) +\| +([\d.]+)% \|", text, re.M)]

def usage_row(job):
    month, tier, cut = job
    table = usage(get(f"{month}/{tier}-{cut}.txt"))
    total, run, half = sum(u for _, u in table), 0, 0
    while run < total / 2:                  # Pokemon needed to fill half of all team slots
        run += table[half][1]; half += 1
    return [month, tier, cut, f"{dict(table).get('Kingambit', 0):.1f}", half,
            table[0][0], f"{table[0][1]:.1f}"]

def style_row(job):
    month, cut = job
    text = get(f"{month}/metagame/gen9ou-{cut}.txt")
    share = {n: float(v) for n, v in re.findall(r"^ ?(\w+)\.+ *([\d.]+)%", text, re.M)}
    return [month, cut, f"{share['offense'] + share['hyperoffense']:.1f}"]

def write(name, header, rows):
    with open(os.path.join(HERE, name), "w", newline="") as f:
        csv.writer(f, lineterminator="\n").writerows([header, *rows])

if __name__ == "__main__":
    with ThreadPoolExecutor(6) as pool:
        write("usage.csv", ["month", "format", "rating_cutoff", "kingambit_usage_pct",
                            "pokemon_filling_half_of_slots", "most_used", "most_used_usage_pct"],
              pool.map(usage_row, [(m, t, c) for t in CUTS for c in CUTS[t] for m in MONTHS]))
        write("styles.csv", ["month", "rating_cutoff", "offense_or_hyper_offense_pct"],
              pool.map(style_row, [(m, c) for c in CUTS["gen9ou"] for m in MONTHS[1:10]]))
    write("champions-natdex.csv", ["rating_cutoff", "pokemon", "usage_pct"],
          [[c, n, f"{u:.1f}"] for c in (1500, 1630, 1760)
           for n, u in usage(get(f"2026-11/gen9championsnationaldex-{c}.txt"))[:6]])

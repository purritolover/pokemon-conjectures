"""Draws chart.png from the fitted numbers. Needs numpy, scipy and matplotlib only."""
import os,numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from bestof import ideal
near=lambda v:min(range(1,151,2),key=lambda q:abs(ideal(q)-v))
C25,C10=2.27/1.89,2.06/1.82   # over-estimate found on simulated ladders (hi3.py)
R=[("Players in the same event",None),("Rapid chess",1.39,1.22,1.60),("Blitz chess",2.01,1.65,2.44),
("Tournaments: everyone who entered",None),("Rapid chess",2.39,2.14,2.67),("Blitz chess",3.39,3.04,3.77),
("Strong players: top 25% by rating",None),("Rapid chess",3.32/C25,2.55/C25,4.41/C25),("Blitz chess",3.95/C25,3.08/C25,5.06/C25),
("Strong players: top 10% by rating",None),("Rapid chess",3.02/C10,1.88/C10,4.75/C10),("Blitz chess",3.63/C10,2.27/C10,5.37/C10)]
INK,SUB,GR,BL,SF='#191919','#666666','#e4e4e4','#257de0','#ffffff'
plt.rcParams['font.family']='DejaVu Sans'
f,a=plt.subplots(figsize=(10,7.4),dpi=200,facecolor=SF); a.set_facecolor(SF); y=0
for r in R:
    y-=1.15 if r[1] is None else 1
    if r[1] is None: a.text(-1.75,y,r[0],fontsize=10.5,fontweight='bold',color=INK,va='center',bbox=dict(fc=SF,ec='none',pad=1),zorder=5); continue
    n,m,l,h=r; main=(m==1.39); b,bl,bh=near(m),near(l),near(h); print(n,round(m,2),round(l,2),round(h,2),b,bl,bh)
    a.text(-.15,y,n,ha='right',va='center',fontsize=10.5,color=INK,fontweight='bold' if main else 'normal')
    a.plot([l,h],[y,y],color=BL,lw=2,solid_capstyle='round',zorder=3); a.plot(m,y,'o',ms=10,color=BL,mec=SF,mew=2,zorder=4)
    if main: a.axhspan(y-.42,y+.42,color='#cce3fd',alpha=.55,lw=0,zorder=0); a.text(2.0,y,'what the guess was about',va='center',fontsize=9.5,color=INK,zorder=5)
    a.text(5.05,y,f'{m:.1f}×',va='center',fontsize=10.5,color=INK)
    a.text(5.75,y,f'best of {b}',va='center',fontsize=10.5,fontweight='bold',color=INK); a.text(6.85,y,f'({bl} to {bh})',va='center',fontsize=9.5,color=SUB)
a.vlines(1.5,y-.6,-.35,color=INK,lw=1.5,ls=(0,(4,3)),zorder=2); a.text(1.5,-.2,'The guess: 1.5×\n(best of three)',ha='center',va='bottom',fontsize=9.5,color=INK)
a.text(5.05,-.2,'Ratio',va='bottom',fontsize=9.5,color=SUB); a.text(5.75,-.2,'One chess game is worth\na VGC set of about',va='bottom',fontsize=9.5,color=SUB)
a.vlines([0,1,2,3,4],y-.6,-.55,color=GR,lw=.8,zorder=1)
for t in range(5): a.text(t,y-.95,f'{t}×' if t else '0',ha='center',fontsize=9.5,color=SUB)
a.text(2.4,y-1.6,'How many times wider the skill gap is in one chess game than in one VGC game',ha='center',fontsize=9.5,color=SUB)
a.set_xlim(-1.8,7.9); a.set_ylim(y-1.8,.75); a.axis('off'); f.subplots_adjust(left=.03,right=.98,top=.87,bottom=.12)
f.text(.03,.955,'How many VGC games equal one game of chess?',fontsize=15,fontweight='bold',color=INK)
f.text(.03,.92,'It depends on the players: this compares two groups of people as well as two games',fontsize=10.5,color=SUB)
f.text(.03,.025,'Lines and brackets: 95% ranges from chance alone. Set lengths assume every game is independent; real sets with fixed teams would need more.\n'
 'Strong-player ratios are reduced by 12 to 17% to correct a bias found on simulated ladders.\n'
 'Data: Lichess (Nov 2026), Limitless VGC events (Jul–Dec 2026), Showdown replays (Nov 2025–Apr 2026).',fontsize=7.8,color=SUB)
f.savefig(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','chart.png'),facecolor=SF)

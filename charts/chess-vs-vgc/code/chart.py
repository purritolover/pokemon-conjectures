import os, numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
rng=np.random.default_rng(0); z=lambda m,l,h:m*np.exp(rng.normal(0,np.log(h/l)/3.92,200000))
R=[("Tournaments, rapid chess","players inside the same event",(.958,.846,1.097),(.687,.661,.715)),
("Tournaments, blitz chess","players inside the same event",(1.379,1.061,1.558),(.687,.661,.715)),
("Tournaments, rapid chess","everyone who entered any event",(1.369,1.22,1.5),(.573,.551,.597)),
("Tournaments, blitz chess","everyone who entered any event",(1.943,1.74,2.125),(.573,.551,.597))]
INK,SUB,GR,BL,SF='#0b0b0b','#52514e','#e1e0d9','#257de0','#fcfcfb'
plt.rcParams['font.family']='DejaVu Sans'
f,a=plt.subplots(figsize=(9.4,5.6),dpi=200,facecolor=SF); a.set_facecolor(SF)
for k,(n,s,c,v) in enumerate(R):
    y=5-k; r=z(*c)/z(*v); l,h=np.percentile(r,[2.5,97.5]); m=c[0]/v[0]; print(n,s,round(m,2),l.round(2),h.round(2))
    a.plot([l,h],[y,y],color=BL,lw=2,solid_capstyle='round',zorder=3); a.plot(m,y,'o',ms=10,color=BL,mec=SF,mew=2,zorder=4)
    a.text(m,y+.2,f'{m:.1f}×',ha='center',fontsize=11,color=INK,fontweight='bold',zorder=5,bbox=dict(fc=SF,ec='none',pad=1))
    a.text(-.12,y+.1,n,ha='right',va='center',fontsize=10.5,color=INK); a.text(-.12,y-.17,s,ha='right',va='center',fontsize=9,color=SUB)
a.plot([2.29,3.75],[1,1],color=BL,lw=8,alpha=.35,solid_capstyle='round',zorder=3); a.text(3.02,1.2,'2.3× to 3.7× (rough)',ha='center',fontsize=11,color=INK,fontweight='bold',zorder=5,bbox=dict(fc=SF,ec='none',pad=1))
a.text(-.12,1.1,'Online ladders',ha='right',va='center',fontsize=10.5,color=INK); a.text(-.12,.83,'Lichess against Showdown',ha='right',va='center',fontsize=9,color=SUB)
a.axvline(1.5,color=INK,lw=1.5,ls=(0,(4,3)),zorder=2); a.text(1.5,5.72,"The guess: 1.5×\n(chess game = best of three)",ha='center',va='bottom',fontsize=9.5,color=INK)
a.axvline(1,color=SUB,lw=1); a.text(.94,.3,'same skill gap',ha='right',fontsize=9,color=SUB)
a.set_xlim(0,4.2); a.set_ylim(.2,5.65); a.set_yticks([]); a.set_xticks([0,1,2,3,4],['0','1×','2×','3×','4×']); a.tick_params(colors=SUB,length=0); a.grid(axis='x',color=GR,lw=.8); a.set_axisbelow(True)
for s in a.spines.values(): s.set_visible(False)
a.set_xlabel('How many times wider the skill gap is in one chess game than in one VGC game',color=SUB,fontsize=10)
f.subplots_adjust(left=.33,right=.97,top=.76,bottom=.17)
f.text(.03,.945,'In most comparisons, one chess game separates players more than a VGC best of three',fontsize=12.5,fontweight='bold',color=INK)
f.text(.03,.903,'But this compares two groups of players as well as two games, so it does not settle the question',fontsize=11,color=SUB)
f.text(.03,.025,'Lines show 95% ranges from chance alone. The ladder bar spans different ways of estimating it.\nData: Lichess (Nov 2026), Limitless VGC events (Jul–Dec 2026), Showdown replays (Nov 2025–Apr 2026).',fontsize=8,color=SUB)
f.savefig(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','chart.png'),facecolor=SF)

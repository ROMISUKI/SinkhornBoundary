"""Deterministic PDF artwork from the CSV outputs of compute.py and ellipse.py."""
from pathlib import Path
import os
import csv
import tempfile
import numpy as np

base = Path(__file__).resolve().parent
out = base.parent / "figures"
out.mkdir(exist_ok=True)
cache = tempfile.TemporaryDirectory(dir=base)
os.environ["MPLCONFIGDIR"] = cache.name
os.environ["SOURCE_DATE_EPOCH"] = "1798329600"
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FormatStrFormatter

navy, teal, rust, purple = "#123951", "#00766c", "#ae4723", "#67489a"
plt.rcParams.update({"font.family":"DejaVu Sans","font.size":9.3,"axes.titlesize":10.2,
                     "axes.titleweight":"bold","text.color":navy,"axes.labelcolor":navy,
                     "xtick.color":navy,"ytick.color":navy,"axes.edgecolor":"#92a6af",
                     "axes.spines.right":False,"axes.spines.top":False,"axes.linewidth":.7,
                     "pdf.fonttype":42,"mathtext.fontset":"dejavusans","legend.frameon":False,
                     "lines.markersize":4,"lines.linewidth":1.65,"legend.fontsize":8})


def records(name):
    with (base / name).open(encoding="utf-8") as f:
        return list(csv.DictReader(f))


def panels(titles, size=(7.05, 2.63)):
    fig, axes = plt.subplots(1,2,figsize=size,layout="constrained")
    for ax,title in zip(axes,titles):
        ax.set_title(title,loc="left",color=navy,pad=8)
        ax.grid(axis="y",linewidth=.55,color="#dae4e6")
        ax.set_axisbelow(True)
        ax.tick_params(length=3)
    return fig,axes


def save(fig, name):
    fig.savefig(out / (name+".pdf"),metadata={"Creator":"Matplotlib / figures.py"})
    plt.close(fig)


def profile():
    z, y = np.loadtxt(base / "profile.csv", delimiter=",", skiprows=1).T
    fig, axes = panels(["A   Logarithmic profile","B   Near the far-field value"])
    for ax in axes:
        ax.axhline(0,color=navy,lw=.7)
        ax.fill_between(z, 0, y, where=(y>0),interpolate=True,color=teal,alpha=.15)
        ax.fill_between(z, 0, y, where=(y<0),interpolate=True,color=rust,alpha=.22)
        ax.plot(z,y,color=teal)
        ax.set_xlabel(r"distance / $h$")
    axes[0].set(xlim=(0,3.8),ylim=(-.028,.546),ylabel=r"$\log m$")
    axes[0].plot(0,.5,"o",color=navy,clip_on=False)
    axes[0].text(.16,.46,r"$\log m(0)=1/2$")
    axes[1].set(xlim=(1,3.9),ylim=(-.0105,.008),yticks=[-.01,-.005,0,.005])
    i=y.argmin()
    axes[1].scatter(z[i],y[i],s=16,color=rust,zorder=5)
    axes[1].text(1.85,-.0086,f"grid min ≈ {y[i]:.4f}",color=rust)
    save(fig,"profile")


def convergence():
    rows, grid = records("transport.csv"), records("mesh.csv")
    fig, (a,b) = panels(["A   Resolving the leading term", "B   After boundary subtraction"],
                         (7.05, 2.95))
    lev = np.array([.0125,.025,.05,.1])
    def select(data,name,order):
        return sorted([r for r in data if r['case']==name and int(r['order'])==order],
                      key=lambda r:float(r['h']))
    curve = select(rows,"curve",10)
    goal = float(curve[0]["leading"])
    a.axhline(goal,color=navy,ls="--",lw=.9,label=r"limit $C/4$")
    for n,color,marker in [(384,rust,"s"),(768,purple,"^")]:
        dat = sorted([r for r in grid if int(r["n"])==n],key=lambda r:float(r["h"]))
        a.plot(lev,[float(r["scaled"]) for r in dat],marker=marker,color=color,
               label=f"{n} nodes",mfc="white")
    a.plot(lev,[float(r["scaled"]) for r in curve],marker="o",color=teal,label="refined")
    a.set_ylabel(r"$(W_2^2-S_{h^2})/h^3$")
    a.yaxis.set_major_formatter(FormatStrFormatter("%.4f"))
    a.legend(loc="best",ncol=2,columnspacing=.9,handlelength=1.4)
    for name,color,marker,label in [("positive",teal,"o",r"$a=3/4$"),
                                     ("negative",rust,"s",r"$a=1/4$"),
                                     ("curve",purple,"^","quadratic")]:
        dat=select(rows,name,10)
        b.plot(lev,[float(r["second"]) for r in dat],color=color,marker=marker,label=label)
        b.axhline(float(dat[0]["B"]),color=color,ls="--",lw=.9)
    b.set_ylabel(r"$(S_{h^2}-W_2^2+CAh^3)/h^4$")
    b.legend(loc="center left",handlelength=1.4)
    for ax in (a,b):
        ax.set(xlabel=r"$h=\sqrt{\varepsilon}$",xscale="log",xlim=(.0108,.115))
        ax.set_xticks(lev,[".0125",".025",".05",".1"])
        ax.minorticks_off()
    save(fig,"convergence")


def disk():
    rows = [x for x in records("ellipse.csv")
            if int(x["order"]) == 10 and int(x["cutoff"]) == 6]
    h = np.array([float(x["h"]) for x in rows])
    scaled = [float(x["scaled"]) for x in rows]
    lead = float(rows[0]["leading"])
    fig, (a,b) = panels(["A   Three domains of area π", "B   Scaled bias on the fine grid"],
                         (7.05, 2.52))
    t = np.linspace(0, 2*np.pi, 401)
    for lam,color,ls,label in [(1,navy,"-",r"$D$"), (np.sqrt(2),purple,"--",r"$M^{1/2}D$"),
                               (2,teal,"-",r"$MD$")]:
        x,y = lam*np.cos(t),np.sin(t)/lam
        if lam != np.sqrt(2):
            a.fill(x,y,color=color,alpha=.07)
        a.plot(x,y,color=color,ls=ls,label=label,lw=1.45)
    a.set_aspect("equal")
    a.set(xlim=(-2.15,2.15),ylim=(-1.12,1.12),xticks=range(-2,3),yticks=[-1,0,1])
    a.legend(loc="upper center",bbox_to_anchor=(.5,-.15),ncol=3,handlelength=1.5,
             columnspacing=1.35)
    b.plot(h, scaled, "o-", color=teal, ms=4.5)
    b.axhline(lead,color=navy,lw=1.1,ls="--")
    b.text(.199,lead-.000022,r"$L_* \approx 0.06492594$",ha="right",va="top",fontsize=9)
    b.set(xlim=(.015,.21),ylim=(.06454,.06496),xlabel=r"$h=\sqrt{\varepsilon}$",
          ylabel=r"$(W_2^2-S_{h^2})/h^3$")
    b.set_xticks(h,[".2",".1",".05",".025"])
    b.tick_params(labelsize=8.5)
    b.yaxis.set_major_formatter(FormatStrFormatter("%.4f"))
    fig.align_titles()
    save(fig,"ellipse")


if __name__ == "__main__":
    profile()
    convergence()
    disk()

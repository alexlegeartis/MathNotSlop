#!/usr/bin/env python3
"""Draw the open inspection curve; this illustration is not the certificate."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

a,b,p=201/200,219/100,54313/50000
R=np.hypot(a,b)
m=np.sqrt(R**2-1)
em=np.array([a,0,-b]); ep=np.array([a,0,b])
u=em/R; e0=np.array([b,0,a])/R; e1=np.array([0,1,0])
psim=np.arccos(b/(a*m)); phim=psim/R; q=np.pi/R
alpha=phim-np.arctan(np.tan(psim)/R)
lam=lambda x:b*R**2/(b*m+a*np.cos(R*x))
T=(lam(p)/(2*b)-np.cos(p-alpha))/np.sin(p-alpha)
rho=lambda x:lam(p)/(np.cos(p-x)+T*np.sin(p-x))
arc=np.linspace(p,q,230); line=np.linspace(phim,p,210)
ds=lambda ph:(-m*u[:,None]+e0[:,None]*np.cos(R*ph)+e1[:,None]*np.sin(R*ph))/R
plane=np.linspace(ep,em+rho(phim)*ds(np.array([phim]))[:,0],20).T
cone=em[:,None]+ds(line)*rho(line)
eqarc=em[:,None]+ds(arc)*lam(arc)
fig=plt.figure(figsize=(7,2.85),layout="constrained")
ax=fig.add_subplot(1,2,1,projection="3d")
t,s=np.meshgrid(np.linspace(0,2*np.pi,75),np.linspace(0,np.pi,41))
ax.plot_surface(np.cos(t)*np.sin(s),np.sin(t)*np.sin(s),np.cos(s),color="#cbd6e5",alpha=.35,linewidth=0,shade=False)
for arr,col in [(plane,"#b45323"),(cone,"#b45323"),(eqarc,"#375fa2")]:
    ax.plot(*arr,lw=2.4,color=col)
    ax.plot(*(arr*np.array([[1],[-1],[-1]])),lw=2.4,color=col)
for E,L in [(ep,r"$E_+$"),(em,r"$E_-$")]:
    ax.scatter(*E,color="#161b21",s=10);ax.text(*(E+np.array([.1,0,.05])),L,fontsize=10)
ax.view_init(elev=20,azim=-59);ax.set(xlim=(-2.35,2.1),ylim=(-2.2,2.2),zlim=(-2.4,2.4));ax.set_box_aspect([4.45,4.4,4.8]);ax.set_axis_off();ax.set_title("Inspection curve",fontsize=10)
ax=fig.add_subplot(1,2,2)
ph=np.linspace(phim,q,280)
ax.plot(lam(ph)*np.cos(ph),lam(ph)*np.sin(ph),"--",lw=1.1,color="#8996a3",label="Equator in development")
ax.plot([2*b*np.cos(alpha),lam(p)*np.cos(p)],[2*b*np.sin(alpha),lam(p)*np.sin(p)],lw=2.3,color="#b45323")
ax.plot(lam(arc)*np.cos(arc),lam(arc)*np.sin(arc),lw=2.3,color="#375fa2")
j=np.array([rho(phim)*np.cos(phim),rho(phim)*np.sin(phim)])
for X,label,off in [(np.array([2*b*np.cos(alpha),2*b*np.sin(alpha)]),r"$E_+$",(3,-12)),(j,r"$J$",(-5,-14)),(np.array([lam(p)*np.cos(p),lam(p)*np.sin(p)]),"Switch",(4,4))]:
    ax.scatter(*X,color="#161b21",s=12,zorder=5);ax.annotate(label,X,xytext=off,textcoords="offset points",fontsize=8)
ax.set_aspect("equal");ax.margins(.15);ax.axis("off");ax.set_title("Tangent plane and developed cone",fontsize=10)
ax.legend(loc="lower left",frameon=False,fontsize=7)
fig.savefig("inspection.pdf",metadata={"CreationDate":None,"ModDate":None})
fig.savefig("inspection.svg",metadata={"Date":None})

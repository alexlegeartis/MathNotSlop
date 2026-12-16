import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
from verify_rectangle import net,tris,raw,B,P,faces
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9})
fig=plt.figure(figsize=(7.0,2.35))
ax=fig.add_subplot(121)
for i,j in raw:
    x,y=zip(net[i],net[j]); isborder=tuple(sorted((i,j))) in B
    ax.plot(list(map(float,x)),list(map(float,y)),color='#162233' if isborder else '#567b9e',lw=1.6 if isborder else 1.0)
labels=['A','X','a','B','d','C','Y','c','D','b']
for (x,y),lab in zip(net,labels):
    x,y=float(x),float(y)
    dx,dy=(0,-.032) if y==0 else (0,.035) if y>.4 else (-.035,0) if x==0 else (.035,0)
    ax.scatter([x],[y],c='#22354a',s=9,zorder=3);ax.text(x+dx,y+dy,lab,ha='center',va='center')
ax.axis('off');ax.set_aspect('equal');ax.set_xlim(-.08,1.08);ax.set_ylim(-.067,.48)
ax.set_title('Perimeter-halving net',fontsize=10)
ax3=fig.add_subplot(122,projection='3d')
V=[tuple(float((x.l+x.h)/2) for x in v) for v in P]
polys=Poly3DCollection([[V[j] for j in tri] for tri in faces],facecolors=['#86b9ca','#d4e8ee','#a5c6d6','#6998b8','#c3d7dd','#a7bdd1','#d4e8ee','#90aabd'],edgecolor='#274258',linewidth=.65)
ax3.add_collection3d(polys)
for (x,y,z),lab in zip(V,['A','C','B','D','X','Y']):
    ax3.text(x*1.10,y*1.10,z*1.12,lab,ha='center',va='center',fontsize=9)
ax3.set(xlim=(-.35,.35),ylim=(-.28,.28),zlim=(-.26,.26))
ax3.set_box_aspect([.7,.56,.52]);ax3.view_init(elev=21,azim=30);ax3.axis('off')
ax3.set_title('Certified convex realization',fontsize=10,pad=0)
fig.subplots_adjust(left=.02,right=.98,wspace=.05,bottom=.02,top=.9)
fig.savefig('rectangle-fold.pdf',bbox_inches='tight',pad_inches=.03)

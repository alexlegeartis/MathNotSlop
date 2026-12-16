import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt,json
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
d=json.load(open('hexagon-figure.json')); m=d['regions']; pts=[x['p'] for x in m]; faces=d['faces']
fig=plt.figure(figsize=(7,2.3))
ax=fig.add_subplot(121)
es={tuple(sorted((tri[j],tri[(j+1)%3]))) for tri in faces for j in range(3)}
for i,j in es:
 x,y=zip(pts[i],pts[j]); bd=j-i in (1,13)
 ax.plot(x,y,color='#25374a' if bd else '#7894ae',lw=1.5 if bd else .9)
for mark in m:
 (x,y),l=mark['p'],mark['label']
 polar=mark['mark'][0]=='p'
 ax.plot([x],[y],'o',markersize=4 if polar else 2.5,color='#9c4a36' if polar else '#25374a')
 dx,dy=((0,-.037) if y<.01 else (0,.037) if y>.345 else (-.04,0) if x<.25 else (.04,0))
 ax.text(x+dx,y+dy,str(l),ha='center',va='center',fontsize=8)
ax.set(xlim=(-.06,1.21),ylim=(-.07,.43),aspect='equal')
ax.set_axis_off();ax.set_title('Sheet and identified vertices',fontsize=10)
a=fig.add_subplot(122,projection='3d')
P=d['vert']
a.add_collection3d(Poly3DCollection([[P[i] for i in f] for f in d['foldedFaces']],facecolors=['#add0de','#7aa9be','#e0edf1','#c1dce5']*3,edgecolor='#284b60',linewidth=.65))
a.set(xlim=(-.24,.24),ylim=(-.25,.25),zlim=(-.14,.25))
a.view_init(20,35);a.set_box_aspect((.47,.53,.4));a.set_axis_off();a.set_title('Convex folded surface',fontsize=10)
fig.subplots_adjust(left=.03,right=.95,bottom=.02,top=.86,wspace=.05)
fig.savefig('hexagon-fold.pdf',bbox_inches='tight',pad_inches=.05)

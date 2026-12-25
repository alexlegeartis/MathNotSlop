def sign(x,y,m,c):
    u,v=101**x,100**x
    U,V=101**y,100**y
    a,b=u-v,U-V
    A=x*v*b+m*y*V*a
    Z=A*A-c*A*a*b-x*x*u*v*b*b-m*y*y*U*V*a*a
    return (Z>0)-(Z<0)
assert sign(1,1791,1500000,-507)==-1
assert sign(41,1831,1500000,-507)==1
print("exact integer signs -1, +1")

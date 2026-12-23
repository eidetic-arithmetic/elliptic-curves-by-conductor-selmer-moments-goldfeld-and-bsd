\\ PARI/GP 2.17.2. Floating diagnostics and exact finite reduction tests. No analytic Sha input.
default(realprecision,50);
denlog(P)=log(denominator(P[1]))/2;
lsig(E,x)=log(abs(ellsigma(E,x)));
border(E,V,m)={
  my(W=vector(2,i,ellmul(E,V[i],m)),w=E.omega[1],h=E.eta[1]);
  my(Z=vector(2,i,real(ellpointtoz(E,W[i]))),R=ellmul(E,W[1],3));
  my(t=real(ellpointtoz(E,R)),M=matrix(3,3));
  M[1,1]=w;
  for(i=1,2,
    my(x=Z[i],zx=ellzeta(E,x),A=ellsub(E,R,W[i]));
    M[1,i+1]=x; M[i+1,1]=w*zx-h*x;
    for(j=1,2,
      my(y=Z[j],B=elladd(E,R,W[j]),C=ellsub(E,B,W[i]));
      M[i+1,j+1]=lsig(E,t+y-x)-lsig(E,t+y)-lsig(E,t-x)+lsig(E,t)+zx*y \
                  -denlog(C)+denlog(B)+denlog(A)-denlog(R)
    )
  );
  return(if(E.disc>0,2,1)*matdet(M)/m^4)
}
mixed(E,d,e,X)={
  my(T=log(X),v=0);
  forprime(p=2,X,
    my(a=kronecker(d,p),b=kronecker(e,p));
    if(a==1 || b==1,next);
    my(c=ellap(E,p),u=2,w=c,j=1,q=p);
    while(q<=X,
      v+=(1-a^j)*(1-b^j)*w/(j*q)*(1-log(q)/T)^2;
      my(z=c*w-p*u);u=w;w=z;j++;q*=p
    )
  );v
}
test(label,a,V,d,e)={
  my(E=ellinit(a),G=ellglobalred(E),B=ellheightmatrix(E,V),L=lfun(E,1,2)/2);
  my(om=E.omega[1]*if(E.disc>0,2,1),t=elltors(E)[1],m=lcm(2,G[3]));
  my(H=border(E,V,m),N=G[1],D=ellminimalmodel(elltwist(E,d)));
  my(F=ellminimalmodel(elltwist(E,e)),J=ellminimalmodel(elltwist(E,d*e)));
  if(gcd(d,e)!=1 || !isfundamental(d) || !isfundamental(e),error("twists"));
  forprime(p=2,vecmax(factor(2*N)[,1]),if(2*N%p==0 && (kronecker(d,p)!=1 || kronecker(e,p)!=1),error("profile")));
  if(abs(H-om*matdet(B))>1e-32,error("border"));
  my(l1=lfun(D,1,1),l2=lfun(F,1,1),l0=lfun(J,1),target=log(L*l0/l1/l2));
  print(label,"   N, torsion, local (p,c): ",[N,t,vector(#G[5],i,[G[4][i,1],G[5][i][4]])]);
  print("B = ",B);print("Omega, Reg, bordered product, c2, Q = ",[om,matdet(B),H,L,L*t^2/(H*G[3])]);
  print("twists, c1, c1, c0, log ratio = ",[d,e,l1,l2,l0,target]);
  print("mixed sums at 10^3, 10^4, 10^5 = ",vector(3,i,mixed(E,d,e,10^(i+2))));
}
test("389a1",[0,1,1,-2,0],[[0,0],[1,0]],-7,-55)
test("916c1",[0,0,0,-4,1],[[0,1],[2,1]],-15,-71)
test("1088j1",[0,1,0,-25,39],[[1,4],[5,8]],-15,-47)
test("1088j2",[0,1,0,-65,-161],[[-5,8],[11,24]],-15,-47)
detect(a,V,p)={
  my(E=ellinit(a),W=V,used=List(),remaining);
  if(p==2 && #elltors(E)[3],W=concat(V,elltors(E)[3]));
  remaining=vector(p^#W-1,i,i);
  forprime(q=3,500,
    if(q==p || E.disc%q==0,next);
    my(F=ellinit(a,q),H=List([[0]]));
    if(ellcard(F)%p,next);
    for(x=0,q-1,for(y=0,q-1,if(ellisoncurve(F,[x,y]),listput(H,lift(ellmul(F,[x,y],p))))));
    my(keep=List(),S=Set(Vec(H)));
    for(j=1,#remaining,
      my(k=remaining[j],P=[0]);
      for(i=1,#W,P=elladd(F,P,ellmul(F,W[i],k%p));k=k\p);
      if(setsearch(S,lift(P)),listput(keep,remaining[j]))
    );
    if(#keep<#remaining,listput(used,[q,#keep]));remaining=Vec(keep);
    if(!#remaining,break)
  );
  if(#remaining,error("insufficient reductions"));print([a,p,Vec(used)])
}
forprime(p=2,5,detect([0,1,1,-2,0],[[0,0],[1,0]],p);detect([0,0,0,-4,1],[[0,1],[2,1]],p);detect([0,1,0,-25,39],[[1,4],[5,8]],p);detect([0,1,0,-65,-161],[[-5,8],[11,24]],p))

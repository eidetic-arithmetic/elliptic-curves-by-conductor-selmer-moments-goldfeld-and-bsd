\\ The inputs below use no rank, regulator, Sha or BSD quotient from a database.
E=ellinit([0,1,1,-2,0]);P=[0,0];Q=[1,0];V=[P,Q];
requiretest(t,name)={if(!t,error(name))}
requiretest(E.disc==389 && ellap(E,389)==1 && ellap(E,5)==-3 && ellap(E,3)==-2,"model");
{
for(i=1,2,
  my(q=[19,41][i],F=ellinit([0,1,1,-2,0],q),n=ellcard(F)/5,A=ellmul(F,P,n));
  requiretest(#A==2 && A==ellmul(F,Q,(-1)^(i-1)*n),"reductions");
  print([q,5*n,lift(A)])
);
}
requiretest(valuation(ellmul(E,P,9)[1],5)==-2,"formal parameter");
\\ Use exact rational intervals for the oriented value at 2/5.
calibrate()={
  my(u=31415926535/10^10,v=u+1/10^10,a=197230829/10^7,b=a+1/10^7);
  requiretest(a^2<389 && b^2>389,"sqrt N");
  my(t0=2*u/(5*b),t1=2*v/(5*a),lo=93827327/10^8,hi=93827330/10^8);
  requiretest(lo<sum(j=0,9,(-t1)^j/j!) && hi>sum(j=0,8,(-t0)^j/j!),"exp");
  my(w=22360679/10^7,z=w+1/10^7,co=[[1,1],[(-1-z)/4,(-1-w)/4],[(w-1)/4,(z-1)/4]]);
  requiretest(w^2<5 && z^2>5,"sqrt5");
  my(A=ellan(E,200),L=0,U=0);
  for(i=1,200,
    my(B=co[1+min(i%5,5-i%5)],W=vector(4,j,2*A[i]*[lo,hi][1+(j>2)]^i*B[1+(j%2)]/i));
    L+=vecmin(W);U+=vecmax(W)
  );
  my(bound=2*hi^201*(201-200*hi)/(1-hi)^2);
  requiretest(L-bound > -51/10 && U+bound < -48/10,"symbol enclosure");
  print("2/5 numerator enclosed in (-5.1,-4.8)")
}
calibrate()
M=msinit(389,2,0);
R=matconcat([mshecke(M,2)+2;mshecke(M,3)+2;msstar(M)-1]);
K=matker(R);requiretest(matsize(K)==[65,1],"eigenline");
x=-2*K[,1]/mseval(M,K[,1],[oo,2/5]);
requiretest(R*x==0 && denominator(x)==1 && mseval(M,x,[oo,0])==0,"symbol");
requiretest(msissymbol(M,vector(#mspathgens(M)[1],i,mseval(M,x,mspathgens(M)[1][i]))),"relations");
\\ The line and multiplicity functions below evaluate rational functions of
\\ divisors on the given elliptic curve. The lift at infinity is a sign.
print("T2,T3,plus kernel ",matsize(K),", value ",mseval(M,x,[oo,2/5]));
linevalue(F,A,B,D)={
  my(s=if(A[1]==B[1],(3*A[1]^2+2*A[1]-2)/(2*A[2]+1),(A[2]-B[2])/(A[1]-B[1])));
  (D[2]-A[2]-s*(D[1]-A[1]))/(D[1]-elladd(F,A,B)[1])
}
multipleval(F,A,n,D)=prod(i=1,n-1,linevalue(F,ellmul(F,A,i),A,D))
hentry(F,A,B,T,m)={
  my(W=elladd(F,T,ellmul(F,B,m)),U=elladd(F,T,B));
  multipleval(F,W,5,A)/multipleval(F,T,4,A)/linevalue(F,ellmul(F,T,4),U,A)
}
residuechar(v,l,g)={
  my(z=Mod(v,l)^((l-1)/5));for(i=0,4,if(g^i==z,return(i)));error("invalid")
}
test(l)={
  my(F=ellinit([0,1,1,-2,0],l),N=ellcard(F),m=lift(1/Mod(5,N)),g=znprimroot(l)^((l-1)/5),T=[[1,0],[0,-1],[4,8],[0,0]]);
  requiretest(isprime(l) && l%5==1 && N%5 && residuechar(5,l,g)==0 && residuechar(389,l,g)==0,"auxiliary");
  my(H=matrix(2,2,i,j,residuechar(hentry(F,V[i],V[j],T[2*i+j-2],m),l,g)));
  my(z=vector(5),b);
  for(a=1,l-1,b=residuechar(a,l,g);z[b+1]+=mseval(M,x,[oo,a/l]));
  my(L=vector(3,j,sum(i=0,4,binomial(i,j-1)*z[i+1])));
  requiretest(H==H~ && L[1]%5==0 && L[2]%5==0 && (L[3]-3*N*matdet(H))%5==0,"comparison");
  if(l==4271, requiretest(lift(g)==3463 && z==[-16,18,-10,-10,18] && L[3]%5==3,"nonzero"));
  print([l,N,H,matdet(H)%5,z,L%5,if(matdet(H)%5,lift(Mod(L[3],5)/(N*matdet(H))),"-")])
}
for(i=1,9,test([4271,4421,5711,6271,6421,7691,8731,8951,12911][i]))
higherentry(F,A,B,T,m,k)={my(W=elladd(F,T,ellmul(F,B,m)),U=elladd(F,T,B));multipleval(F,W,k,A)/multipleval(F,T,k-1,A)/linevalue(F,ellmul(F,T,k-1),U,A)}
liftcheck(l,k,p,base,npoints,expected,coef)={
  my(F=ellinit([0,1,1,-2,0],l),N=ellcard(F),m=lift(1/Mod(k,N)),g=znprimroot(l)^((l-1)/k),T=[[1,0],[0,-1],[4,8],[0,0]]);
  my(ordcharfun=v->znlog(Mod(v,l)^((l-1)/k),g,k));
  requiretest(isprime(l) && (l-1)%k==0 && N%p && ordcharfun(p)==0 && ordcharfun(389)==0 && lift(g)==base,"lift prime");
  my(H=matrix(2,2,i,j,ordcharfun(higherentry(F,V[i],V[j],T[2*i+j-2],m,k))));
  print([l,N,g,H,matdet(H)%k]);
  requiretest(N==npoints && H==expected && matdet(H)%p,"lift matrix");
  my(z=vector(k),b);
  for(a=1,l-1,b=ordcharfun(a);z[b+1]+=mseval(M,x,[oo,a/l]));
  my(L=vector(3,j,sum(i=0,k-1,binomial(i,j-1)*z[i+1])));
  requiretest(L%k==[0,0,coef] && (L[3]+2*N*matdet(H))%k==0,"second level");
  print([z,L%k,lift(Mod(-L[3],k)/(N*matdet(H)))])
}
liftcheck(226451,25,5,89415,227094,[12,18;18,14],3)
requiretest(ellmul(E,P,6)[1]==89566/62001 && ellap(E,2)==-2,"3-adic log")
liftcheck(61,3,3,47,70,[1,1;1,0],2)
liftcheck(6067,9,3,4403,6161,[8,7;7,3],7)

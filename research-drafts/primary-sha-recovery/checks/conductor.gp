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
higherentry(F,A,B,T,m,k)={my(W=elladd(F,T,ellmul(F,B,m)),U=elladd(F,T,B));multipleval(F,W,k,A)/multipleval(F,T,k-1,A)/linevalue(F,ellmul(F,T,k-1),U,A)}
{
my(l=2140279,p=389,F=ellinit([0,1,1,-2,0],l),N=ellcard(F),m=lift(1/Mod(p,N)),g=znprimroot(l)^((l-1)/p),T=[[1,0],[0,-1],[4,8],[0,0]]);
my(Look=Map());for(i=0,p-1,mapput(Look,lift(g^i),i));
my(chi=v->mapget(Look,lift(Mod(v,l)^((l-1)/p))));
requiretest(isprime(l) && (l-1)%p==0 && N%p && chi(p)==0 && chi(779)==22 && lift(g)==2065615,"bad prime test");
requiretest(valuation(ellmul(E,P,388)[1],p)==-2,"bad prime log");
my(H=matrix(2,2,i,j,chi(higherentry(F,V[i],V[j],T[2*i+j-2],m,p))));
print([l,N,g,H,matdet(H)%p]);
my(z=vector(p),b);
for(a=1,(l-1)/2,b=chi(a);z[b+1]+=2*mseval(M,x,[oo,a/l]));
my(L=vector(3,j,sum(i=0,p-1,binomial(i,j-1)*z[i+1])));
requiretest(N==2140657 && H==[36,28;28,331] && matdet(H)%p==240,"height");
requiretest(L==[0,15560,2581536] && L%p==[0,0,132] && (L[3]+2*N*matdet(H))%p==0,"coefficient");
print([L,L%p,lift(Mod(-L[3],p)/(N*matdet(H)))])
}

\\ Floating-point diagnostics. Run from this directory with PARI/GP.
read("conductor.gp");
default(realprecision,85);
beta=2*Pi/sqrt(389);
kernelcoef(n)={
  my(y=n*beta,t=1.0,S=0.0);
  for(j=0,380,S+=t/(j+1)^3;t*= -y/(j+1));
  2*y*(((log(y)+Euler)^2+Pi^2/6)/y-2*S)
}
Kreal=vector(100,i,kernelcoef(i));
print("Mellin target through n=100: ",precision(sum(n=1,100,Kreal[n]*ellan(E,100)[n]/(2*n*E.omega[1])),10));
probe(l,k)={
  my(g=znprimroot(l)^((l-1)/k),T=Map(),A=vector(k),B=vector(k),tot=0.,u=exp(2*Pi*I/l),v=1.);
  for(i=0,k-1,mapput(T,lift(g^i),1+i));
  for(a=1,(l-1)/2,
    my(h=mapget(T,lift(Mod(a,l)^((l-1)/k))),m=mseval(M,x,[oo,a/l]),t=0.);
    v*=u;forstep(n=100,1,-1,t=(t+Kreal[n])*v);
    A[h]+=2*m;B[h]+=2*real(t);tot+=2*m*real(t)
  );
  my(proj=k*(A*B~)/(l-1));
  printf("%d %d %.10f %.10f %.10f\n",l,k,tot/l,proj/l,(tot-proj)/l)
}
print("prime order full projected complementary");
probe(4271,5)
probe(6067,9)
probe(12911,5)
probe(226451,25)

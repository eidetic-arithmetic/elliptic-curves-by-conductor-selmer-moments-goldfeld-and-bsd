\\ Exact residual descents for 389a1. Reuse the calibrated modular symbol x.
read("tame.gp");
\\ The division polynomial evaluated modulo p^2 tests the denominator
\\ of x([m]P); the starting point has integral coordinates and good reduction.
localtest(p,m)={
  for(i=1,2,
    my(a=Mod(V[i][1],p^2),D=vector(m+1));
    D[1]=D[2]=Mod(1,p^2);
    D[3]=3*a^4+4*a^3-12*a^2+3*a-3;
    D[4]=2*a^6+4*a^5-20*a^4+10*a^3-30*a^2-8*a+11;
    for(j=5,m+1,
      my(h=floor(j/2));
      D[j]=if(j%2,D[h+2]*D[h]^3-D[h-1]*D[h+1]^3,
        D[h]*(D[h+2]*D[h-1]^2-D[h-2]*D[h+1]^2))
    );
    if(valuation(lift(D[m]),p)==1,requiretest(lift(D[m-1]*D[m+1])%p,"division neighbors");return(i))
  );error("local test at ",p)
}
probe(p)={
  my(m=p+1-ellap(E,p),u=localtest(p,m),l,N,g,Z,L,j,t);
  for(k=2,100000,
    l=p*k+1;if(!isprime(l) || l==389,next);
    if(p==97 && Mod(389,l)^k==1,next);
    if(m%p==0 && Mod(p,l)^k==1,next);
    N=l+1-ellap(E,l);if(N%p==0,next);
    g=znprimroot(l);Z=vector(p);t=Mod(1,l);
    for(i=0,(l-3)/2,
      j=lift(t);Z[1+i%p]+=2*mseval(M,x,[oo,min(j,l-j)/l]);t*=g
    );
    L=vector(3,i,sum(v=0,p-1,binomial(v,i-1)*Z[v+1]))%p;
    requiretest(L[1]==0 && L[2]==0,"low coefficients");
    if(L[3],return([p,m,u,l,N,lift(g),L[3]]))
  );error("no witness for ",p)
}
print("p, #E(Fp), point index, auxiliary prime, auxiliary count, generator, degree-two coefficient mod p");
forprime(p=7,5000,if(p!=389,print(probe(p))))

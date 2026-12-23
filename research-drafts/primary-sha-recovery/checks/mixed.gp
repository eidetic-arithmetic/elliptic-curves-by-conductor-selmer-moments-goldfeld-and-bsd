\\ Run from this directory. Use the calibrated symbol and divisor functions.
read("tame.gp");
direction(l)={
  my(F=ellinit([0,1,1,-2,0],l), N=ellcard(F), m=lift(1/Mod(3,N)));
  my(g=znprimroot(l)^((l-1)/3), T=[[1,0],[0,-1],[4,8],[0,0]]);
  my(chi=v->znlog(Mod(v,l)^((l-1)/3),g,3));
  requiretest(isprime(l) && l%3==1 && N%3 && chi(3)==0 && chi(389)==0,"split");
  my(H=matrix(2,2,i,j,chi(higherentry(F,V[i],V[j],T[2*i+j-2],m,3))));
  requiretest(H==H~,"symmetry");
  [H,N,vector(l-1,j,chi(j))]
}
mixedtest(l,q)={
  my(A=direction(l),B=direction(q),N=l*q,L=vector(4),i,j,v);
  for(a=1,(N-1)/2,
    if(gcd(a,N)>1,next);
    i=A[3][a%l]; j=B[3][a%q];
    v=2*mseval(M,x,[oo,a/N]);
    L+=v*[1,i,j,i*j]
  );
  my(d=matdet(A[1]+B[1])-matdet(A[1])-matdet(B[1]));
  my(pred=(2*A[2]*B[2]*d)%3);
  print([l,q,A[1],B[1],d%3,L,L%3,pred]);
  requiretest(L%3==[0,0,0,pred],"mixed coefficient")
}
mixedtest(61,103)
mixedtest(61,193)
mixedtest(61,613)
mixedtest(193,613)

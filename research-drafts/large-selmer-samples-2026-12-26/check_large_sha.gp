\\ Run with gp -s 512M -fq check_large_sha.gp (tested with PARI 2.17.2).
\\ ellrank returns [lower rank, upper rank, dim Sha[2]/2 Sha[4], points].
\\ Here there is no rational 2-torsion, so upper + third = dim Sel_2.

require(cond, msg) = if(!cond, error(msg));

descent(E, R, d) = {
  my(z = ellrank([R, elltwist(E, d)]));
  [z[2]+z[3], z[3], z[1], z[2]];
};

check_line(E, R, cubic) = {
  my(f = x^4+8*x+16, r, chi, z, n = 0, neg = 0);
  require(polisirreducible(f) && poldisc(f) == 2^8*E.disc, "quartic");
  require(ellisoncurve(E, [[0,1], [2,-1]]) == [1,1], "two points");
  for(i = 1, 2,
    my(p = [7,23][i], roots = polrootsmod(cubic,p));
    require(#roots == 1, "reduction type");
    r = lift(roots[1]);
    require([kronecker(-r,p),kronecker(2-r,p)] == [[-1,-1],[1,-1]][i],
            "two point classes");
  );
  require(ellrank(E)[1..3] == [2,2,0], "base rank");
  forprime(p = 5, 800,
    if(p%24 != 1 || p == 229 || #polrootsmod(cubic,p), next);
    r = polrootsmod(f,p);
    require(#r == 1, "unique eigenline");
    chi = kronecker(lift(r[1]),p);
    z = descent(E,R,p);
    require(z[1] == 2 && z[2] == 1-chi, Str("Cassels pairing at ",p));
    n++;
    if(chi < 0, neg++);
    print("p=",p,"  root=",lift(r[1]),"  sign=",chi,"  descent=",z);
  );
  require([n,neg] == [7,5], "sign sample");
};

check_rises(E, R, cubic) = {
  my(primes = [1153,2521,4441,9817], d = 1, p, z);
  for(j = 1, #primes,
    p = primes[j];
    require(isprime(p) && p%24 == 1 && #polrootsmod(cubic,p) == 1,
            Str("transposition at ",p));
    d *= p;
    z = descent(E,R,d);
    require(z[1] == 2+j, Str("rise at ",p));
    print("d=",d,"  descent=",z);
  );
  require(z[2] == 4, "expected a two-dimensional radical");
  p = 6361;
  require(isprime(p) && p%24 == 1 && #polrootsmod(cubic,p) == 0, "final type");
  for(i = 1, #primes, require(kronecker(p,primes[i]) == 1, "final unit"));
  z = descent(E,R,p*d);
  require(z == [6,6,0,0], "final radical");
  require(ellglobalred(elltwist(E,p*d))[1] == 916*(p*d)^2, "final conductor");
  print("d=",p*d,"  descent=",z,"  rank 0, elementary two-primary group of order 64");
};

main() = {
  my(E = ellinit([-4,1]), R = ellrankinit(E), cubic = x^3-4*x+1);
  require(polisirreducible(cubic) && poldisc(cubic) == 229, "S3 cubic");
  check_line(E,R,cubic);
  check_rises(E,R,cubic);
};

iferr(main(), err, print(err); quit(1));
quit(0);

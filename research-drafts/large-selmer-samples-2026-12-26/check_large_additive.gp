\\ Run with gp -fq check_large_additive.gp.
\\ All local checks use independent minimal reduction in PARI/GP.

require(test, msg) = if(!test, error(msg));

curve(a, b) = ellinit([0, a, 0, b, 0]);

check_places() = {
  my(n = 0, nold = 0, b1, u, v, d, k, s, t, forunit);
  forprime(p = 5, 19,
    for(a = 0, p-1, for(b = 1, p-1,
      d = a^2-4*b;
      if(d%p == 0, next);
      for(j = 1, 2,
        k = if(j == 1, p, -p);
        u = elllocalred(curve(a*k, b*k^2), p);
        v = elllocalred(curve(-2*a*k, d*k^2), p);
        require(u[1] == 2 && v[1] == 2 && u[2] == -1 && v[2] == -1,
                Str("Kodaira type at ", [p,a,b,k]));
        s = kronecker(b, p); t = kronecker(d, p);
        require(u[4] == 3+t && v[4] == 3+s && v[4]/u[4] == 2^((s-t)/2),
                Str("Tamagawa ratio at ", [p,a,b,k]));
        n++;
      );
    ));
    for(a = 1, p-1, for(j = 1, 4, for(i = 1, 2,
      b1 = if(i == 1, p^j, (a^2 - p^j)/4);
      d = a^2-4*b1;
      forunit = 1;
      while(kronecker(forunit,p) != -1, forunit++);
      for(l = 1, 2,
        k = if(l == 1, 1, forunit);
        u = elllocalred(curve(a*k, b1*k^2), p);
        v = elllocalred(curve(-2*a*k, d*k^2), p);
        require(u[1] == 1 && v[1] == 1, "multiplicative reduction");
        if(j == 1, require(v[4]/u[4] == if(i == 1, 1/2, 2), "simple sign"));
        if(i == 2, require(v[4] >= u[4], "negative bias at D0"));
        nold++;
      );
    )));
  );
  print(n, " marked Tamagawa ratios and ", nold, " old-prime cases passed.");
};

check_signed_scaling() = {
  my(e, f, qstar, n = 0);
  for(a = -6, 6, for(b = -3, 4,
    if(!b || a^2 == 4*b, next);
    e = curve(a,b);
    forprime(q = 5, 29,
      if(e.disc % q == 0, next);
      qstar = q*kronecker(-1,q);
      f = curve(qstar*a,q^2*b);
      require(ellglobalred(f)[1] == q^2*ellglobalred(e)[1], "conductor scaling");
      require(ellminimalmodel(f).disc == q^6*ellminimalmodel(e).disc,
              Str("minimal scaling at ", [a,b,qstar]));
      n++;
    );
  ));
  print(n, " signed twists passed conductor and discriminant scaling.");
};

check_symmetric(n) = {
  my(bits = n*(n-1)/2, u, cnt = matrix(2^n,2^n), x, y, b, j0);
  for(i = 0, 2^bits-1,
    u = matrix(n,n); b = 0;
    for(j = 1, n, for(k = 1, j-1,
      u[j,k] = u[k,j] = bittest(i,b); b++;
    ));
    for(j = 1, n, u[j,j] = vecsum(u[j,]) % 2);
    require((u*vector(n,h,1)~) % 2 == vector(n)~, "nonzero row sum");
    for(j = 1, 2^n-2,
      x = vector(n,h,bittest(j,h-1))~;
      y = (u*x)%2; j0 = sum(h=1,n,2^(h-1)*y[h]);
      cnt[j+1,j0+1]++;
    );
  );
  for(j = 1, 2^n-2, for(k = 0, 2^n-1,
    require(cnt[j+1,k+1] == if(hammingweight(k)%2, 0, 2^(bits-n+1)),
            "wrong distribution on the even subspace");
  ));
  print("Every nonconstant vector maps uniformly to the even subspace, n=",n);
};

check_moments() = {
  my(c = vector(13, i, prod(j=1,i-1,1+2^j)), x, y, t);
  for(j = 1, 12,
    require(c[j+1] == 2^(-j)*c[j+1]+(2^j-2^(-j))*c[j], "fixed point");
    t = 2^j; x = (t+1)^2/(4*t); y = (t+1)/2;
    require(((4*x/3)^2 > 2*y) == (j>=3), "conductor branch");
    require(((2*x)^3 > (4*y)^2) == (j>=5), "height interior branch");
    require(y > x, "discriminant branch");
  );
  require(c[4] == 135 && c[4]-7*c[3]+14*c[2]-8 == 64, "triples");
  print("Fixed points and transitions through order twelve passed.");
};

check_places();
check_signed_scaling();
for(n=2,5,check_symmetric(n));
check_moments();
quit

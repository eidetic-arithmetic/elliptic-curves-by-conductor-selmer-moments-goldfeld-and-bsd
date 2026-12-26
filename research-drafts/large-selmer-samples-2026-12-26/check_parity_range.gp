\\ Run with gp -fq check_parity_range.gp.

require(condition, message) = if(!condition, error(message));

unit_square(d, p) = if(p == 2, d % 8 == 1, kronecker(d, p) == 1);

check_twists(label, curve, conductor, bound) = {
  my(sign = ellrootno(curve), count = 0, discriminant);
  for(d = -bound, bound,
    if(!d || !issquarefree(abs(d)), next);
    discriminant = quaddisc(d);
    require(gcd(discriminant, conductor) == 1, Str(label, " ramification at d=", d));
    require(ellrootno(elltwist(curve, discriminant)) == sign,
            Str(label, " root number changed at d=", d));
    count++;
  );
  print(label, " N=", conductor, " sign=", sign, " on ", count, " twists through ", bound);
};

check_root_numbers() = {
  my(bound = 31, t = 412395958703, n = t * (1 + 432*t), curve, r, modulus = 8);

  curve = ellinit([1, 0, 0, 0, t]);
  require(t > 0 && issquarefree(n) && curve.disc == -n && ellglobalred(curve)[1] == n,
          "semistable witness failed");
  forprime(p = 2, bound, require(unit_square(-n, p), Str("-N fails at p=", p)));
  check_twists("Semistable family", curve, n, bound);

  t = 7280736694871;
  r = 1 + 1728*t;
  forprime(p = 3, bound, modulus *= p);
  require(t > bound && isprime(t) && gcd(r, modulus) == 1 && issquarefree(r),
          "prime-parameter witness failed");
  forprime(p = 2, bound, require(unit_square(-t, p), Str("-t fails at p=", p)));
  curve = ellinit([1, 0, 0, -36*t, -t]);
  n = ellglobalred(curve)[1];
  require(curve.disc == t*r^2 && n == t*r^2, "prime-parameter conductor failed");
  check_twists("Prime-parameter family", curve, n, bound);
};

check_profile(label, curve, selectors, bound) = {
  my(reduction = ellglobalred(curve), bad = Vec(reduction[4][, 1]), profile = List());
  for(i = 1, #selectors,
    require(setsearch(bad, selectors[i]), Str(label, " missing bad prime ", selectors[i]));
  );
  for(d = 1, bound,
    if(!issquarefree(d), next);
    if(d > 1,
      require(sum(i = 1, #selectors, !unit_square(d, selectors[i])) > 0,
              Str(label, " selectors left d=", d))
    );
    if(sum(i = 1, #bad, !unit_square(d, bad[i])) == 0,
      listput(profile, d)
    );
  );
  require(Vec(profile) == [1], Str(label, " profile=", Vec(profile)));
  print(label, " N=", reduction[1], " profile=", Vec(profile), " through ", bound);
};

check_profiles() = {
  my(bound = 1000, selectors = [13, 19, 29, 37, 47, 53, 83],
     m1 = 758537, m2 = 72239, a, t, curve, points, roots = [1, 8, 9], signs,
     squareclasses, torsion);

  require(m1*m2 == vecprod(selectors), "wrong partition");
  a = 25*m1/m2;
  require(a % 7 == 2 && a % 11 == 4, "wrong residues");
  curve = ellinit([0, a, 0, -(12 + 5*a), 16]);
  points = [[0, 4], [5, 9]];
  require(ellisoncurve(curve, points) == [1, 1] && elltors(curve)[1] == 1,
          "first pair or torsion check failed");
  require(ellcard(ellinit(curve, 7))%2, "rational two-torsion not excluded");
  for(j = 1, 3,
    require(ellisoncurve(ellinit(curve, 11), [roots[j], 0]), "wrong roots at 11");
  );
  signs = matrix(2, 3, i, j, kronecker(points[i][1] - roots[j], 11));
  require(signs == [-1, 1, -1; 1, -1, -1], "first pair failed the descent check");
  check_profile(Str("Family without rational two-torsion a=", a), curve, selectors, bound);

  t = 2*m1/m2;
  require(t % 5 == 1, "wrong residue at 5");
  curve = ellinit([0, t^2 + 6*t - 2, 0, -12*t, 0]);
  points = [[2, 2*t], [3, 3*(t+1)]];
  torsion = elltors(curve);
  require(ellisoncurve(curve, points) == [1, 1] && torsion == [2, [2], [[0, 0]]],
          "second pair or torsion check failed");
  \\ The x-coordinate descent sends (0,0) to the x coefficient -12*t.
  squareclasses = [2, 3, 6];
  for(i = 1, #squareclasses,
    require(!issquare(squareclasses[i]) && !issquare(squareclasses[i]*curve.a4),
            "second pair failed the descent check");
  );
  check_profile(Str("Family with rational two-torsion t=", t), curve, selectors, bound);
};

iferr(check_root_numbers(); check_profiles(), err, print(err); quit(1));
quit(0);

# A strict test from two successive limits

Write \(K\) for the full union and \(E\) for a nonempty proper subfamily. Let \(\mu,\nu\) be the corresponding equilibrium probabilities. Put
\[
   k(z,w)=\frac{(\Im z-\Im w)^2}{|z-w|^2},\qquad
   (T\lambda)(z)=\int k(z,w)\,d\lambda(w),\qquad
   f=T\mu,\qquad J=\int T\nu\,d\nu .
\]
The kernel is set to zero on the diagonal. For a continuous function \(p\), the potential \(T(p\mu)\) is continuous by dominated convergence. The only possible point of discontinuity of the integrand has measure zero. The same argument applies to \(\nu\). In Lean these results are cont_avgY and cont_mixY.

The theorem strictY shows that \(f>0\) everywhere and
\[
    G=\int T(\mu|_{K\setminus E})\,d\nu>0.
\]
Indeed the omitted components carry positive mass. If the last integral vanished, both \(\nu\) and the omitted mass would lie on one horizontal line. All minimum points for the potential of a law on that line also lie on the line, by orthogonal projection. Hence so would \(E\), and then all of \(K\), contrary to the off-axis hypothesis and the presence of the origin.

## Recovering the integrals of the block law

For a continuous real function \(q\) write
\[
  Q(q)=\int q^2f\,d\mu,\qquad F(q)=\int qf\,d\nu,\qquad A(q)=2F(q)-Q(q).
\]
We need \(A(q)>J\). Suppose \(D=\sup A\le J\). Take a sequence with \(A(q_n)\to D\). We may require \(Q(q_n)\le J\) for every \(n\). Whenever \(Q(q)>J\), replace \(q\) by \(F(q)q/Q(q)\). This maximizes \(A\) on its line and both \(Q\) and \(A\) of the replacement equal \(F(q)^2/Q(q)\le J\).

For every fixed continuous \(h\) and every real \(t\),
\[
 A(q_n)+2t\left(F(h)-\int q_n h f\,d\mu\right)-t^2Q(h)
     = A(q_n+th) \le D .
\]
Use \(t\) and \(-t\), first letting \(n\) tend to infinity and then letting \(t\) decrease to zero. This gives \(\int q_n h f\,d\mu\to F(h)\). Taking \(h=g/f\) yields
\[
                         \int q_n g\,d\mu\longrightarrow\int g\,d\nu
\]
for every continuous \(g\). Compact support makes all the integrals finite. The sequence \(q_n\) can change sign. This is the content of weak_tests.

## Accounting for the omitted components

For continuous real \(p\), integrate \(2p(z)q_n(w)\le p(z)^2+q_n(w)^2\) against \(k(z,w)\,d\mu(z)\,d\mu(w)\). By symmetry and Fubini,
\[
   2\int q_n T(p\mu)\,d\mu\le Q(p)+Q(q_n)\le Q(p)+J.
\]
Let \(n\) tend to infinity and interchange the two measures. For every fixed \(p\),
\[
   2\int p\,T\nu\,d\mu\le Q(p)+J.
\]
Choose continuous \(b\) between zero and one, zero on \(E\) and one on \(K\setminus E\), possible because the two sets are disjoint compact sets. Then \(\int b\, T\nu\,d\mu=G\). Apply the last inequality with \(p=q_m+cb\) for any \(c>0\). The left side tends to \(2J+2cG\) as \(m\to\infty\), while
\[
   Q(q_m+cb)\le J+2c\int q_m b f\,d\mu+c^2 Q(b)
\]
and the middle term tends to \(2c\int bf\,d\nu=0\). Thus \(2G\le cQ(b)\) for every positive \(c\), which contradicts \(G>0\). This proves strict_obj.

The resulting strict test can be uniformly approximated on \(K\) by globally Lipschitz functions. In lip_obj the approximants are lower envelopes of cones over a fixed compact ball containing both supports. The inequality remains strict for a sufficiently close approximation. This completes block_trial.

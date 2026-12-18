# Reading the disk proof in Lean

The declarations in `ECover` construct a finite cover of the closed unit sublevel of a nonconstant monic complex polynomial. They supply the finite index type and the proof of summability to the general indexed-cover statement.

## Potentials and their equilibrium certificates

The unbounded logarithmic kernel is replaced for the construction by
\[
   L_h(z)=\log\max(h,|z|),\qquad U_\mu^h(x)=\int L_h(x-w)\,d\mu(w)
   \quad(h>0).
\]
Read `Regular` and `Cert` first. The former records a bounded-support nonatomic probability with uniform convergence of these continuous potentials. The latter adds a compact-set equilibrium condition, a constant on the set and a global lower bound by the same constant. This convention uses the logarithm, with increasing energy corresponding to increasing capacity.

The proof of existence is elementary in this language. `max_energy` maximizes the fixed-cutoff energy on a compact family of probability measures. `exists_cutEq` tests its first variation toward a point mass. `arcPot_ge` uses a projected uniform circle to control logarithmic losses near a continuum. `pot_near_min` finds a global minimum within twice the cutoff of the support using a circle mean identity. Together the comparisons give scale bounds stable under weak limits. `Approx.limit` and `Approx.exact_cert` pass to a uniform limit and construct the certificate. `existence_proof` and `stable` package existence and continuity for the compactness argument.

For two regular laws, `Regular.mutual` expresses symmetry of their mutual energy. `Regular.circle` says that averaging the potential on a circle of radius h gives precisely the cutoff potential there, by the logarithmic Jensen formula. The identity implies the support assertion `Cert.frontier`. The equality theorem `Regular.eq_exterior` compares two potentials carried on the same compact set that agree on its frontier. Their difference tends to zero at infinity. The circle mean principle excludes a positive exterior maximum or negative exterior minimum. `moment` reads off equality of their first moments from the potentials at infinity.

## Why a cheaper family would suffice

The predicate **Split** allows a finite cover of the labels by proper subfamilies. This suffices for induction in **family_pack**. If no one disk at the centroid covers the union within the budget, **directional** picks a point outside that disk, translates it to the origin and rotates the centroid onto the positive real axis. The relevant lower bound is then on its real coordinate alone.

The reduction **real_alternative** uses induction on the number of continua. Among competing families preserving the centroid lower bound and all proper block capacity lower bounds, **attain** minimizes the capacity of the whole union. The estimates on the individual diameters and on distances between distinct labels keep these families in a common bounded region. Filling the minimum set of the potential and merging coincident labels give either a smaller family or a disjoint one in which the minimum set is exactly the union.

The horizontal case closes all gaps in the real projection. In the other case the proof needs a deformation which lowers the full capacity, preserves the centroid coordinate and never lowers the capacity of a proper block. The main lemma here is **improvement**.

## The deformation and the trial function

The map **press** contracts the imaginary coordinate by the factor \(1-t\). For a full equilibrium law \(\mu\), define
\[
 k(z,w)=\frac{(\Im z-\Im w)^2}{|z-w|^2},\qquad
 f(z)=\int k(z,w)\,d\mu(w)
\]
using zero at equal points. The code calls this function **avgY**. The kernel is between zero and one. Theorem **Regular.pressed** bounds the error in the potential change from \(-t f(z)\) by \(t^2\) uniformly. Choosing a level a further fixed small multiple of \(t\) below the old capacity logarithm leaves every contracted point strictly in the lower sublevel. **sublevel** takes the closure of the component containing each contracted continuum. **boundary_cert** then reads off the new level and centroid by reciprocity and exterior equality.

For a proper block with equilibrium law \(\nu\), the energy of the transported block law loses \(tJ+O(t^2)\) under the contraction alone, where \(J=\int k\,d\nu\,d\nu\). It is crucial to find a Lipschitz function \(p\) for which
\[
      2\int p f\,d\nu-\int p^2f\,d\mu>J.
\]
The theorem **strictY** first shows that \(f\) is positive everywhere and that the interaction across the block and omitted labels is positive. A vanishing interaction would force all ordinates to agree. In **weak_tests**, supposing the displayed expression never exceeds \(J\), nearly optimal continuous functions \(q_n\) with \(\int q_n^2 f\,d\mu\le J\) recover integration against \(\nu\) in the limit. Testing the quadratic inequality with continuous functions separating the two parts of the union then contradicts the positive interaction in **strict_obj**. A minimum of translated cones approximates a continuous function uniformly on a compact ball. This gives **lip_obj**, and thus **block_trial**.

## The energy estimate for each block

The estimate **local_gain** is called with \(\sigma,\tau\) the transported old full and block probabilities, and with \(\omega,\zeta\) the equilibria of the enlarged union and its enlarged block. Write \(u=U_\omega-U_\sigma\), \(g=U_\zeta-U_\tau\). Here \(u\) vanishes outside a fixed closed disk of radius \(R\), \(|u|\le 2t\), and it vanishes almost everywhere for both new equilibrium laws. For Lipschitz constant \(L\) the estimate gives
\[
 2\int pu\,d\tau-\int p^2u\,d\sigma
 \le \log c(\text{new block})-\int U_\tau\,d\tau+16R^2L^2t^2 .
\]
The finite-radius proof is in namespace ECover.Shift. With \(A_h\) the circle average, the real bilinear form is
\[
 B_h(v,w)=\int v(w-A_hw)\,dA.
\]
The map \((x,a)\mapsto(x+a,a)\) preserves area times the law of the displacement \(a\). Reversing the displacement gives **edge_id**, the symmetric formula for \(2B_h\) in terms of the differences of both factors. Monotone truncation in **form_nonneg** proves positivity for functions tending to zero with compactly supported average difference. Apply this to \(g-pu\). The product estimate **form_weight** adds a term bounded by a constant times \(h^2t^2\).

In **mass_limit** the disk integral of \(L_h-L_r\) has a common limit as \(r\downarrow0\), bounded below by \(\pi h^2/8\). After division by this limit, **charge_limit** recovers integration against the original law as \(h\downarrow0\). This avoids differentiating the potential. The estimate **press_trial** gives a lower bound for the weighted difference of the two perturbed integrals, for all sufficiently small positive parameters. The theorem **gain_step** shows that enlargement compensates for the contraction of a proper block. **block_gain** and **improvement** combine the finitely many block tests.

## Conclusion and scope

The theorem **covering** applies this deformation to the reduction. The formal target only asks for a sum of positive radii at most two. The stronger assertion that the sum can be made strictly less than two for each polynomial, and the equality classification for finite unions of nondegenerate continua, are separate paper claims. They are unnecessary for this Lean theorem.

**Verification.** The project checker accepted the exact target `type_of% @Erdos509.erdos_509` under the permitted axioms `propext`, `Classical.choice` and `Quot.sound`. The final checked source for this guide has SHA-256 `fc0668f5cb3a0878b2eb9551e7d82d254f3662d014ffb45f6692c676dfd668d4`. This identifies the local Lean check. Repository review and any subsequent revisions are tracked separately.

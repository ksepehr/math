import PlaneRows
import Truncation
import LowerEnergy

/-!
# Subquadratic growth on a valuation plane

This is the proposition in Section 5 of *Eventually constant representation
counts for positive linear forms*. The statement below writes out the
valuation vector, logarithmic series, disk bound and little-o conclusion.
No assumption about Gaussian limits, finite rows or approximation accuracy
is made in its statement.

Research directed by Sepehr Karimi (@ksepehr). Mathematical development,
Lean formalization and writing by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency
open Filter Topology Asymptotics Truncation
noncomputable section

/-- For a finite set of primes S, assume the nonzero coefficients are
supported on positive integers factored over S, in finitely many parallel
affine rational planes in the valuation lattice. A real-part logarithmic
growth bound in the disk forces subquadratic square mass. -/
theorem plane_growth {S : Finset ℕ} {W : Submodule ℚ (S → ℚ)}
    {d : ℕ} {t : Fin d → S → ℚ} {f : ℕ → ℝ} {A B : ℝ}
    (hP : ∀ p ∈ S, Nat.Prime p) (hW : Module.finrank ℚ W = 2)
    (hs : ∀ n, f n ≠ 0 → n ∈ Nat.factoredNumbers S)
    (ht : ∀ n, f n ≠ 0 → ∃ j,
      (fun p : S => (n.factorization p.val : ℚ)) - t j ∈ W)
    (hb : ∀ n, |f n| ≤ A)
    (hB : 0 ≤ B)
    (hlog : ∀ z : ℂ, ‖z‖ < 1 →
      |(∑' n : ℕ, (f (n+1) : ℂ) * Complex.log (1 - z^(n+1))).re| ≤
        B * Real.log (2 / (1 - ‖z‖))) :
    (fun T : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊Real.exp T⌋₊, f n ^ 2) =o[atTop]
      (fun T => T ^ 2) := by
  refine Lower.little_o_of_sequences hs hb ?_
  intro T hT
  have ht' : ∀ n, f n ≠ 0 → ∃ j, valVec S n - t j ∈ W := ht
  have hc := plane_window_card hP hW hs ht' hT
  have hr := plane_finite_rows hP hW hs ht' hb hT
  exact profile_energy_of_disk hs hb hT (by positivity) hc hr hB hlog

end
end PositiveForms.Frequency

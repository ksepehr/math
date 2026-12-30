import PlaneCount
import PlaneSteps
import PlaneLists

/-!
# The exact row representation of the truncated logarithms

For a fixed harmonic cutoff K, group each term by the valuation of its
full frequency m*n. The remaining labels are m, a translate containing
the valuation vector of n, the residue modulo the fixed q-step, and a sign.
Empty translates and empty rows require no special case.

Research directed by Sepehr Karimi. Mathematical development, formalization and
drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Truncation
open Module Filter AddCircle
noncomputable section

variable {S : Finset ℕ} {W : Submodule ℚ (S → ℚ)} {P : PlaneAxes W}
variable {d K : ℕ} {t : Fin d → S → ℚ} {f : ℕ → ℝ} {A : ℝ}

/-- For every square length exceeding the frequency and exponent bounds,
construct an exact finite row array with a uniform coefficient budget. -/
theorem PlaneRatio.rows (R : PlaneRatio P) (hP : ∀ p ∈ S, Nat.Prime p)
    (hs : ∀ a, f a ≠ 0 → a ∈ Nat.factoredNumbers S)
    (ht : ∀ a, f a ≠ 0 → ∃ j, valVec S a - t j ∈ W)
    (hb : ∀ a, |f a| ≤ A)
    {u C : ℝ} {r : ℕ} (hu : 0 < u) (hr : box u + K < r^2) (hC : A / u ≤ C) :
    ∃ (B : ℕ → Fin (Fintype.card ((Fin K × Fin d × Fin R.width) × Bool)) →
        Family P.p.val R.x R.y (r^2-1) C) (v : Torus → ℕ → ℝ),
      Represents B v ∧ arraySum v (r^2) = truncated f u K := by
  obtain ⟨tag, htag, hsame⟩ := tag_translates ht
  let D := window f u ×ˢ Finset.Ioc 0 K
  have h₁ (a : D) : a.val.1 ∈ window f u := (Finset.mem_product.mp a.property).1
  have h₂ (a : D) : 0 < a.val.2 ∧ a.val.2 ≤ K :=
    Finset.mem_Ioc.mp (Finset.mem_product.mp a.property).2
  have hf (a : D) : f a.val.1 ≠ 0 := (mem_window.mp (h₁ a)).2
  have hn (a : D) : a.val.1 ≠ 0 := (mem_window.mp (h₁ a)).1.1.ne'
  have hp := hP _ P.p.property
  let w := fun a : D => a.val.2 * a.val.1
  let j := fun a : D => R.power (r^2-1) a.val.1
  let key : D → Fin K × Fin d × Fin R.width := fun a =>
    (⟨a.val.2 - 1, by have := h₂ a; omega⟩, ⟨tag a.val.1, htag _ (hf a)⟩,
      ⟨a.val.1.factorization P.q.val % R.width, Nat.mod_lt _ R.width_pos⟩)
  let c := fun a : D => coef f u a.val.1 a.val.2
  have hw (a : D) : (w a).factorization P.p.val =
      a.val.2.factorization P.p.val + a.val.1.factorization P.p.val := by
    dsimp only [w]
    rw [Nat.factorization_mul (h₂ a).1.ne' (hn a), Finsupp.add_apply]
  have hrow (a : D) : (w a).factorization P.p.val < r^2 := by
    rw [hw]
    have h₃ := val_le_box hp (h₁ a)
    have h₄ := Nat.factorization_lt P.p.val (h₂ a).1.ne'
    have h₅ := (h₂ a).2
    omega
  have hq (a : D) : a.val.1.factorization P.q.val ≤ r^2-1 := by
    have := val_le_box (hP _ P.q.property) (h₁ a)
    omega
  have hpair (a b : D) (hk : (w a).factorization P.p.val = (w b).factorization P.p.val)
      (he : key a = key b) :
      (j a = j b → a = b) ∧
        w a * R.x^(j b) * R.y^(j a) = w b * R.x^(j a) * R.y^(j b) := by
    have hm : a.val.2 = b.val.2 := by
      have hme : a.val.2 - 1 = b.val.2 - 1 := congrArg (fun z => z.1.val) he
      have hma := h₂ a
      have hmb := h₂ b
      omega
    have hg : tag a.val.1 = tag b.val.1 := congrArg (fun z => z.2.1.val) he
    rw [hw, hw, hm, Nat.add_left_cancel_iff] at hk
    have hstep : a.val.1 * R.x^(j b) * R.y^(j a) = b.val.1 * R.x^(j a) * R.y^(j b) :=
      R.scale hp (hs _ (hf a)) (hs _ (hf b)) (hsame _ _ (hf a) (hf b) hg) hk
        (hq a) (hq b) (congrArg (fun z => z.2.2.val) he)
    constructor
    · intro heq
      rw [heq] at hstep
      exact Subtype.ext (Prod.ext (mul_right_cancel₀ (pow_ne_zero _ R.smoothX.1)
        (mul_right_cancel₀ (pow_ne_zero _ R.smoothY.1) hstep)) hm)
    · dsimp only [w]
      rw [hm]
      simpa only [mul_assoc] using congrArg (b.val.2 * ·) hstep
  obtain ⟨B, v, hB, hv⟩ := assemble_lists hp D.attach w j key c
    (fun a _ => mul_ne_zero (h₂ a).1.ne' (hn a)) (fun a _ => hrow a)
    (fun a _ => (coef_le hb hu (h₂ a).1).trans hC) (fun a _ => R.power_le (hq a))
    (fun a _ b _ => hpair a b)
  refine ⟨B, v, hB, hv.trans ?_⟩
  funext z
  let g := fun a : ℕ × ℕ => coef f u a.1 a.2 * (fourier (↑(a.2 * a.1 : ℕ)) z).re
  exact (Finset.sum_attach D g).trans (Finset.sum_product _ _ g)

/-- Padding both dimensions to the same square costs only a constant
factor. For each fixed M the required lower bounds on u hold eventually. -/
theorem square_padding {M : ℕ} {u : ℝ} (hA : 0 ≤ A)
    (hu : 1 ≤ u) (hk : K ≤ u) (hm : (M : ℝ)^2 ≤ u) :
    ∃ r : ℕ, M ≤ r ∧ box u + K < r^2 ∧
      A / u ≤ A * (2 * (2 / Real.log 2) + 6) / (r : ℝ)^2 := by
  let b := box u + K + M^2
  let r := b.sqrt.succ
  have hl : M^2 ≤ b := Nat.le_add_left _ _
  have hp : 0 < (r : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hbound : r^2 ≤ 2*b + 2 := by
    change (b.sqrt + 1)^2 ≤ _
    nlinarith [Nat.sqrt_le' b, sq_nonneg ((b.sqrt : ℤ) - 1)]
  refine ⟨r, (Nat.le_sqrt'.mpr hl).trans (Nat.le_succ _),
    lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_succ_sqrt' b), ?_⟩
  have hu' : 0 < u := by linarith
  have he : (r : ℝ)^2 ≤ (2 * (2 / Real.log 2) + 6) * u := by
    have he' : (r : ℝ)^2 ≤ 2 * ((box u : ℝ) + K + (M:ℝ)^2) + 2 := by
      exact_mod_cast hbound
    linarith [box_le hu'.le]
  rw [div_le_div_iff₀ hu' (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left he hA

/-- The finite rows required by the mean-square approximation argument. -/
theorem plane_finite_rows (hP : ∀ p ∈ S, Nat.Prime p) (hW : finrank ℚ W = 2)
    (hs : ∀ a, f a ≠ 0 → a ∈ Nat.factoredNumbers S)
    (ht : ∀ a, f a ≠ 0 → ∃ j, valVec S a - t j ∈ W)
    (hb : ∀ a, |f a| ≤ A) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    FiniteRows f T := by
  obtain ⟨P⟩ := plane_axes hW
  obtain ⟨R⟩ := P.ratio hP
  have hA := (abs_nonneg (f 0)).trans (hb 0)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro K _
  refine ⟨P.p.val, R.x, R.y, Fintype.card ((Fin K × Fin d × Fin R.width) × Bool),
    A * (2 * (2 / Real.log 2) + 6), hP _ P.p.property, R.spaced, Nat.pos_of_ne_zero R.smoothY.1,
    R.unitX, R.unitY, by positivity, ?_⟩
  intro M
  filter_upwards [hT.eventually (eventually_ge_atTop 1),
    hT.eventually (eventually_ge_atTop (K:ℝ)), hT.eventually (eventually_ge_atTop ((M:ℝ)^2))]
    with i hi hk hm
  obtain ⟨r, hr, hl, hC⟩ := square_padding hA hi hk hm
  exact ⟨r, hr, R.rows hP hs ht hb (by linarith : 0 < T i) hl hC⟩

end
end PositiveForms.Frequency.Truncation

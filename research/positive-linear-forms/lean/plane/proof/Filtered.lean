import Frequency
import Mathlib.Analysis.Fourier.AddCircle

/-!
# A finite L² estimate for a pair of lists

The functions below use the circle of period one with probability Haar measure.
We prove an averaging identity for projection onto multiples of a frequency
and the square-norm estimate for nonconstant terms from two geometric lists.

Research directed by Sepehr Karimi. Argument, formalization and drafting
by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency
open AddCircle MeasureTheory
open scoped InnerProductSpace

noncomputable section

abbrev Torus := AddCircle (1 : ℝ)
abbrev H := Lp ℂ 2 (@AddCircle.haarAddCircle 1 inferInstance)

def step (n : ℕ) : Torus := ((1 / (n:ℝ) : ℝ) : Torus)

theorem step_iff {n : ℕ} (hn : 0 < n) (m : ℤ) :
    fourier m (step n) = 1 ↔ (n:ℤ) ∣ m := by
  rw [fourier_apply, Circle.coe_eq_one, ← AddCircle.toCircle_zero (T := (1:ℝ)),
    (AddCircle.injective_toCircle one_ne_zero).eq_iff, step,
    ← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [zsmul_eq_mul, mul_one, ← mul_div_assoc, eq_div_iff hn']
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d, ?_⟩
    rw [mul_comm]
    exact_mod_cast hd.symm
  · rintro ⟨d,hd⟩
    refine ⟨d, ?_⟩
    rw [mul_comm]
    exact_mod_cast hd.symm

theorem step_period {n : ℕ} (hn : 0 < n) (m : ℤ) :
    (fourier m (step n))^n = 1 := by
  have h := (step_iff hn ((n:ℤ)*m)).mpr (dvd_mul_right _ _)
  rw [fourier_apply, mul_smul, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow] at h
  exact h

theorem translate_mode (x : Torus) (n i : ℕ) (m : ℤ) :
    fourier m (x + i • step n) = fourier m x * fourier m (step n) ^ i := by
  simp only [fourier_apply, smul_add, smul_comm m i, AddCircle.toCircle_add,
    AddCircle.toCircle_nsmul, Circle.coe_mul, Circle.coe_pow]

/-- Uniform average over the fibre of multiplication by n. -/
def project (n : ℕ) (F : Torus → ℂ) (x : Torus) : ℂ :=
  (n:ℂ)⁻¹ * ∑ i ∈ Finset.range n, F (x + i • step n)

theorem average_mode {n : ℕ} (hn : 0 < n) (x : Torus) (m : ℤ) :
    project n (fourier m) x = if (n:ℤ) ∣ m then fourier m x else 0 := by
  unfold project
  simp_rw [translate_mode, ← Finset.mul_sum]
  split_ifs with h
  · rw [(step_iff hn m).mpr h]
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp
    field_simp
  · have hu := mt (step_iff hn m).mp h
    have ha := geom_sum_mul (fourier m (step n)) n
    rw [step_period hn, sub_self] at ha
    rw [(mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hu), mul_zero, mul_zero]

/-- Finite Parseval with an injective frequency map only on the support. -/
theorem parseval {α : Type*} (s : Finset α) (w : α → ℤ) (c : α → ℂ)
    (hi : Set.InjOn w ↑s) :
    ‖∑ i ∈ s, c i • (fourierLp (T := 1) 2 (w i) : H)‖^2 =
      ∑ i ∈ s, ‖c i‖^2 := by
  let F : α → H := fun i => c i • fourierLp 2 (w i)
  have h : Orthonormal ℂ (fourierLp (T := 1) 2) := orthonormal_fourier
  change ‖∑ i ∈ s, F i‖^2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi'
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi']
  · rw [inner_self_eq_norm_sq]
    simp only [F, norm_smul, h.norm_eq_one, mul_one]
  · intro j hj hji
    have hneq : w i ≠ w j := fun he => hji (hi hi' hj he).symm
    simp only [F, inner_smul_left, inner_smul_right, h.inner_eq_zero hneq, mul_zero]

variable {p x y B L : ℕ} {I J : Finset ℕ} {f g : ℕ → ℕ}

/-- Integer index before removing the common power of p. -/
def mode (p k : ℕ) (f g : ℕ → ℕ) (e : ℤ) (u : ℕ × ℕ) : ℤ :=
  (p:ℤ)^k * frequency f g e u

theorem mode_dvd (hp : p.Prime) (k : ℕ) (e : ℤ) (u : ℕ × ℕ) :
    ((↑(p^(k+B) : ℕ) : ℤ) ∣ mode p k f g e u) ↔
    ((f u.1 : ℤ) ≡ e * g u.2 [ZMOD ↑(p^B : ℕ)]) := by
  have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [mode, pow_add, Nat.cast_mul, Nat.cast_pow, mul_dvd_mul_iff_left (pow_ne_zero k hp'),
    frequency, ← Int.dvd_neg, neg_sub, Int.modEq_iff_dvd]

/-- Keep all nonzero terms and subtract the constant before projection.
The coefficient assigned to a pair may be any complex number. -/
def centered (p k : ℕ) (I J : Finset ℕ) (f g : ℕ → ℕ) (e : ℤ)
    (c : ℕ × ℕ → ℂ) (z : Torus) : ℂ :=
  ∑ u ∈ I ×ˢ J, if frequency f g e u ≠ 0 then c u * fourier (mode p k f g e u) z else 0

theorem projected (hp : p.Prime) (k B : ℕ) (e : ℤ) (c : ℕ × ℕ → ℂ) (z : Torus) :
    project (p^(k+B)) (centered p k I J f g e c) z =
      ∑ u ∈ survives p B I J f g e, c u * fourier (mode p k f g e u) z := by
  rw [project]
  unfold centered
  rw [Finset.sum_comm, Finset.mul_sum, survives, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hn : frequency f g e u ≠ 0
  · simp only [if_pos hn, ← Finset.mul_sum, ← mode_dvd (k := k) hp]
    rw [mul_left_comm, ← project, average_mode (pow_pos hp.pos _) z (mode p k f g e u)]
    by_cases hd : (↑(p^(k+B) : ℕ) : ℤ) ∣ mode p k f g e u
    · rw [if_pos hd, if_pos (And.intro hd hn)]
    · rw [if_neg hd, if_neg (fun hh => hd hh.1), mul_zero]
  · simp [hn]

/-- The square-norm bound for any one signed product of two lists.
An O(1/T²) bound per pair and a window of length O(T) give O(1/T³). -/
theorem projected_energy (hp : p.Prime) (hxy : y < x) (hy0 : 0 < y)
    (hx : p.Coprime x) (hy : p.Coprime y)
    (hB : liftCost p x y + Nat.log p (2*(2*L)) < B)
    (hf : Geometric p x y L I f) (hg : Geometric p x y L J g)
    (k : ℕ) (e : ℤ) (c : ℕ × ℕ → ℂ) {A : ℝ}
    (hc : ∀ u ∈ I ×ˢ J, ‖c u‖ ≤ A) :
    ‖∑ u ∈ survives p B I J f g e, c u • (fourierLp 2 (mode p k f g e u) : H)‖^2
        ≤ ((L:ℝ)+1) * A^2 := by
  obtain ⟨hcard,hinj⟩ := survivor_properties hp hxy hy0 hx hy hB hf hg e
  have hidx : Set.InjOn (mode p k f g e) ↑(survives p B I J f g e) := by
    intro u hu v hv he
    have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact hinj hu hv (mul_left_cancel₀ (pow_ne_zero k hp') he)
  rw [parseval _ _ _ hidx]
  calc
    _ ≤ ∑ _u ∈ survives p B I J f g e, A^2 := Finset.sum_le_sum fun u hu =>
      pow_le_pow_left₀ (norm_nonneg _) (hc u (Finset.mem_filter.mp hu).1) 2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast hcard

/-- A representative of the averaged polynomial with its mean removed,
together with the explicit norm estimate in probability Haar measure. -/
theorem pair_estimate (hp : p.Prime) (hxy : y < x) (hy0 : 0 < y)
    (hx : p.Coprime x) (hy : p.Coprime y)
    (hB : liftCost p x y + Nat.log p (2*(2*L)) < B)
    (hf : Geometric p x y L I f) (hg : Geometric p x y L J g)
    (k : ℕ) (e : ℤ) (c : ℕ × ℕ → ℂ) {A : ℝ}
    (hc : ∀ u ∈ I ×ˢ J, ‖c u‖ ≤ A) :
    ∃ G : H, (⇑G =ᵐ[haarAddCircle] project (p^(k+B)) (centered p k I J f g e c)) ∧
      ‖G‖^2 ≤ ((L:ℝ)+1) * A^2 := by
  let S := survives p B I J f g e
  let X := fun u => c u • (fourierLp 2 (mode p k f g e u) : H)
  refine ⟨∑ u ∈ S, X u, ?_, projected_energy hp hxy hy0 hx hy hB hf hg k e c hc⟩
  have hall : ∀ᵐ z ∂(@haarAddCircle 1 inferInstance), ∀ u ∈ S,
      X u z = c u * fourier (mode p k f g e u) z := by
    apply (Finset.eventually_all S).mpr
    intro u _
    filter_upwards [Lp.coeFn_smul (c u) (fourierLp 2 (mode p k f g e u) : H),
      coeFn_fourierLp (T := 1) 2 (mode p k f g e u)] with z hz ht
    change X u z = _ at hz
    rw [hz, Pi.smul_apply, ht, smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum S X, hall] with z hz ht
  rw [hz, Finset.sum_apply, projected hp]
  exact Finset.sum_congr rfl fun u hu => ht u hu

end
end PositiveForms.Frequency

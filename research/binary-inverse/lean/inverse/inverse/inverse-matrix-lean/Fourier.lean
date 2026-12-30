import Delocalization
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Averaging restrictions over cyclic translates

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). The only cyclic indices are those of the Fourier transform.
The quadratic form in this file is real. The real and imaginary parts of a
character supply its two real test vectors.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix
open scoped ComplexConjugate

variable {m : ℕ} [NeZero m] {ι : Type}

/-- Standard character with positive phase. -/
def wave (a k : ZMod m) : ℂ := ZMod.stdAddChar (a * k)

/-- Unnormalized Fourier sum, using the negative phase. -/
def raw (z : ZMod m → ℝ) (k : ZMod m) : ℂ := ∑ a, conj (wave a k) * (z a : ℂ)

/-- Squared magnitude in the unitary normalization. -/
def power (z : ZMod m → ℝ) (k : ZMod m) : ℝ :=
  Complex.normSq (raw z k) / (m : ℝ)

theorem power_nonneg (z : ZMod m → ℝ) (k : ZMod m) : 0 ≤ power z k :=
  div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)

theorem power_unitary (z : ZMod m → ℝ) (k : ZMod m) :
    power z k = ‖(∑ a, ZMod.stdAddChar (-(a*k)) * (z a : ℂ)) /
        (Real.sqrt m : ℂ)‖ ^ 2 := by
  simp only [power, raw, wave, AddChar.map_neg_eq_conj,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_ofReal,
    Real.mul_self_sqrt (Nat.cast_nonneg m)]

theorem wave_orthogonal (a b : ZMod m) :
    (∑ k, wave a k * conj (wave b k)) = if a = b then (m : ℂ) else 0 := by
  have h (x : ZMod m) : ∑ k, ZMod.stdAddChar (x * k) =
      if x = 0 then (m : ℂ) else 0 := by
    split_ifs with hx
    · simp [hx, ZMod.card, AddChar.map_zero_eq_one]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hx)
  simp only [wave, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, ← sub_mul, h, sub_eq_zero]

theorem wave_unit (a k : ZMod m) :
    (wave a k).re ^ 2 + (wave a k).im ^ 2 = 1 := by
  rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
    wave, ZMod.stdAddChar_apply, Circle.norm_coe, one_pow]

theorem wave_orthogonal_real (a b : ZMod m) :
    (∑ k, ((wave a k).re * (wave b k).re + (wave a k).im * (wave b k).im)) =
      if a = b then (m : ℝ) else 0 := by
  have h := congrArg Complex.re (wave_orthogonal a b)
  simpa [Complex.re_sum, Complex.mul_re, apply_ite] using h

theorem raw_shift (z : ZMod m → ℝ) (a k : ZMod m) :
    raw (fun d => z (a+d)) k = wave a k * raw z k := by
  rw [raw, raw, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun d => ?_
  change conj (wave d k) * (z (a+d) : ℂ) = wave a k * (conj (wave (a+d) k) * (z (a+d) : ℂ))
  rw [wave, wave, wave, ← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj,
    ← mul_assoc, ← AddChar.map_add_eq_mul, add_mul, neg_add, add_neg_cancel_left]

theorem raw_parseval (z v : ZMod m → ℝ) :
    (∑ k, raw z k * conj (raw v k)) = (m : ℂ) * ∑ a, (z a : ℂ) * (v a : ℂ) := by
  simp only [raw, map_sum, map_mul, starRingEnd_self_apply, Complex.conj_ofReal,
    Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ b, (∑ k, wave a k * conj (wave b k)) * (z b : ℂ) * (v a : ℂ) := by
      simp only [Finset.sum_mul]
      refine sum_congr rfl fun b _ => sum_congr rfl fun k _ => ?_
      ring
    _ = _ := by
      simp [wave_orthogonal, ite_mul, mul_assoc]

/-- Real autocorrelation at two arbitrary offsets. -/
theorem autocorrelation (z : ZMod m → ℝ) (a b : ZMod m) :
    (∑ d, z (a+d) * z (b+d)) = ∑ k, power z k *
      ((wave a k).re * (wave b k).re + (wave a k).im * (wave b k).im) := by
  have hc (k : ZMod m) :
      raw (fun d => z (a+d)) k * conj (raw (fun d => z (b+d)) k) =
        (Complex.normSq (raw z k) : ℂ) * (wave a k * conj (wave b k)) := by
    rw [raw_shift, raw_shift, map_mul, ← Complex.mul_conj]
    ring
  have hp := raw_parseval (fun d => z (a+d)) (fun d => z (b+d))
  simp only [hc] at hp
  have hr := congrArg Complex.re hp
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, Complex.conj_re, Complex.conj_im, mul_neg,
    sub_neg_eq_add, zero_mul, sub_zero] at hr
  have hm : (m : ℝ) ≠ 0 := NeZero.ne _
  apply mul_left_cancel₀ hm
  rw [← hr, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold power
  field_simp

section Matrix

variable [Fintype ι]

def cosine (t : ι → ZMod m) (k : ZMod m) (i : ι) := (wave (t i) k).re
def sine   (t : ι → ZMod m) (k : ZMod m) (i : ι) := (wave (t i) k).im

def response (A : Mat ι) (t : ι → ZMod m) (k : ZMod m) :=
  q A (cosine t k) + q A (sine t k)

/-- The raw translates identity for every real matrix A. Positivity is
needed only when enlarging a subset of translates to the whole group. -/
theorem shift_parseval (A : Mat ι) (t : ι → ZMod m) (z : ZMod m → ℝ) :
    (∑ d, q A (fun i => z (t i + d))) = ∑ k, power z k * response A t k := by
  have expand (x : ι → ℝ) : q A x = ∑ i, ∑ j, A i j * (x i * x j) := by
    simp only [q, dotProduct, mulVec, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  simp only [response, expand, ← sum_add_distrib, Finset.mul_sum]
  rw [sum_comm, sum_comm (f := fun k i => ∑ j, power z k *
    (A i j * (cosine t k i * cosine t k j) + A i j * (sine t k i * sine t k j)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_comm (f := fun k j => power z k *
    (A i j * (cosine t k i * cosine t k j) + A i j * (sine t k i * sine t k j)))]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, autocorrelation, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold cosine sine
  ring

theorem sum_response {t : ι → ZMod m} (ht : Function.Injective t) (A : Mat ι) :
    (∑ k, response A t k) = (m : ℝ) * trace A := by
  classical
  have hh (i j : ι) : (∑ k, (cosine t k i * cosine t k j + sine t k i * sine t k j)) =
      if i = j then (m : ℝ) else 0 := by
    simpa only [cosine, sine, ht.eq_iff] using wave_orthogonal_real (t i) (t j)
  have expand (k : ZMod m) : response A t k =
      ∑ i, ∑ j, A i j * (cosine t k i * cosine t k j + sine t k i * sine t k j) := by
    simp only [response, q, dotProduct, mulVec, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  simp only [expand, Matrix.trace, diag_apply, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← Finset.mul_sum, hh]
  simp [mul_ite, mul_comm]

theorem response_nonneg {A : Mat ι} (hA : A.PosSemidef) (t : ι → ZMod m) (k : ZMod m) :
    0 ≤ response A t k := add_nonneg (q_nonneg hA _) (q_nonneg hA _)

theorem response_one [DecidableEq ι] (t : ι → ZMod m) (k : ZMod m) :
    response 1 t k = (Fintype.card ι : ℝ) := by
  simp only [response, q_one, ← sum_add_distrib, cosine, sine, wave_unit]
  simp

/-- One list of weights determined by P and J works for all tests and all
subordinate restricted projectors. -/
def weight (J P : Mat ι) (t : ι → ZMod m) (k : ZMod m) :=
  response (pair J P) t k / (2 * (m : ℝ))

theorem weight_nonneg {P : Mat ι} (J : Mat ι) (hP : P.PosSemidef)
    (t : ι → ZMod m) (k : ZMod m) : 0 ≤ weight J P t k :=
  div_nonneg (response_nonneg (pair_psd J hP) _ _) (by positivity)

theorem sum_weight [DecidableEq ι] {J : Mat ι} (hJ : Jᵀ * J = 1)
    (P : Mat ι) {t : ι → ZMod m} (ht : Function.Injective t) :
    (∑ k, weight J P t k) = trace P := by
  simp only [weight, ← Finset.sum_div, sum_response ht, pair_trace hJ]
  have hm : (m : ℝ) ≠ 0 := NeZero.ne _
  field_simp

theorem weight_le [DecidableEq ι] {J P : Mat ι} (hJ : Jᵀ * J = 1)
    (hP : (1 - P).PosSemidef) (t : ι → ZMod m) (k : ZMod m) :
    weight J P t k ≤ (Fintype.card ι : ℝ) / (m : ℝ) := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [weight, ← response_one t k, div_le_div_iff₀ (by positivity) hm]
  have h : response (pair J P) t k ≤ 2 * response 1 t k := by
    unfold response
    linarith [pair_le_two hJ hP (cosine t k), pair_le_two hJ hP (sine t k)]
  linarith [mul_le_mul_of_nonneg_right h hm.le]

end Matrix
end Opposed

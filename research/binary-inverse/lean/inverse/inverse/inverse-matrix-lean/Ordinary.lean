import Covariance

/-!
# Physical integer coordinates

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). This interface makes the common integer translation and
the normalization of the Fourier vectors explicit. It covers negative sites.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix
open scoped ComplexConjugate

variable {ι : Type} {n m r : ℕ}

/-- The reserve starts at t. The original interval starts at t + 2n. -/
def integerAnti [Fintype ι] (t : ℤ) (u : ι → ℕ) (A : Mat ι) (h : ℤ) : ℝ :=
  ∑ i, ∑ j, if (t + u i) + (t + u j) = h then A i j else 0

theorem integerAnti_eq [Fintype ι] (t : ℤ) (u : ι → ℕ) (A : Mat ι) (h : ℤ) :
    integerAnti t u A h = if 2*t ≤ h then anti u A (h-2*t).toNat else 0 := by
  by_cases hh : 2*t ≤ h
  · rw [if_pos hh, anti, integerAnti]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [show (t + u i) + (t + u j) = h ↔ u i + u j = (h-2*t).toNat by omega]
  · have he (i j : ι) : (t + u i) + (t + u j) ≠ h := by omega
    simp [integerAnti, hh, he]

section Transform

variable [NeZero m]

/-- Physical-coordinate Fourier transform. The value of stdAddChar at d
is exp(2π i d/m). Only the Fourier phase uses modular arithmetic. -/
def fourierAt (t : ℤ) (z : Site n → ℝ) (k : ZMod m) :=
  (∑ i : Site n, ZMod.stdAddChar (-(((t : ZMod m) + (i.val : ZMod m)) * k)) * (z i : ℂ)) /
    (Real.sqrt m : ℂ)

omit [NeZero m] in
theorem reserve_embedding (hm : 6*n ≤ m) :
    Function.Injective (fun i : Site n => (i.val : ZMod m)) := by
  intro i j h
  have hh := congrArg ZMod.val h
  dsimp at hh
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hm), ZMod.val_natCast_of_lt (j.isLt.trans_le hm)] at hh
  exact Fin.ext hh

theorem raw_pad (hm : 6*n ≤ m) (z : Site n → ℝ) (k : ZMod m) :
    raw (pad z) k = ∑ i : Site n, ZMod.stdAddChar (-((i.val : ZMod m)*k)) * (z i : ℂ) := by
  let e := fun i : Site n => (i.val : ZMod m)
  have he : Set.InjOn e ↑(univ : Finset (Site n)) := (reserve_embedding hm).injOn
  unfold raw
  rw [← sum_subset (subset_univ (univ.image e)) (by
    intro x _ hx
    have h : ¬ x.val < 6*n := by
      intro h
      exact hx (mem_image.mpr ⟨⟨x.val,h⟩, mem_univ _, ZMod.natCast_zmod_val x⟩)
    simp [pad, h]), sum_image he]
  exact sum_congr rfl fun i _ => by
    simp only [e, pad_apply hm, wave, AddChar.map_neg_eq_conj]

theorem fourierAt_power (hm : 6*n ≤ m) (t : ℤ) (z : Site n → ℝ) (k : ZMod m) :
    ‖fourierAt t z k‖ ^ 2 = power (pad z) k := by
  have he : fourierAt t z k =
      ZMod.stdAddChar (-((t : ZMod m)*k)) * raw (pad z) k / (Real.sqrt m : ℂ) := by
    rw [fourierAt, raw_pad hm, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [add_mul, neg_add, AddChar.map_add_eq_mul, mul_assoc]
  rw [he, ← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _), power,
    Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe, one_pow, one_mul]

end Transform

variable [NeZero n]

/-- All ordinary sums in physical coordinates, including the norm and
trace bounds stated in the paper. The same pair works for every translation t. -/
theorem ordinary_covariance (S : Finset (Core n)) (V : Space S) (W : Space (Site n))
    (hr : 0 < r) (hr' : r ≤ 2*n) (hd : codim V ≤ r) (he : 8 * codim W ≤ r) :
    ∃ (A : Mat S) (B : Mat (Site n)),
      A.PosSemidef ∧ (1-A).PosSemidef ∧
      (∀ x, A.toEuclideanLin x ∈ V) ∧ ((S.card : ℝ) - 2*r)/32 ≤ trace A ∧
      B.PosSemidef ∧ (1-B).PosSemidef ∧
      (∀ x, B.toEuclideanLin x ∈ W) ∧ (∀ j, B j j ≤ (r : ℝ)/(2*n)) ∧
      (∀ (t : ℤ) z, q B z ≤ 8 * largest r (fun k : ZMod (8*n) => ‖fourierAt t z k‖^2)) ∧
      (∀ t h : ℤ, |integerAnti t (activeSite S) A h + integerAnti t Fin.val B h| ≤
        (70/32 : ℝ) * ⌈((2 * (n : ℝ)) / r)^2⌉₊ +
        16 * Real.pi * (1 + Real.log (2 * (n : ℝ))) + 1) := by
  obtain ⟨A, B, hA, hB, h⟩ := covariance S V W hr hr' hd he
  refine ⟨A, B, hA.psd, ?_, hA.range, hA.tr, hB.psd, ?_, hB.range, hB.diagonal, ?_, ?_⟩
  · have hp := hA.upper.add ((PosSemidef.one (n := S) (R := ℝ)).smul (by norm_num : (0:ℝ) ≤ 31/32))
    rwa [show (1/32 : ℝ) • 1 - A + (31/32 : ℝ) • 1 = 1-A by module] at hp
  · have hp := hB.half.add
      ((PosSemidef.one (n := Site n) (R := ℝ)).smul (by norm_num : (0:ℝ) ≤ 1/2))
    rwa [show (1/2 : ℝ) • 1 - B + (1/2 : ℝ) • 1 = 1-B by module] at hp
  · intro t z
    have hh : (fun k : ZMod (8*n) => ‖fourierAt t z k‖^2) = power (m := 8*n) (pad z) :=
      funext (fun _ => fourierAt_power (by omega) _ _ _)
    rw [hh]
    exact hB.fourier z
  · intro t h'
    rw [integerAnti_eq, integerAnti_eq]
    split_ifs
    · exact h _
    · rw [add_zero, abs_zero]
      exact (abs_nonneg _).trans (h 0)

end Opposed

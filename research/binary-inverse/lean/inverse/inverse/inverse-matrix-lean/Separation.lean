import Active
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Separation and the ordinary antidiagonal map

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). A unit of slack allows separation from an open cube.
No compactness or closure assumption is required on the feasible set.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix

variable {ι : Type} {m n r : ℕ}

section Duality

variable [Fintype ι] [DecidableEq ι]

theorem cube_separator (K : Set (ι → ℝ)) (hK : Convex ℝ K) (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ c : ι → ℝ, (∑ i, |c i|) ≤ 1 → ∃ x ∈ K, ∑ i, c i * x i ≤ E) :
    ∃ x ∈ K, ∀ i, |x i| ≤ E + 1 := by
  by_contra hno
  have hd : Disjoint (Metric.ball (0 : ι → ℝ) (E+1)) K := by
    refine Set.disjoint_left.mpr fun x hx hk => hno ⟨x, hk, ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    intro i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans hx.le
  obtain ⟨f, a, hlo, hhi⟩ := geometric_hahn_banach_open (convex_ball _ _) Metric.isOpen_ball hK hd
  let b (i : ι) := f (Pi.single i 1)
  have hf (x : ι → ℝ) : f x = ∑ i, b i * x i := by
    have hx : (∑ i, x i • (Pi.single i 1 : ι → ℝ)) = x := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← hx]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  let z := fun i => if 0 ≤ b i then E else -E
  have hz : ‖z‖ ≤ E := by
    apply (pi_norm_le_iff_of_nonneg hE).mpr
    intro i
    simp [z, apply_ite, Real.norm_eq_abs, abs_of_nonneg hE]
  have hza : f z < a := hlo z (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  let D := ∑ i, |b i|
  have hD : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  have hfz : f z = D * E := by
    rw [hf]
    unfold D z
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (by linarith : b i < 0)]
      ring
  let c := fun i => b i / D
  have hc : ∑ i, |c i| ≤ 1 := by
    simp only [c, abs_div, abs_of_nonneg hD, ← Finset.sum_div]
    change D / D ≤ 1
    rcases hD.eq_or_lt with hD | hD
    · rw [← hD]
      norm_num
    · exact le_of_eq (div_self hD.ne')
  obtain ⟨x, hx, hx'⟩ := h c hc
  have he (i : ι) : D * c i = b i := by
    rcases hD.eq_or_lt with hh | hh
    · have hle : |b i| ≤ D := single_le_sum (fun j _ => abs_nonneg (b j)) (mem_univ i)
      have hb : b i = 0 := abs_nonpos_iff.mp (by linarith)
      rw [← hh, zero_mul, hb]
    · unfold c
      field_simp
  have hfx : f x = D * ∑ i, c i * x i := by
    rw [hf, Finset.mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc, he]
  have hh := hhi x hx
  rw [hfz] at hza
  rw [hfx] at hh
  exact (not_lt.mpr (hh.trans (mul_le_mul_of_nonneg_left hx' hD))) hza

end Duality

section Ordinary

/-- Zero extension of a finite coefficient vector. -/
def extend (c : Fin m → ℝ) (t : ℕ) : ℝ := ∑ h : Fin m, if h.val = t then c h else 0

theorem extend_unit {c : Fin m → ℝ} (hc : ∑ h, |c h| ≤ 1) : UnitMass (extend c) := by
  intro S
  unfold extend
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum ?_).trans hc
  intro h _
  simp only [apply_ite (f := abs), abs_zero, sum_ite_eq]
  split_ifs <;> simp

/-- Ordinary pair sums on a chart u, including diagonal entries. -/
def anti [Fintype ι] (u : ι → ℕ) (A : Mat ι) (h : ℕ) :=
  ∑ i, ∑ j, if u i + u j = h then A i j else 0

def dualMatrix (u : ι → ℕ) (c : ℕ → ℝ) : Mat ι :=
  Matrix.of fun i j => c (u i + u j)

theorem dualMatrix_trace [Fintype ι] (u : ι → ℕ) (c : Fin m → ℝ) (A : Mat ι) :
    trace (dualMatrix u (extend c) * A) = ∑ h : Fin m, c h * anti u A h.val := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, dualMatrix, Matrix.of_apply,
    extend, anti, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    rw [sum_comm]
    enter [2, j]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Nat.add_comm (u j) (u i)]
  by_cases he : u i + u j = h.val
  · simp [he]
  · simp [he, Ne.symm he]

theorem anti_blend [Fintype ι] (u : ι → ℕ) (A B : Mat ι) (a b : ℝ) (h : ℕ) :
    anti u (a • A + b • B) h = a * anti u A h + b * anti u B h := by
  simp only [anti, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

def activeSite (S : Finset (Core n)) (i : S) : ℕ := 2*n+i.val.val

def combined (S : Finset (Core n)) (A : Mat S) (B : Mat (Site n)) (h : ℕ) :=
  anti (activeSite S) A h + anti Fin.val B h

theorem active_dual (S : Finset (Core n)) (c : ℕ → ℝ) :
    mask S (central n c) = dualMatrix (activeSite S) c := by
  ext i j
  simp only [mask, central, hankel, submatrix_apply, Matrix.of_apply, dualMatrix, activeSite]
  congr 1
  omega

theorem reserve_dual (n : ℕ) (c : ℕ → ℝ) : wide n c = dualMatrix Fin.val c := by
  ext i j
  simp [wide, hankel, dualMatrix]

theorem combined_trace (S : Finset (Core n)) (c : Fin (12*n) → ℝ)
    (A : Mat S) (B : Mat (Site n)) :
    trace (mask S (central n (extend c)) * A) + trace (wide n (extend c) * B) =
      ∑ h : Fin (12*n), c h * combined S A B h.val := by
  rw [active_dual, reserve_dual, dualMatrix_trace, dualMatrix_trace, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (mul_add _ _ _).symm

theorem combined_outside (S : Finset (Core n)) (A : Mat S) (B : Mat (Site n))
    {h : ℕ} (hh : 12*n ≤ h) : combined S A B h = 0 := by
  have h₁ (i j : S) : activeSite S i + activeSite S j ≠ h := by
    unfold activeSite
    omega
  have h₂ (i j : Site n) : i.val + j.val ≠ h := by omega
  simp [combined, anti, h₁, h₂]

end Ordinary
end Opposed

import Clip

/-!
# The divided difference and the two displacement equations

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). The two equations are treated together by splitting
their sum and their difference. Oddness supplies the second divided difference.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Matrix

namespace Cutoff

def wing (x y : ℝ) := high x * high y + mixedEdge x y + opposite x (-y)
def middle (x y : ℝ) := mid x * mid y + mixedEdge y x + mixedEdge (-y) (-x)
def divided (x y : ℝ) := wing x y + wing (-x) (-y) + middle x y

theorem wing_tame : Tame wing 6 := by
  have h := ((tame_rank high_le high_le).add mixedEdge_tame).add
    (opposite_tame.comp id Neg.neg)
  norm_num at h
  exact h

theorem middle_tame : Tame middle 5 := by
  have h := ((tame_rank mid_le mid_le).add mixedEdge_tame.flip).add
    (mixedEdge_tame.flip.comp Neg.neg Neg.neg)
  norm_num at h
  exact h

theorem divided_tame : Tame divided 17 := by
  have h := (wing_tame.add (wing_tame.comp Neg.neg Neg.neg)).add middle_tame
  norm_num at h
  exact h

theorem wing_zero {x : ℝ} (hx : ¬1 < x) (y : ℝ) : wing x y = 0 := by
  simp [wing, high, hx, mixedEdge_zero_left hx, opposite_zero_left hx]

theorem middle_zero {x : ℝ} (hx : ¬|x| ≤ 1) (y : ℝ) : middle x y = 0 := by
  have h : ¬|-x| ≤ 1 := by rwa [abs_neg]
  simp [middle, mid, hx, mixedEdge_zero_right _ hx, mixedEdge_zero_right _ h]

theorem wing_identity {x : ℝ} (hx : 1 < x) (y : ℝ) :
    wing x y * (x-y) = cap x - cap y := by
  rcases regions y with hy | hy | hy
  · have hy' : ¬|y| ≤ 1 := by linarith [le_abs_self y]
    rw [wing, mixedEdge_zero_right _ hy', opposite_zero_right _ (by linarith : ¬1 < -y),
      cap_hi hx, cap_hi hy]
    simp only [high, hx, hy, if_true, add_zero]
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < y := by linarith
    field_simp
    ring
  · have hy' : ¬|y| ≤ 1 := by linarith [neg_le_abs y]
    have hh : high y = 0 := by rw [high, if_neg (by linarith)]
    rw [wing, mixedEdge_zero_right _ hy', hh, mul_zero, zero_add, zero_add,
      sub_eq_add_neg x y, opposite_identity hx hy, cap_odd, sub_eq_add_neg]
  · have h₁ : ¬1 < -y := by linarith [abs_le.mp hy]
    have h₂ : high y = 0 := by rw [high, if_neg (by linarith [abs_le.mp hy])]
    rw [wing, h₂, mul_zero, zero_add, opposite_zero_right _ h₁, add_zero, mixedEdge_identity hx hy]

theorem middle_identity {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    middle x y * (x-y) = cap x - cap y := by
  rcases regions y with hy | hy | hy
  · have hh : mid y = 0 := by rw [mid, if_neg (by linarith [le_abs_self y])]
    rw [middle, hh, mul_zero, zero_add, mixedEdge_zero_left (by linarith : ¬1 < -y), add_zero]
    linarith [mixedEdge_identity hy hx]
  · have hh : mid y = 0 := by rw [mid, if_neg (by linarith [neg_le_abs y])]
    have h := mixedEdge_identity hy (show |-x| ≤ 1 by rwa [abs_neg])
    rw [cap_odd, cap_odd] at h
    rw [middle, hh, mul_zero, zero_add, mixedEdge_zero_left (by linarith : ¬1 < y), zero_add]
    linarith
  · rw [middle, mixedEdge_zero_left (by linarith [abs_le.mp hy] : ¬1 < y),
      mixedEdge_zero_left (by linarith [abs_le.mp hy] : ¬1 < -y), cap_mid hx, cap_mid hy]
    simp [mid, hx, hy]

theorem divided_identity (x y : ℝ) : divided x y * (x-y) = cap x - cap y := by
  rcases regions x with hx | hx | hx
  · rw [divided, wing_zero (by linarith : ¬1 < -x), add_zero,
      middle_zero (by linarith [le_abs_self x] : ¬|x| ≤ 1), add_zero, wing_identity hx]
  · rw [divided, wing_zero (by linarith : ¬1 < x), zero_add,
      middle_zero (by linarith [neg_le_abs x] : ¬|x| ≤ 1), add_zero]
    have h := wing_identity hx (-y)
    rw [cap_odd, cap_odd] at h
    linarith
  · rw [divided, wing_zero (by linarith [abs_le.mp hx] : ¬1 < x),
      wing_zero (by linarith [abs_le.mp hx] : ¬1 < -x), add_zero, zero_add, middle_identity hx]

theorem scaled_divided {L : ℝ} (hL : 0 < L) (x y : ℝ) :
    divided (x/L) (y/L) * (x-y) = clip L x - clip L y := by
  have h := divided_identity (x/L) (y/L)
  rw [← sub_div, ← mul_div_assoc, div_eq_iff hL.ne'] at h
  rw [h, clip, clip]
  ring

theorem scaled_plus {L : ℝ} (hL : 0 < L) (x y : ℝ) :
    divided (x/L) (-(y/L)) * (x+y) = clip L x + clip L y := by
  have h := scaled_divided hL x (-y)
  simp only [clip, neg_div, cap_odd, sub_neg_eq_add, mul_neg] at h
  exact h

end Cutoff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def disp (H X : Mat ι) := H * X - Xᵀ * H

theorem disp_entry (v : ι → ℝ) (Y : Mat ι) (i j : ι) :
    disp (diagonal v) Y i j = v i * Y i j - Y j i * v j := by
  rw [disp, Matrix.sub_apply, diagonal_mul, mul_diagonal, transpose_apply]

theorem disp_divided {L : ℝ} (hL : 0 < L) (v : ι → ℝ) (Y : Mat ι) :
    disp (diagonal (clip L ∘ v)) Y =
      (1/2 : ℝ) •
        ((Matrix.of fun i j => Cutoff.divided (v i/L) (v j/L)) ⊙
          (disp (diagonal v) Y + disp (diagonal v) Yᵀ) +
         (Matrix.of fun i j => Cutoff.divided (v i/L) (-(v j/L))) ⊙
          (disp (diagonal v) Y - disp (diagonal v) Yᵀ)) := by
  ext i j
  simp only [disp_entry, Function.comp_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.hadamard_apply, Matrix.of_apply, transpose_apply]
  have h₁ := congrArg (fun t => t * (Y i j + Y j i)) (Cutoff.scaled_divided hL (v i) (v j))
  have h₂ := congrArg (fun t => t * (Y i j - Y j i)) (Cutoff.scaled_plus hL (v i) (v j))
  linarith

theorem disp_diagonal_thin {v : ι → ℝ} {Y : Mat ι} {L E : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E)
    (h₁ : Thin (disp (diagonal v) Y) E) (h₂ : Thin (disp (diagonal v) Yᵀ) E) :
    Thin (disp (diagonal (clip L ∘ v)) Y) (34 * E) := by
  rcases hL.eq_or_lt with hL | hL
  · subst L
    intro X _
    have he : diagonal (clip 0 ∘ v) = 0 := by ext; simp [diagonal_apply, clip]
    simp only [he, disp, Matrix.zero_mul, Matrix.mul_zero, sub_zero,
      test, trace_zero, abs_zero]
    positivity
  rw [disp_divided hL]
  have hA := Cutoff.divided_tame ι (fun i => v i/L) (fun j => v j/L) _ _ (h₁.add h₂)
  have hB := Cutoff.divided_tame ι (fun i => v i/L) (fun j => -(v j/L)) _ _ (h₁.sub h₂)
  exact ((hA.add hB).smul (1/2)).mono (by rw [abs_of_pos (by norm_num)]; linarith)

omit [DecidableEq ι] in
theorem disp_conjugate (A V X : Mat ι) :
    Vᵀ * disp A X * V = Vᵀ * A * X * V - Vᵀ * Xᵀ * A * V := by
  simp only [disp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

theorem disp_spectral {V : Mat ι} (hV : Vᵀ * V = 1) (v : ι → ℝ) (X : Mat ι) :
    Vᵀ * disp (spectral V v) X * V = disp (diagonal v) (Vᵀ * X * V) := by
  rw [disp_conjugate, spectral]
  have hleft : Vᵀ * (V * diagonal v * Vᵀ) = diagonal v * Vᵀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [hleft, disp]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, hV, Matrix.mul_one]

theorem Thin.conjugate {A V : Mat ι} {E : ℝ} (h : Thin A E) (hV : Vᵀ * V = 1) :
    Thin (Vᵀ * A * V) E :=
  (h.mul_left (orthogonal_contract hV).transpose).mul_right (orthogonal_contract hV)

theorem Thin.of_conjugate {A V : Mat ι} {E : ℝ} (h : Thin (Vᵀ * A * V) E)
    (hV : Vᵀ * V = 1) : Thin A E := by
  have hv : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hh := (h.mul_left (orthogonal_contract hV)).mul_right (orthogonal_contract hV).transpose
  rwa [← Matrix.mul_assoc V _ V, ← Matrix.mul_assoc V Vᵀ, hv, Matrix.one_mul,
    Matrix.mul_assoc, hv, Matrix.mul_one] at hh

/-- Finite substitute for the operator-smooth functional calculus in the
active-diagonal argument. Both original displacements are tested. -/
theorem clip_displacement {V : Mat ι} {v : ι → ℝ} {X : Mat ι} {L E : ℝ}
    (hV : Vᵀ * V = 1) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (h₁ : Thin (disp (spectral V v) X) E)
    (h₂ : Thin (disp (spectral V v) Xᵀ) E) :
    Thin (disp (spectral V (clip L ∘ v)) X) (34 * E) := by
  have ha := h₁.conjugate hV
  have hb := h₂.conjugate hV
  rw [disp_spectral hV] at ha hb
  refine Thin.of_conjugate (V := V) ?_ hV
  rw [disp_spectral hV]
  refine disp_diagonal_thin hL hE ha ?_
  simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using hb

end Opposed

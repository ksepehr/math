import Frobenius

/-!
# Averaging the displaced diagonal entries

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). Invalid reflected pairs have value zero. Each valid
entry is counted at most once even if the averaging length exceeds the grid.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix

variable {m k w r : ℕ}

def back (k : ℕ) (i : Fin m) : Fin m := ⟨i.val-k, by omega⟩

def reflected (D : Mat (Fin m)) (k : ℕ) (i : Fin m) :=
  if k ≤ i.val then (if h : i.val+k < m then |D (back k i) ⟨i.val+k,h⟩| else 0) else 0

theorem reflected_of_disp (D : Mat (Fin m)) (k : ℕ) (i : Fin m) (h : k ≤ i.val) :
    |D i i| ≤ reflected D k i + |disp D (forward m k) (back k i) i| := by
  have hb : (back k i).val + k = i.val := Nat.sub_add_cancel h
  rw [disp, Matrix.sub_apply, mul_forward, forward_transpose_left, reflected, if_pos h]
  have ht : (back k i).val + k < m := by omega
  rw [dif_pos ht, show (⟨(back k i).val+k,ht⟩ : Fin m) = i from Fin.ext hb]
  split_ifs with hi
  · have htri (x y : ℝ) : |x| ≤ |y| + |y - x| := by
      simpa only [sub_sub_cancel] using abs_sub y (y-x)
    exact htri _ _
  · simp

theorem sum_diag_one (D : Mat (Fin m)) (k : ℕ)
    (hd : ∀ i, |D i i| ≤ 2) (ht : Thin (disp D (forward m k)) (68 * (k : ℝ))) :
    (∑ i, |D i i|) ≤ (∑ i, reflected D k i) + 70 * (k : ℝ) := by
  let s := univ.filter (fun i : Fin m => k ≤ i.val)
  let t := univ.filter (fun i : Fin m => ¬ k ≤ i.val)
  have hsplit (f : Fin m → ℝ) : (∑ i ∈ s, f i) + (∑ i ∈ t, f i) = ∑ i, f i :=
    sum_filter_add_sum_filter_not _ _ _
  have hu : Set.InjOn (back (m := m) k) ↑s := by
    intro i hi j hj h
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    simp only [back, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  have h₁ : ∑ i ∈ s, |D i i| ≤ (∑ i, reflected D k i) + 68 * (k : ℝ) := by
    have h := sum_le_sum (s := s) (fun i hi => reflected_of_disp D k i (mem_filter.mp hi).2)
    rw [sum_add_distrib] at h
    exact h.trans (add_le_add
      (sum_le_univ_sum_of_nonneg fun i => by unfold reflected; split_ifs <;> simp)
      (ht.partial s (back k) hu))
  have h₂ : ∑ i ∈ t, |D i i| ≤ 2 * (k : ℝ) := by
    have ht' : t.card ≤ k := by simpa [t] using card_left m k
    have hh := sum_le_card_nsmul t (fun i => |D i i|) 2 (fun i _ => hd i)
    rw [nsmul_eq_mul] at hh
    linarith [show (t.card : ℝ) ≤ k by exact_mod_cast ht']
  rw [← hsplit]
  linarith

/-- Distinctness of every valid reflected entry, used before Cauchy–Schwarz. -/
theorem reflected_squares (D : Mat (Fin m)) (w : ℕ) :
    (∑ p : Fin w × Fin m, reflected D p.1.val p.2 ^ 2) ≤ ∑ i, ∑ j, D i j ^ 2 := by
  let S := univ.filter fun p : Fin w × Fin m =>
    p.1.val ≤ p.2.val ∧ p.2.val + p.1.val < m
  let e (p : Fin w × Fin m) : Fin m × Fin m :=
    (back p.1.val p.2, if h : p.2.val + p.1.val < m then ⟨p.2.val+p.1.val,h⟩ else p.2)
  have he : Set.InjOn e ↑S := by
    intro p hp q hq h
    obtain ⟨hp₁, hp₂⟩ := (mem_filter.mp hp).2
    obtain ⟨hq₁, hq₂⟩ := (mem_filter.mp hq).2
    simp only [e, back, hp₂, hq₂, dif_pos, Prod.mk.injEq, Fin.mk.injEq] at h
    apply Prod.ext <;> apply Fin.ext <;> omega
  have hs : (∑ p : Fin w × Fin m, reflected D p.1.val p.2 ^ 2) =
      ∑ p ∈ S.image e, D p.1 p.2 ^ 2 := by
    rw [sum_image he, show S = _ from rfl, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p.1.val ≤ p.2.val
    · by_cases hh : p.2.val+p.1.val < m <;> simp [reflected, e, h, hh]
    · simp [reflected, h]
  rw [hs, ← Fintype.sum_prod_type (fun p : Fin m × Fin m => D p.1 p.2 ^ 2)]
  exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

theorem reflected_sum (D : Mat (Fin m)) {L : ℝ} (hL : 0 ≤ L)
    (hf : (∑ i, ∑ j, D i j ^ 2) ≤ m * (2*L)^2)
    (hw : m^2 ≤ w * r^2) :
    (∑ k : Fin w, ∑ i, reflected D k.val i) ≤ (w : ℝ) * (2*r*L) := by
  let f := fun p : Fin w × Fin m => reflected D p.1.val p.2
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul] at hcs
  have hw' : (m : ℝ)^2 ≤ (w : ℝ) * (r : ℝ)^2 := by exact_mod_cast hw
  have hsq : (∑ p, f p)^2 ≤ ((w : ℝ) * (2*r*L))^2 := by
    refine hcs.trans ((mul_le_mul_of_nonneg_left ((reflected_squares D w).trans hf)
      (by positivity)).trans ?_)
    linarith [mul_le_mul_of_nonneg_right hw' (show 0 ≤ (w : ℝ)*(2*L)^2 by positivity)]
  rw [Fintype.sum_prod_type] at hsq
  exact le_of_sq_le_sq hsq (by positivity)

/-- Averaging gives the diagonal bound at any cutoff, with w r² ≥ m².
Here m denotes the input dimension and w the averaging length. -/
theorem sum_diag_average (D : Mat (Fin m)) {L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ i, |D i i| ≤ 2)
    (hf : (∑ i, ∑ j, D i j ^ 2) ≤ m * (2*L)^2)
    (ht : ∀ k, Thin (disp D (forward m k)) (68 * (k : ℝ)))
    (hw : m^2 ≤ w * r^2) (hw' : 0 < w) :
    (∑ i, |D i i|) ≤ 2 * r * L + 70 * w := by
  have hh (k : Fin w) : (∑ i, |D i i|) ≤ (∑ i, reflected D k.val i) + 70 * (w : ℝ) := by
    refine (sum_diag_one D k.val hd (ht _)).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr k.isLt.le) (by norm_num)
  have h := sum_le_sum (s := univ) (fun k _ => hh k)
  rw [sum_const, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul] at h
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr hw' : 0 < (w : ℝ))
  linarith [reflected_sum D hL hf hw]

theorem clipped_diagonal {c : ℕ → ℝ} (hc : UnitMass c) {a : ℕ}
    {V : Mat (Fin m)} {v : Fin m → ℝ} (hV : Vᵀ * V = 1) (he : hankel m c a = spectral V v)
    {L : ℝ} (hL : 0 ≤ L) (hL' : L ≤ 1) (hw : m^2 ≤ w * r^2) (hw' : 0 < w) :
    (∑ i, |spectral V (clip L ∘ v) i i|) ≤ 2 * r * L + 70 * w := by
  refine sum_diag_average _ hL ?_ ?_ (cutoff_thin hc hV he hL) hw hw'
  · intro i
    exact (clipped_diag hV hL i).trans (by linarith)
  · simpa only [Fintype.card_fin] using
      spectral_frobenius (v := clip L ∘ v) hV (fun i => clip_bound hL (v i))

end Opposed

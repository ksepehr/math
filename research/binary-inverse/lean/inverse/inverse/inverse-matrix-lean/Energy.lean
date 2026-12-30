import Fourier

/-!
# Common Fourier weights and the largest-r energy estimate

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). We allow any padding length m ≥ 6n and then specialize
to m = 8n = 4N. Here the reserve chart starts at 0.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix

variable {n m r : ℕ} {ι : Type}

section Largest

variable [Fintype ι]

/-- Sum of the r largest values for a nonnegative list, defined as the maximum
over subsets with at most r elements. -/
def largest (r : ℕ) (p : ι → ℝ) : ℝ :=
  (univ.powerset.filter fun E : Finset ι => E.card ≤ r).sup'
    ⟨∅, by simp⟩ (fun E => ∑ k ∈ E, p k)

theorem largest_le (r : ℕ) (p : ι → ℝ) (C : ℝ)
    (h : ∀ E : Finset ι, E.card ≤ r → (∑ k ∈ E, p k) ≤ C) : largest r p ≤ C := by
  unfold largest
  exact sup'_le _ _ fun E hE => h E (mem_filter.mp hE).2

theorem sum_le_largest (r : ℕ) (p : ι → ℝ) {E : Finset ι} (h : E.card ≤ r) :
    (∑ k ∈ E, p k) ≤ largest r p := by
  unfold largest
  exact le_sup' (fun E => ∑ k ∈ E, p k) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), h⟩)

/-- A fractional allocation of total mass at most r and individual weights
at most one is dominated by some r-element subset. -/
theorem weighted_le_largest [DecidableEq ι] (p w : ι → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hw : ∀ k, 0 ≤ w k) (hw' : ∀ k, w k ≤ 1) (hr : 0 < r) (hr' : r ≤ Fintype.card ι)
    (hs : ∑ k, w k ≤ (r : ℝ)) : ∑ k, w k * p k ≤ largest r p := by
  have hne : (univ.powersetCard r : Finset (Finset ι)).Nonempty := by
    obtain ⟨E, hE⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := r) (by simpa)
    exact ⟨E, mem_powersetCard.mpr hE⟩
  obtain ⟨E, hE, hmax⟩ := (univ.powersetCard r).exists_max_image (fun S => ∑ k ∈ S, p k) hne
  have hcard := (mem_powersetCard.mp hE).2
  obtain ⟨a, ha, hmin⟩ := E.exists_min_image p (card_pos.mp (hcard.symm ▸ hr))
  have hout (b : ι) (hb : b ∉ E) : p b ≤ p a := by
    have hb' : b ∉ E.erase a := fun h => hb (erase_subset _ _ h)
    have hh := hmax (insert b (E.erase a)) (mem_powersetCard.mpr
      ⟨subset_univ _, by rw [card_insert_of_notMem hb', card_erase_of_mem ha, hcard]; omega⟩)
    rw [sum_insert hb', ← add_sum_erase E p ha] at hh
    exact le_of_add_le_add_right hh
  have hex : ∑ k, w k * (p k - p a) ≤ ∑ k ∈ E, (p k - p a) := by
    rw [← sum_add_sum_compl E]
    apply add_le_of_le_of_nonpos
    · refine sum_le_sum fun k hk => ?_
      exact mul_le_of_le_one_left (sub_nonneg.mpr (hmin k hk)) (hw' k)
    · refine sum_nonpos fun k hk => ?_
      exact mul_nonpos_of_nonneg_of_nonpos (hw k) (sub_nonpos.mpr (hout k (mem_compl.mp hk)))
  simp only [mul_sub, sum_sub_distrib, ← Finset.sum_mul, sum_const, hcard, nsmul_eq_mul] at hex
  exact le_trans (by linarith [mul_le_mul_of_nonneg_right hs (hp a)])
    (sum_le_largest r p hcard.le)

end Largest

section Cyclic

/-- Zero-extension in the reserve chart, padded at the right endpoint. -/
def pad (z : Site n → ℝ) (j : ZMod m) : ℝ :=
  if h : j.val < 6 * n then z ⟨j.val, h⟩ else 0

def positions (n m : ℕ) (i : Core n) : ZMod m := (i.val : ZMod m)

def dplus (m : ℕ) (s : Fin n) : ZMod m := ((3 * n + s.val : ℕ) : ZMod m)
def dminus (m : ℕ) (s : Fin n) : ZMod m := ((n - s.val : ℕ) : ZMod m)

theorem pad_apply (hm : 6 * n ≤ m) (z : Site n → ℝ) (j : Site n) :
    pad z (j.val : ZMod m) = z j := by
  simp only [pad, ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hm)]
  simp [j.isLt]

theorem positions_inj (hm : 6 * n ≤ m) : Function.Injective (positions n m) := by
  intro i j h
  have he := congrArg ZMod.val h
  simp only [positions, ZMod.val_natCast_of_lt (show i.val < m by omega),
    ZMod.val_natCast_of_lt (show j.val < m by omega)] at he
  exact Fin.ext he

theorem dplus_val (hm : 6 * n ≤ m) (s : Fin n) :
    (dplus m s).val = 3 * n + s.val :=
  ZMod.val_natCast_of_lt (by omega)

theorem dminus_val (hm : 6 * n ≤ m) (s : Fin n) :
    (dminus m s).val = n - s.val :=
  ZMod.val_natCast_of_lt (by omega)

theorem dplus_inj (hm : 6 * n ≤ m) : Function.Injective (dplus (n := n) m) := by
  intro s t h
  have he := congrArg ZMod.val h
  rw [dplus_val hm, dplus_val hm] at he
  exact Fin.ext (by omega)

theorem dminus_inj (hm : 6 * n ≤ m) : Function.Injective (dminus (n := n) m) := by
  intro s t h
  have he := congrArg ZMod.val h
  rw [dminus_val hm, dminus_val hm] at he
  exact Fin.ext (by omega)

theorem dseparated (hm : 6 * n ≤ m) (s t : Fin n) : dplus m s ≠ dminus m t := by
  intro h
  have he := congrArg ZMod.val h
  rw [dplus_val hm, dminus_val hm] at he
  omega

theorem translate_plus (hm : 6 * n ≤ m) (z : Site n → ℝ) (s : Fin n) :
    (fun i => pad z (positions n m i + dplus m s)) = z ∘ plus s := by
  funext i
  have h := pad_apply hm z (plus s i)
  simpa only [positions, plus, dplus, Nat.cast_add, Function.comp_apply,
    add_comm (i.val : ZMod m)] using h

theorem translate_minus (hm : 6 * n ≤ m) (z : Site n → ℝ) (s : Fin n) :
    (fun i => pad z (positions n m i + dminus m s)) = z ∘ minus s := by
  funext i
  have h := pad_apply hm z (minus s i)
  simpa only [positions, minus, dminus, Nat.cast_add, Function.comp_apply,
    add_comm (i.val : ZMod m)] using h

variable [NeZero m]

/-- All shifts in the two orientations are distinct modulo m. Enlarging the
sum to every cyclic translate therefore incurs no multiplicity factor. -/
theorem full_shifts (hm : 6 * n ≤ m) {A : Mat (Core n)} (hA : A.PosSemidef)
    (z : Site n → ℝ) :
    (∑ s : Fin n, (q A (z ∘ plus s) + q A (z ∘ minus s))) ≤
      ∑ k : ZMod m, power (pad z) k * response A (positions n m) k := by
  have h := sum_two_le (dplus_inj hm) (dminus_inj hm) (dseparated hm)
    (fun d => q A (fun i => pad z (positions n m i + d))) (fun _ => q_nonneg hA _)
  simp only [translate_plus hm, translate_minus hm, ← sum_add_distrib, shift_parseval] at h
  exact h

/-- The general envelope with its padding factor m/n = 2m/N. -/
theorem reserve_weighted (hm : 6 * n ≤ m) (J : Mat (Core n)) {P : Mat (Core n)}
    (hP : P.PosSemidef) {Q : Fin n → Mat (Core n)} (h : ∀ s, (P - Q s).PosSemidef)
    (z : Site n → ℝ) :
    q (reserve J Q) z ≤ (m : ℝ) / n *
      ∑ k : ZMod m, weight J P (positions n m) k * power (pad z) k := by
  rw [reserve, q_smul, q_sum]
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ s, (q (pair J P) (z ∘ plus s) +
          q (pair J P) (z ∘ minus s)) / 2 :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum fun s _ => q_block_le s J hP (h s) z) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ((∑ k : ZMod m, power (pad z) k * response (pair J P) (positions n m) k) / 2) := by
      rw [← Finset.sum_div]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (full_shifts hm (pair_psd J hP) z) (by positivity)) (by positivity)
    _ = _ := by
      rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have hm' : (m : ℝ) ≠ 0 := NeZero.ne _
      unfold weight
      rw [div_eq_mul_inv (m : ℝ)]
      field_simp

end Cyclic

section Standard

variable [NeZero n]

/-- The squared quantity Pᵣ(z) from the paper, with unitary Fourier transform
on 8n = 4N points. -/
def topEnergy (r : ℕ) (z : Site n → ℝ) := largest r (power (m := 8 * n) (pad z))

theorem reserve_weighted_eight (J : Mat (Core n)) {P : Mat (Core n)}
    (hP : P.PosSemidef) {Q : Fin n → Mat (Core n)} (h : ∀ s, (P - Q s).PosSemidef)
    (z : Site n → ℝ) :
    q (reserve J Q) z ≤ 8 *
      ∑ k : ZMod (8*n), weight J P (positions n (8*n)) k * power (pad z) k := by
  have h8 : (((8 * n : ℕ) : ℝ) / n) = 8 := by
    have hn : (n : ℝ) ≠ 0 := NeZero.ne _
    push_cast
    field_simp
  have hh := reserve_weighted (m := 8*n) (by omega) J hP h z
  rw [h8] at hh
  exact hh

theorem common_weights {J P : Mat (Core n)} (hJ : Jᵀ * J = 1)
    (hP : P.PosSemidef) (hP' : (1 - P).PosSemidef) :
    ∃ w : ZMod (8*n) → ℝ, (∀ k, 0 ≤ w k ∧ w k ≤ 1/4) ∧
      (∑ k, w k) = trace P ∧
      ∀ Q : Fin n → Mat (Core n), (∀ s, (P - Q s).PosSemidef) →
        ∀ z, q (reserve J Q) z ≤ 8 * ∑ k, w k * power (pad z) k := by
  refine ⟨weight J P (positions n (8*n)), fun k => ⟨weight_nonneg J hP _ _, ?_⟩,
    sum_weight hJ P (positions_inj (by omega)), fun _ h => reserve_weighted_eight J hP h⟩
  refine (weight_le hJ hP' _ k).trans ?_
  rw [Fintype.card_fin]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  push_cast
  exact le_of_eq (by field_simp; ring)

/-- One and the same reserve obeys the Fourier tests for all z. -/
theorem reserve_fourier {J P : Mat (Core n)} (hJ : Jᵀ * J = 1)
    (hP : P.PosSemidef) (hP' : (1 - P).PosSemidef)
    {Q : Fin n → Mat (Core n)} (h : ∀ s, (P - Q s).PosSemidef)
    (hr : 0 < r) (hr' : r ≤ 8*n) (htr : trace P ≤ (r : ℝ)) (z : Site n → ℝ) :
    q (reserve J Q) z ≤ 8 * topEnergy r z := by
  obtain ⟨w, hw, hw', hbound⟩ := common_weights hJ hP hP'
  refine (hbound Q h z).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact weighted_le_largest _ w (power_nonneg _) (fun k => (hw k).1)
    (fun k => (hw k).2.trans (by norm_num)) hr (by rwa [ZMod.card]) (hw'.le.trans htr)

end Standard
end Opposed

import PlaneGeometry

/-!
# Counting the truncated support on a finite union of parallel planes

Section 5 of *Eventually constant representation counts for positive linear forms*.
One index per translate and the two bounded valuation coordinates suffice.
Points on overlapping translates are assigned a single label.

Research directed by Sepehr Karimi. Mathematical development, formalization and
drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Truncation
open Module Filter
noncomputable section

variable {S : Finset ℕ} {W : Submodule ℚ (S → ℚ)} {d : ℕ}
variable {t : Fin d → S → ℚ} {f : ℕ → ℝ}

theorem tag_translates (ht : ∀ a, f a ≠ 0 → ∃ j, valVec S a - t j ∈ W) :
    ∃ tag : ℕ → ℕ, (∀ a, f a ≠ 0 → tag a < d) ∧
      ∀ a b, f a ≠ 0 → f b ≠ 0 → tag a = tag b → valVec S a - valVec S b ∈ W := by
  classical
  let tag := fun a => if h : f a ≠ 0 then (ht a h).choose.val else 0
  refine ⟨tag, fun a ha => ?_, ?_⟩
  · simpa only [tag, dif_pos ha] using (ht a ha).choose.isLt
  · intro a b ha hb he
    have he' : (ht a ha).choose = (ht b hb).choose :=
      Fin.ext (by simpa only [tag, dif_pos ha, dif_pos hb] using he)
    apply same_translate (ht a ha).choose_spec
    rw [he']
    exact (ht b hb).choose_spec

/-- Every prime valuation in the window is at most this integer. -/
def box (u : ℝ) := ⌊2 / Real.log 2 * u⌋₊

theorem val_le_box {u : ℝ} {a p : ℕ} (hp : p.Prime) (ha : a ∈ window f u) :
    a.factorization p ≤ box u := by
  obtain ⟨⟨ha0, hu⟩, _⟩ := mem_window.mp ha
  have hpow : 2 ^ a.factorization p ≤ a :=
    (Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd ha0 (Nat.ordProj_dvd a p))
  have hc : (2 : ℝ) ^ a.factorization p ≤ Real.exp (2 * u) := by
    refine le_trans ?_ (Nat.floor_le (Real.exp_pos _).le)
    exact_mod_cast hpow.trans hu
  have h := Real.log_le_log (by positivity) hc
  rw [Real.log_pow, Real.log_exp] at h
  apply Nat.le_floor
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr h

theorem box_le {u : ℝ} (hu : 0 ≤ u) : (box u : ℝ) ≤ 2 / Real.log 2 * u := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact Nat.floor_le (by positivity)

/-- An exact finite bound, including the case of an empty union. -/
theorem window_card_nat (hP : ∀ p ∈ S, Nat.Prime p) (hW : finrank ℚ W = 2)
    (hs : ∀ a, f a ≠ 0 → a ∈ Nat.factoredNumbers S)
    (ht : ∀ a, f a ≠ 0 → ∃ j, valVec S a - t j ∈ W) (u : ℝ) :
    (window f u).card ≤ d * (box u + 1)^2 := by
  obtain ⟨P⟩ := plane_axes hW
  obtain ⟨tag, htag, hsame⟩ := tag_translates ht
  let F := fun a : ℕ => (tag a, a.factorization P.p.val, a.factorization P.q.val)
  let I := Finset.range (box u + 1)
  let J := Finset.range d ×ˢ I ×ˢ I
  have hmaps : Set.MapsTo F ↑(window f u) ↑J := by
    intro a ha
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (htag a (mem_window.mp ha).2),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        (val_le_box (hP _ P.p.property) ha)), Finset.mem_range.mpr (Nat.lt_succ_of_le
        (val_le_box (hP _ P.q.property) ha))⟩⟩
  have hinj : Set.InjOn F ↑(window f u) := by
    intro a ha b hb he
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    have fa := (mem_window.mp ha).2
    have fb := (mem_window.mp hb).2
    exact P.inject (hs a fa) (hs b fb) (hsame a b fa fb he₁)
      (Prod.mk.inj he₂).1 (Prod.mk.inj he₂).2
  simpa only [J, I, Finset.card_product, Finset.card_range, sq] using
    Finset.card_le_card_of_injOn F hmaps hinj

/-- Uniform O(T²) form for any sequence tending to infinity. -/
theorem plane_window_card (hP : ∀ p ∈ S, Nat.Prime p) (hW : finrank ℚ W = 2)
    (hs : ∀ a, f a ≠ 0 → a ∈ Nat.factoredNumbers S)
    (ht : ∀ a, f a ≠ 0 → ∃ j, valVec S a - t j ∈ W)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    ∀ᶠ i in atTop, ((window f (T i)).card : ℝ) ≤
      d * (2 / Real.log 2 + 1)^2 * (T i)^2 := by
  filter_upwards [hT.eventually (eventually_ge_atTop 1)] with i hi
  have hc : ((window f (T i)).card : ℝ) ≤ (d:ℝ) * ((box (T i) : ℝ) + 1)^2 := by
    exact_mod_cast window_card_nat hP hW hs ht (T i)
  refine hc.trans ?_
  rw [mul_assoc, ← mul_pow, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add (box_le (by linarith)) hi) 2) (by positivity)

end
end PositiveForms.Frequency.Truncation

import Frequency

/-!
# Collision count for two sparse lists

A direct count replaces the fourth-moment estimate for individual lists
and the subsequent Cauchy–Schwarz inequality in the paper.

Sepehr Karimi directed this research. OpenAI Codex (GPT-6.3 Astra)
developed the argument and wrote this Lean verification.
-/

namespace PositiveForms.Frequency

variable {p x y L : ℕ} {I J : Finset ℕ} {f g : ℕ → ℕ} {e : ℤ}

/-- A gap between consecutive scales of more than two is sufficient. -/
def Spaced (I : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → 2 * f i < f j

theorem Geometric.spaced (hf : Geometric p x y L I f) (hp : p.Prime)
    (hxy : 2*y < x) (hy : 0 < y) : Spaced I f := by
  intro i hi j hj hij
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have hd : 0 < d := by omega
  have hfpos : 0 < f i := by
    by_contra hg
    exact (hp.coprime_iff_not_dvd.mp (hf.unitAt i hi))
      (by rw [show f i = 0 by omega]; exact dvd_zero _)
  have hz := hf.gap (show y < x by omega) hy hi hj
  have hpow : 2 * y^d < x^d := by
    calc
      2 * y^d ≤ 2^d * y^d := Nat.mul_le_mul_right _ (Nat.le_self_pow hd.ne' _)
      _ = (2*y)^d := (mul_pow ..).symm
      _ < _ := Nat.pow_lt_pow_left hxy hd.ne'
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (y^d))
  rw [← hz, mul_comm 2 (f i), mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hpow hfpos

theorem Spaced.injective (hf : Spaced I f) {i k : ℕ} (hi : i ∈ I) (hk : k ∈ I)
    (he : f i = f k) : i = k := by
  rcases lt_trichotomy i k with h|h|h
  · have := hf i hi k hk h
    omega
  · exact h
  · have := hf k hk i hi h
    omega

theorem Spaced.positive_difference (hf : Spaced I f) {i k i' k' : ℕ}
    (hi : i ∈ I) (hk : k ∈ I) (hi' : i' ∈ I) (hk' : k' ∈ I)
    (hpos : f k < f i) (he : (f i : ℤ) - f k = f i' - (f k' : ℤ)) :
    i = i' ∧ k = k' := by
  have hki : k < i := by
    rcases lt_trichotomy k i with h|h|h
    · exact h
    · subst k
      omega
    · have := hf i hi k hk h
      omega
  have hki' : k' < i' := by
    rcases lt_trichotomy k' i' with h|h|h
    · exact h
    · subst k'
      omega
    · have := hf i' hi' k' hk' h
      omega
  have := hf k hk i hi hki
  have := hf k' hk' i' hi' hki'
  have heq : i = i' := by
    rcases lt_trichotomy i i' with h|h|h
    · have := hf i hi i' hi' h
      omega
    · exact h
    · have := hf i' hi' i hi h
      omega
  exact ⟨heq, hf.injective hk hk' (by subst i'; omega)⟩

theorem Spaced.difference (hf : Spaced I f) {i k i' k' : ℕ}
    (hi : i ∈ I) (hk : k ∈ I) (hi' : i' ∈ I) (hk' : k' ∈ I)
    (hne : i ≠ k) (he : (f i : ℤ) - f k = f i' - (f k' : ℤ)) :
    i = i' ∧ k = k' := by
  have ht := mt (hf.injective hi hk) hne
  rcases lt_or_gt_of_ne ht with h|h
  · exact (hf.positive_difference hk hi hk' hi' h (by omega)).symm
  · exact hf.positive_difference hi hk hi' hk' h he

def equalPairs (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℤ) :=
  (S ×ˢ S).filter fun t => w t.1 = w t.2

/-- A collision on two pairs with equal first indices is diagonal.
All other collisions are specified by the two second indices. -/
theorem collision_bound (hf : Spaced I f) (hg : Spaced J g) (he : e ≠ 0)
    {S : Finset (ℕ × ℕ)} (hs : S ⊆ I ×ˢ J) :
    (equalPairs S (frequency f g e)).card ≤ I.card * J.card + J.card * J.card := by
  let E := equalPairs S (frequency f g e)
  let d := fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.1.1 = t.2.1
  have mem {t : (ℕ × ℕ) × (ℕ × ℕ)} (ht : t ∈ E) :
      (t.1.1 ∈ I ∧ t.1.2 ∈ J) ∧ (t.2.1 ∈ I ∧ t.2.2 ∈ J) ∧
      frequency f g e t.1 = frequency f g e t.2 := by
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp ht
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp h
    exact ⟨Finset.mem_product.mp (hs h₁), Finset.mem_product.mp (hs h₂), h'⟩
  have diag {t : (ℕ × ℕ) × (ℕ × ℕ)} (ht : t ∈ E) (hd : d t) : t.1 = t.2 := by
    obtain ⟨h,h',h''⟩ := mem ht
    apply Prod.ext hd
    apply hg.injective h.2 h'.2
    unfold frequency at h''
    change t.1.1 = t.2.1 at hd
    rw [hd] at h''
    have hv := mul_left_cancel₀ he (sub_right_inj.mp h'')
    exact_mod_cast hv
  have h₁ : (E.filter d).card ≤ (I ×ˢ J).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro t ht
      exact Finset.mem_product.mpr (mem (Finset.mem_filter.mp ht).1).1
    · intro t ht u hu htu
      have ht' := diag (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2
      have hu' := diag (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
      exact Prod.ext htu (ht'.symm.trans (htu.trans hu'))
  have h₂ : (E.filter (fun t => ¬d t)).card ≤ (J ×ˢ J).card := by
    refine Finset.card_le_card_of_injOn (fun t => (t.1.2,t.2.2)) ?_ ?_
    · intro t ht
      have hv := mem (Finset.mem_filter.mp ht).1
      exact Finset.mem_product.mpr ⟨hv.1.2,hv.2.1.2⟩
    · intro t ht u hu htu
      obtain ⟨h,h',h''⟩ := mem (Finset.mem_filter.mp ht).1
      obtain ⟨k,k',k''⟩ := mem (Finset.mem_filter.mp hu).1
      change (t.1.2,t.2.2) = (u.1.2,u.2.2) at htu
      obtain ⟨hleft,hright⟩ := Prod.mk.inj htu
      have hne : t.1.1 ≠ t.2.1 := (Finset.mem_filter.mp ht).2
      unfold frequency at h'' k''
      rw [hleft, hright] at h''
      have hr := hf.difference h.1 h'.1 k.1 k'.1 hne (by omega)
      exact Prod.ext (Prod.ext hr.1 hleft) (Prod.ext hr.2 hright)
  have h := Nat.add_le_add h₁ h₂
  rw [Finset.card_filter_add_card_filter_not, Finset.card_product, Finset.card_product] at h
  exact h

end PositiveForms.Frequency

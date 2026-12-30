import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Prod

/-!
# Filtering pairs of geometric frequencies

This file verifies a finite step of Section 5 of *Eventually constant
representation counts for positive linear forms*. It treats two sparse
geometric lists with the same ratio x/y > 1, allowing a separate leading
coefficient per list. Signs are absorbed in the integer multiplier e.

Sepehr Karimi directed the research. OpenAI Codex (GPT-6.3 Astra) developed
the mathematical argument and wrote the formalization.
-/

namespace PositiveForms.Frequency

/-- A fixed cost for the ratio x/y and prime p, independent of the lists. -/
def liftCost (p x y : ℕ) : ℕ :=
  if p = 2 then padicValNat 2 (x+y) + padicValNat 2 (x-y)
  else padicValNat p (x^p.totient - y^p.totient)

variable {p x y B L : ℕ}

theorem length_cost (hp : p.Prime) {d : ℕ} (hd : 0 < d) (hl : d ≤ L) :
    padicValNat p d ≤ Nat.log p L := by
  have : Fact p.Prime := ⟨hp⟩
  exact Nat.le_log_of_pow_le hp.one_lt
    ((Nat.le_of_dvd hd pow_padicValNat_dvd).trans hl)

/-- If the two powers coincide modulo p^B, B is bounded by a fixed
ratio-dependent cost and the integer logarithm of twice the exponent. -/
theorem congruence_cost (hp : p.Prime) (hxy : y < x)
    (hx : p.Coprime x) (hy : p.Coprime y)
    {d : ℕ} (hd : 0 < d) (hl : d ≤ L) (he : x^d ≡ y^d [MOD p^B]) :
    B ≤ liftCost p x y + Nat.log p (2 * L) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : y^p.totient ≡ x^p.totient [MOD p] :=
    (Nat.ModEq.pow_totient hy.symm).trans (Nat.ModEq.pow_totient hx.symm).symm
  have hn : p.totient ≠ 0 := (Nat.totient_pos.mpr hp.pos).ne'
  have hgt := Nat.pow_lt_pow_left hxy hn
  have hdiv := (Nat.modEq_iff_dvd' hgt.le).mp hmod
  by_cases h2 : p = 2
  · subst p
    have hdiv' : 2 ∣ x - y := by
      have hphi : Nat.totient 2 = 1 := by decide
      simpa only [hphi, pow_one] using hdiv
    have hsmall : y^(2*d) < x^(2*d) := Nat.pow_lt_pow_left hxy (by omega)
    have hsq : y^(2*d) ≡ x^(2*d) [MOD 2^B] := by
      rw [mul_comm, pow_mul, pow_mul]
      exact he.symm.pow 2
    have hv := (padicValNat_dvd_iff_le (p := 2) (Nat.sub_ne_zero_of_lt hsmall)).mp
      ((Nat.modEq_iff_dvd' hsmall.le).mp hsq)
    have heven : Even (2*d) := ⟨d, by omega⟩
    have hz := padicValNat.pow_two_sub_pow hxy hdiv' (hp.coprime_iff_not_dvd.mp hx)
      (by omega : 2*d ≠ 0) heven
    have ht := length_cost hp (by omega : 0 < 2*d) (by omega : 2*d ≤ 2*L)
    rw [liftCost, if_pos rfl]
    omega
  · have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h2)
    have hlarge : (y^p.totient)^d < (x^p.totient)^d := Nat.pow_lt_pow_left hgt hd.ne'
    have hraise : (y^p.totient)^d ≡ (x^p.totient)^d [MOD p^B] := by
      rw [← pow_mul, ← pow_mul, mul_comm, pow_mul, pow_mul]
      exact he.symm.pow _
    have hv := (padicValNat_dvd_iff_le (p := p) (Nat.sub_ne_zero_of_lt hlarge)).mp
      ((Nat.modEq_iff_dvd' hlarge.le).mp hraise)
    rw [padicValNat.pow_sub_pow ho hgt hdiv
      (hp.coprime_iff_not_dvd.mp (hx.pow_right _)) hd.ne'] at hv
    rw [liftCost, if_neg h2]
    exact hv.trans (Nat.add_le_add_left (length_cost hp hd (show d ≤ 2*L by omega)) _)

theorem oriented (hp : p.Prime) (hxy : y < x) (hx : p.Coprime x) (hy : p.Coprime y)
    (hB : liftCost p x y + Nat.log p (2*L) < B)
    {i j : ℕ} (hij : i < j) (hl : j ≤ L)
    (he : x^i*y^j ≡ x^j*y^i [MOD p^B]) : False := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have hmul : x^i * y^i * y^d ≡ x^i * y^i * x^d [MOD p^B] := by
    rw [pow_add, pow_add] at he
    simpa only [mul_assoc, mul_comm, mul_left_comm] using he
  have hc := (hx.pow B i).mul_right (hy.pow B i)
  have he' := (Nat.ModEq.cancel_left_of_coprime hc hmul).symm
  exact (Nat.not_le.mpr hB) (congruence_cost hp hxy hx hy (by omega : 0 < d)
    (by omega : d ≤ L) he')

/-- Distinct powers in the specified exponent window remain distinct
after reduction. Both the numerator and denominator are prime to p. -/
theorem power_unique (hp : p.Prime) (hxy : y < x) (hx : p.Coprime x) (hy : p.Coprime y)
    (hB : liftCost p x y + Nat.log p (2*L) < B)
    {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L)
    (he : x^i*y^j ≡ x^j*y^i [MOD p^B]) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (oriented hp hxy hx hy hB h hj he).elim
  · exact h
  · exact (oriented hp hxy hx hy hB h hi he.symm).elim

/-- A sparse geometric list on exponents in [0,L]. The relation in
`scale` is the cleared version of f(i) = A * (x/y)^i. An arbitrary
subset of the exponents may occur. -/
structure Geometric (p x y L : ℕ) (I : Finset ℕ) (f : ℕ → ℕ) : Prop where
  bound : ∀ i ∈ I, i ≤ L
  unitAt : ∀ i ∈ I, p.Coprime (f i)
  scale : ∀ i ∈ I, ∀ j ∈ I, f i * x^j * y^i = f j * x^i * y^j

variable {I J : Finset ℕ} {f g : ℕ → ℕ} {e : ℤ}

/-- All surviving pairs lie on a common diagonal in exponent coordinates. -/
theorem same_difference (hp : p.Prime) (hxy : y < x) (hx : p.Coprime x) (hy : p.Coprime y)
    (hB : liftCost p x y + Nat.log p (2*(2*L)) < B)
    (hf : Geometric p x y L I f) (hg : Geometric p x y L J g)
    {i j k l : ℕ} (hi : i ∈ I) (hj : j ∈ J) (hk : k ∈ I) (hl : l ∈ J)
    (hij : (f i : ℤ) ≡ e * g j [ZMOD ↑(p^B : ℕ)])
    (hkl : (f k : ℤ) ≡ e * g l [ZMOD ↑(p^B : ℕ)]) : i + l = k + j := by
  have hpairs : f i * g l ≡ f k * g j [MOD p^B] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact (hij.mul_right (g l)).trans
      ((show e * (g j : ℤ) * g l = e * g l * g j by ring) ▸ (hkl.mul_right (g j)).symm)
  have hs : f i * g l * (x^(k+j) * y^(i+l)) = f k * g j * (x^(i+l)*y^(k+j)) := by
    have h := congrArg₂ (· * ·) (hf.scale i hi k hk) (hg.scale l hl j hj)
    simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using h
  have hc := ((hf.unitAt k hk).mul_right (hg.unitAt j hj)).pow_left B
  have he := hpairs.mul_right (x^(k+j) * y^(i+l))
  rw [hs] at he
  apply power_unique hp hxy hx hy hB
  · simpa [two_mul] using Nat.add_le_add (hf.bound i hi) (hg.bound l hl)
  · simpa [two_mul] using Nat.add_le_add (hf.bound k hk) (hg.bound j hj)
  · exact Nat.ModEq.cancel_left_of_coprime hc he

/-- Cancelling the lower powers gives the relation across a positive gap. -/
theorem Geometric.gap (hf : Geometric p x y L I f) (hxy : y < x) (hy : 0 < y)
    {i d : ℕ} (hi : i ∈ I) (hd : i+d ∈ I) :
    f i * x^d = f (i+d) * y^d := by
  have h := hf.scale i hi (i+d) hd
  have hpos := Nat.mul_pos (pow_pos (hy.trans hxy) i) (pow_pos hy i)
  apply Nat.eq_of_mul_eq_mul_left hpos
  simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using h

def frequency (f g : ℕ → ℕ) (e : ℤ) (u : ℕ × ℕ) : ℤ := f u.1 - e * g u.2

theorem frequency_step (hf : Geometric p x y L I f) (hg : Geometric p x y L J g)
    (hxy : y < x) (hy : 0 < y) {i j d : ℕ}
    (hi : i ∈ I) (hj : j ∈ J) (hi' : i+d ∈ I) (hj' : j+d ∈ J)
    (hne : frequency f g e (i,j) ≠ 0)
    (he : frequency f g e (i,j) = frequency f g e (i+d,j+d)) : d = 0 := by
  by_contra hd
  have hs : frequency f g e (i,j) * (x:ℤ)^d =
      frequency f g e (i+d,j+d) * (y:ℤ)^d := by
    have h₁ := congrArg (Nat.cast : ℕ → ℤ) (hf.gap hxy hy hi hi')
    have h₂ := congrArg (Nat.cast : ℕ → ℤ) (hg.gap hxy hy hj hj')
    push_cast at h₁ h₂
    simp only [frequency]
    linear_combination h₁ - e * h₂
  rw [← he] at hs
  have ht : (y:ℤ)^d < (x:ℤ)^d := by exact_mod_cast (Nat.pow_lt_pow_left hxy hd)
  exact ht.ne (mul_left_cancel₀ hne hs).symm

/-- Pairs surviving the projection onto the deeper field. The constant
term, corresponding to zero frequency, is first removed. -/
def survives (p B : ℕ) (I J : Finset ℕ) (f g : ℕ → ℕ) (e : ℤ) : Finset (ℕ × ℕ) :=
  (I ×ˢ J).filter fun u => (f u.1 : ℤ) ≡ e * g u.2 [ZMOD ↑(p^B : ℕ)] ∧
    frequency f g e u ≠ 0

theorem survivor_properties (hp : p.Prime) (hxy : y < x) (hy0 : 0 < y)
    (hx : p.Coprime x) (hy : p.Coprime y)
    (hB : liftCost p x y + Nat.log p (2*(2*L)) < B)
    (hf : Geometric p x y L I f) (hg : Geometric p x y L J g) (e : ℤ) :
    (survives p B I J f g e).card ≤ L+1 ∧
    Set.InjOn (frequency f g e) (survives p B I J f g e : Set (ℕ × ℕ)) := by
  constructor
  · have hb : I.card ≤ L+1 := by
      rw [← Finset.card_range (L+1)]
      apply Finset.card_le_card
      exact fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hf.bound i hi))
    refine (Finset.card_le_card_of_injOn Prod.fst ?_ ?_).trans hb
    · intro u hu
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).1
    · rintro ⟨i,j⟩ hs ⟨k,l⟩ ht he
      simp only [Finset.mem_coe, survives, Finset.mem_filter, Finset.mem_product] at hs ht
      have hd := same_difference hp hxy hx hy hB hf hg hs.1.1 hs.1.2 ht.1.1 ht.1.2 hs.2.1 ht.2.1
      change i + l = k + j at hd
      change i = k at he
      exact Prod.ext he (show j = l by omega)
  · rintro ⟨i,j⟩ hs ⟨k,l⟩ ht he
    simp only [Finset.mem_coe, survives, Finset.mem_filter, Finset.mem_product] at hs ht
    have hd := same_difference hp hxy hx hy hB hf hg hs.1.1 hs.1.2 ht.1.1 ht.1.2 hs.2.1 ht.2.1
    change i + l = k + j at hd
    rcases le_total i k with h|h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      have hlj : l = j+d := by omega
      subst l
      have hd0 := frequency_step hf hg hxy hy0 hs.1.1 hs.1.2 ht.1.1 ht.1.2 hs.2.2 he
      simp [hd0]
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      have hjl : j = l+d := by omega
      subst j
      have hd0 := frequency_step hf hg hxy hy0 ht.1.1 ht.1.2 hs.1.1 hs.1.2 ht.2.2 he.symm
      simp [hd0]

end PositiveForms.Frequency


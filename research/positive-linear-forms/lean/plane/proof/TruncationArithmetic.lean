import TruncationDefs
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Grouping logarithmic multiples by the smooth part

For each multiplier m we extract its part on the finite set S of primes.
Applying this multiplicative operation to m*n recovers n within a single
fibre, since n is S-smooth. Two multipliers in that fibre differ by a
multiple of the common smooth part. The spacing alone gives the required
reciprocal-square sum, even for a sparse selection of multipliers.

Research directed by Sepehr Karimi. Mathematical development, formalization and
drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Truncation
noncomputable section

def smoothPart (S : Finset ℕ) (m : ℕ) : ℕ :=
  (m.primeFactorsList.filter (· ∈ S)).prod

variable {S N I : Finset ℕ} {m n b K : ℕ}

theorem smoothPart_mem (S : Finset ℕ) (m : ℕ) :
    smoothPart S m ∈ Nat.factoredNumbers S :=
  Nat.prod_mem_factoredNumbers S m

theorem smoothPart_dvd (S : Finset ℕ) (hm : 0 < m) : smoothPart S m ∣ m := by
  have h := (List.filter_append_perm (· ∈ S) m.primeFactorsList).prod_eq
  rw [List.prod_append, Nat.prod_primeFactorsList hm.ne'] at h
  exact ⟨_, h.symm⟩

theorem smoothPart_mul_of_factored (hm : 0 < m) (hn : n ∈ Nat.factoredNumbers S) :
    smoothPart S (m*n) = smoothPart S m * n := by
  have h := (List.Perm.filter (· ∈ S) (Nat.perm_primeFactorsList_mul hm.ne' hn.1)).prod_eq
  have h' : (n.primeFactorsList.filter (· ∈ S)) = n.primeFactorsList :=
    List.filter_eq_self.mpr (fun p hp => decide_eq_true (hn.2 p hp))
  rw [List.filter_append, List.prod_append, h', Nat.prod_primeFactorsList hn.1] at h
  exact h

/-- The positive frequencies in one fibre are all distinct. -/
theorem fibre_injective (hn : ∀ n ∈ N, n ∈ Nat.factoredNumbers S)
    (hm : ∀ m ∈ I, 0 < m) (hf : ∀ m ∈ I, smoothPart S m = b) :
    Set.InjOn (fun a : ℕ × ℕ => (↑(a.2*a.1 : ℕ) : ℤ)) ↑(N ×ˢ I) := by
  rintro ⟨n,m⟩ hx ⟨n',m'⟩ hy h
  obtain ⟨hn₁,hm₁⟩ := Finset.mem_product.mp hx
  obtain ⟨hn₂,hm₂⟩ := Finset.mem_product.mp hy
  have he : m*n = m'*n' := Nat.cast_injective (R := ℤ) h
  have h' := congrArg (smoothPart S) he
  rw [smoothPart_mul_of_factored (hm _ hm₁) (hn _ hn₁),
    smoothPart_mul_of_factored (hm _ hm₂) (hn _ hn₂), hf _ hm₁, hf _ hm₂] at h'
  have hb : 0 < b := (hf _ hm₁) ▸ Nat.pos_of_ne_zero (smoothPart_mem S m).1
  have hn' : n = n' := Nat.mul_left_cancel hb h'
  subst n'
  exact Prod.ext rfl (Nat.mul_right_cancel (Nat.pos_of_ne_zero (hn _ hn₁).1) he)

theorem reciprocal_step {x d : ℝ} (hd : 0 < d) (hx : d ≤ x) :
    1 / x^2 + 2 / (d * (x+d)) ≤ 2 / (d*x) := by
  have hx' := hd.trans_le hx
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hx hd.le]

/-- A finite reciprocal-square tail for any set of multiples of b. -/
theorem reciprocal_tail (hb : 0 < b) (hK : 0 < K)
    (hm : ∀ m ∈ I, K ≤ m ∧ b ∣ m) :
    ∑ m ∈ I, 1 / (m:ℝ)^2 ≤ 2 / ((b:ℝ)*K) := by
  induction I using Finset.induction_on_min generalizing K with
  | empty =>
    rw [Finset.sum_empty]
    positivity
  | insert m I hlt ih =>
    have hnot : m ∉ I := fun h => (hlt m h).false
    obtain ⟨hkm, hbm⟩ := hm m (Finset.mem_insert_self _ _)
    have hp := hK.trans_le hkm
    have hstep : ∀ x ∈ I, m+b ≤ x ∧ b ∣ x := by
      intro x hx
      have hbx := (hm x (Finset.mem_insert_of_mem hx)).2
      have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt (hlt x hx)) (Nat.dvd_sub hbx hbm)
      exact ⟨by omega, hbx⟩
    have ht := ih (by omega : 0 < m+b) hstep
    rw [Nat.cast_add] at ht
    rw [Finset.sum_insert hnot]
    refine (add_le_add le_rfl ht).trans ?_
    refine (reciprocal_step (x := m) (d := b) (by positivity)
      (by exact_mod_cast Nat.le_of_dvd hp hbm)).trans ?_
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkm) (by positivity)

/-- An explicit factor depending only on the finite prime set. -/
def smoothCost (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S with p.Prime, (1 - (Real.sqrt p)⁻¹)⁻¹

theorem hasSum_smooth (S : Finset ℕ) :
    HasSum ((Nat.factoredNumbers S).indicator (fun b : ℕ => (Real.sqrt b)⁻¹))
      (smoothCost S) := by
  let w : ℕ →* ℝ :=
    { toFun := fun b => (Real.sqrt b)⁻¹
      map_one' := by simp
      map_mul' := by
        intro b c
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg b), mul_inv] }
  have hw : ∀ {p : ℕ}, p.Prime → ‖w p‖ < 1 := by
    intro p hp
    change ‖(Real.sqrt p)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt p)⁻¹)]
    apply inv_lt_one_of_one_lt₀
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1)
      (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  apply hasSum_subtype_iff_indicator.mp
  exact (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hw S).2

theorem smooth_sum_le (hi : ∀ b ∈ I, b ∈ Nat.factoredNumbers S) :
    ∑ b ∈ I, (Real.sqrt b)⁻¹ ≤ smoothCost S := by
  have h := hasSum_smooth S
  have hn := h.summable.sum_le_tsum I (fun b _ =>
    Set.indicator_nonneg (fun a _ => by positivity) b)
  rw [h.tsum_eq] at hn
  refine le_trans (le_of_eq ?_) hn
  exact Finset.sum_congr rfl fun b hb => (Set.indicator_of_mem (hi b hb) (fun a : ℕ => (Real.sqrt a)⁻¹)).symm

theorem smoothCost_nonneg (S : Finset ℕ) : 0 ≤ smoothCost S := by
  simpa using smooth_sum_le (S := S) (I := ∅) (by simp)

end
end PositiveForms.Frequency.Truncation

import PlaneGeometry
import Mathlib.RingTheory.Localization.Integer

/-!
# A fixed separated rational ratio

Clear the denominators of one vector in the kernel of the filter coordinate.
Its positive and negative parts give two smooth numbers, both prime to p.
Orient their quotient and pass to a power larger than two. We do not need
a primitive lattice generator, because we can split the q-coordinates into
residue classes modulo the resulting step.

Research directed by Sepehr Karimi. Mathematical development, formalization and
drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Truncation
open scoped nonZeroDivisors
noncomputable section

variable {S : Finset ℕ} {W : Submodule ℚ (S → ℚ)}

theorem smooth_pow {a : ℕ} (ha : a ∈ Nat.factoredNumbers S) (j : ℕ) :
    a^j ∈ Nat.factoredNumbers S := by
  exact Nat.mem_factoredNumbers'.mpr fun p hp h =>
    Nat.mem_factoredNumbers'.mp ha p hp (hp.dvd_of_dvd_pow h)

theorem valVec_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    valVec S (a*b) = valVec S a + valVec S b := by
  funext r
  simp only [valVec, Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.cast_add, Pi.add_apply]

theorem valVec_pow (a j : ℕ) : valVec S (a^j) = (j : ℚ) • valVec S a := by
  funext r
  simp only [valVec, Nat.factorization_pow, Pi.smul_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.cast_mul]

def encode (e : S → ℕ) : ℕ := ∏ r : S, r.val ^ e r

theorem encode_smooth (hP : ∀ p ∈ S, Nat.Prime p) (e : S → ℕ) :
    encode e ∈ Nat.factoredNumbers S := by
  apply Nat.mem_factoredNumbers'.mpr
  intro p hp hd
  obtain ⟨q, _, hq⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hp (hP _ q.property)).mp (hp.dvd_of_dvd_pow hq)
  exact he.symm ▸ q.property

theorem encode_val (hP : ∀ p ∈ S, Nat.Prime p) (e : S → ℕ) (r : S) :
    (encode e).factorization r.val = e r := by
  unfold encode
  rw [Nat.factorization_prod_apply (fun x _ => pow_ne_zero _ (hP _ x.property).ne_zero)]
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r), Nat.factorization_pow_self
    (hP _ r.property)]
  intro s _ hne
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have he := (Nat.prime_dvd_prime_iff_eq (hP _ r.property) (hP _ s.property)).mp
    ((hP _ r.property).dvd_of_dvd_pow hd)
  exact hne (Subtype.ext he.symm)

theorem encode_unit (hP : ∀ p ∈ S, Nat.Prime p) {e : S → ℕ} {r : S} (he : e r = 0) :
    r.val.Coprime (encode e) := by
  have hp := hP _ r.property
  rw [hp.coprime_iff_not_dvd, hp.dvd_iff_one_le_factorization (encode_smooth hP e).1,
    encode_val hP, he]
  omega

theorem clear_direction (g : S → ℚ) :
    ∃ (c : ℚ) (a : S → ℤ), c ≠ 0 ∧ ∀ r, (a r : ℚ) = c * g r := by
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ g
  have hc0 : c.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.property
  change ∀ r, ∃ x : ℤ, algebraMap ℤ ℚ x = c.val • g r at hc
  choose a ha using hc
  refine ⟨c.val, a, by exact_mod_cast hc0, fun r => ?_⟩
  simpa only [eq_intCast, zsmul_eq_mul] using ha r

theorem PlaneAxes.orient (P : PlaneAxes W) (hP : ∀ p ∈ S, Nat.Prime p) :
    ∃ a b : ℕ, a ∈ Nat.factoredNumbers S ∧ b ∈ Nat.factoredNumbers S ∧
      P.p.val.Coprime a ∧ P.p.val.Coprime b ∧ b < a ∧ valVec S a - valVec S b ∈ W := by
  obtain ⟨c, w, hc, hw⟩ := clear_direction P.direction
  let e := fun r => (w r).toNat
  let l := fun r => (-w r).toNat
  have hw0 : w P.p = 0 := by
    have := hw P.p
    rw [P.flat, mul_zero] at this
    exact_mod_cast this
  have he := encode_unit (r := P.p) (e := e) hP (by simp [e, hw0])
  have hl := encode_unit (r := P.p) (e := l) hP (by simp [l, hw0])
  have ve : valVec S (encode e) - valVec S (encode l) = c • P.direction := by
    funext r
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hw, valVec, valVec, encode_val hP,
      encode_val hP]
    exact_mod_cast Int.toNat_sub_toNat_neg (w r)
  have hmem : valVec S (encode e) - valVec S (encode l) ∈ W := ve ▸ W.smul_mem c P.member
  have hne : encode e ≠ encode l := by
    intro heq
    have h := congrFun ve P.q
    rw [heq, sub_self, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h
    exact mul_ne_zero hc P.varies h.symm
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_, _, encode_smooth hP l, encode_smooth hP e, hl, he, h,
      by simpa only [neg_sub] using W.neg_mem hmem⟩
  · exact ⟨_, _, encode_smooth hP e, encode_smooth hP l, he, hl, h, hmem⟩

/-- The q-step is nonzero and may point either way. -/
structure PlaneRatio (P : PlaneAxes W) where
  x : ℕ
  y : ℕ
  smoothX : x ∈ Nat.factoredNumbers S
  smoothY : y ∈ Nat.factoredNumbers S
  unitX : P.p.val.Coprime x
  unitY : P.p.val.Coprime y
  spaced : 2*y < x
  along : valVec S x - valVec S y ∈ W
  diff : x.factorization P.q.val ≠ y.factorization P.q.val

theorem PlaneAxes.ratio (P : PlaneAxes W) (hP : ∀ p ∈ S, Nat.Prime p) :
    Nonempty (PlaneRatio P) := by
  obtain ⟨a, b, ha, hb, hpa, hpb, hba, hmem⟩ := P.orient hP
  have hb0 : (0 : ℚ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb.1
  have hab : (1 : ℚ) < a / (b : ℚ) := (one_lt_div hb0).mpr (by exact_mod_cast hba)
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (2 : ℚ) hab
  rw [div_pow, lt_div_iff₀ (pow_pos hb0 r)] at hr
  have he : 2*b^r < a^r := by exact_mod_cast hr
  have he' : valVec S (a^r) - valVec S (b^r) ∈ W := by
    rw [valVec_pow, valVec_pow, ← smul_sub]
    exact W.smul_mem _ hmem
  refine ⟨⟨_, _, smooth_pow ha r, smooth_pow hb r, hpa.pow_right r, hpb.pow_right r, he, he',
    ?_⟩⟩
  intro hq
  have hp := hP _ P.p.property
  have hv : (a^r).factorization P.p.val = (b^r).factorization P.p.val := by
    rw [Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (hpa.pow_right r)),
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (hpb.pow_right r))]
  have heq := P.inject (smooth_pow ha r) (smooth_pow hb r) he' hv hq
  omega

end
end PositiveForms.Frequency.Truncation

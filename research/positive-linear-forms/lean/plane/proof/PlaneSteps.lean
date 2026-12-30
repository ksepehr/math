import PlaneRatio

/-!
# Splitting a fixed valuation row into geometric lists

The stride is the absolute change in the second coordinate along the chosen
ratio. Increasing list indices follow increasing numerical frequency, even
when this means decreasing q-valuation. Two coordinate identities suffice
for the full multiplicative scaling law.

Research directed by Sepehr Karimi. Mathematical development, formalization and
drafting by OpenAI Codex (GPT-6.3 Astra).
-/

namespace PositiveForms.Frequency.Truncation
noncomputable section

/-- Split a q-valuation into its residue and an oriented list index. -/
def stride (s t : ℕ) := if t < s then s - t else t - s

def position (s t L v : ℕ) :=
  if t < s then v / stride s t else L - v / stride s t

theorem stride_pos {s t : ℕ} (h : s ≠ t) : 0 < stride s t := by
  unfold stride
  split <;> omega

theorem position_le (s t : ℕ) {L a : ℕ} (ha : a ≤ L) : position s t L a ≤ L := by
  unfold position
  split
  · exact (Nat.div_le_self _ _).trans ha
  · exact Nat.sub_le _ _

theorem position_balance {s t L a b : ℕ} (ha : a ≤ L) (hb : b ≤ L)
    (he : a % stride s t = b % stride s t) :
    a + position s t L b * s + position s t L a * t =
      b + position s t L a * s + position s t L b * t := by
  let D := stride s t
  have ea := Nat.mod_add_div a D
  have eb := Nat.mod_add_div b D
  change a % D = b % D at he
  rw [he] at ea
  by_cases h : t < s
  · have ed : D + t = s := by simp [D, stride, h, Nat.sub_add_cancel h.le]
    simp only [position, if_pos h]
    change a + b / D * s + a / D * t = b + a / D * s + b / D * t
    rw [← ed]
    nlinarith only [ea, eb]
  · have ed : D + s = t := by simp [D, stride, h, Nat.sub_add_cancel (le_of_not_gt h)]
    have ua := congrArg (D * ·) (Nat.sub_add_cancel ((Nat.div_le_self a D).trans ha))
    have ub := congrArg (D * ·) (Nat.sub_add_cancel ((Nat.div_le_self b D).trans hb))
    simp only [position, if_neg h]
    change a + (L - b / D) * s + (L - a / D) * t =
      b + (L - a / D) * s + (L - b / D) * t
    rw [← ed]
    nlinarith only [ea, eb, ua, ub]

variable {S : Finset ℕ} {W : Submodule ℚ (S → ℚ)} {P : PlaneAxes W}

namespace PlaneRatio

def width (R : PlaneRatio P) := stride (R.x.factorization P.q.val) (R.y.factorization P.q.val)

def power (R : PlaneRatio P) (L a : ℕ) :=
  position (R.x.factorization P.q.val) (R.y.factorization P.q.val) L (a.factorization P.q.val)

theorem width_pos (R : PlaneRatio P) : 0 < R.width := stride_pos R.diff

theorem power_le (R : PlaneRatio P) {L a : ℕ} (ha : a.factorization P.q.val ≤ L) :
    R.power L a ≤ L := position_le _ _ ha

theorem scaled_vectors (R : PlaneRatio P) {a : ℕ} (ha : a ≠ 0) (i j : ℕ) :
    valVec S (a * R.x^j * R.y^i) =
      valVec S a + (j : ℚ) • valVec S R.x + (i : ℚ) • valVec S R.y := by
  have hx := pow_ne_zero j R.smoothX.1
  rw [valVec_mul (mul_ne_zero ha hx) (pow_ne_zero i R.smoothY.1), valVec_mul ha hx,
    valVec_pow, valVec_pow]

/-- Within one translate, one p-row, and one q-residue class the step is x/y. -/
theorem scale (R : PlaneRatio P) (hp : P.p.val.Prime) {a b L : ℕ}
    (ha : a ∈ Nat.factoredNumbers S) (hb : b ∈ Nat.factoredNumbers S)
    (hw : valVec S a - valVec S b ∈ W) (hk : a.factorization P.p.val = b.factorization P.p.val)
    (haq : a.factorization P.q.val ≤ L) (hbq : b.factorization P.q.val ≤ L)
    (hr : a.factorization P.q.val % R.width = b.factorization P.q.val % R.width) :
    a * R.x^(R.power L b) * R.y^(R.power L a) = b * R.x^(R.power L a) * R.y^(R.power L b) := by
  let i := R.power L a
  let j := R.power L b
  have hq : a.factorization P.q.val + j * R.x.factorization P.q.val + i * R.y.factorization P.q.val =
      b.factorization P.q.val + i * R.x.factorization P.q.val + j * R.y.factorization P.q.val :=
    position_balance haq hbq hr
  apply valVec_inj (Nat.mul_mem_factoredNumbers
    (Nat.mul_mem_factoredNumbers ha (smooth_pow R.smoothX j)) (smooth_pow R.smoothY i))
    (Nat.mul_mem_factoredNumbers
    (Nat.mul_mem_factoredNumbers hb (smooth_pow R.smoothX i)) (smooth_pow R.smoothY j))
  rw [R.scaled_vectors ha.1, R.scaled_vectors hb.1]
  apply sub_eq_zero.mp
  apply P.detects
  · have hm := W.add_mem hw (W.smul_mem ((j:ℚ)-i) R.along)
    convert hm using 1
    funext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have hx := Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp R.unitX)
    have hy := Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp R.unitY)
    simp [valVec, hx, hy, hk]
  · rw [Pi.sub_apply, sub_eq_zero]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, valVec]
    exact_mod_cast hq

end PlaneRatio
end
end PositiveForms.Frequency.Truncation

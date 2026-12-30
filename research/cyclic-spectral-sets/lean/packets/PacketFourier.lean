/-
Cyclic Fuglede, finite Fourier identities for the two-arm obstruction.

Research direction: Sepehr Karimi.
Mathematics, formalization and explanatory text: OpenAI Codex (GPT-6.3 Astra).
-/
import PacketPositive
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
We use actual complex roots of unity. The digit calculation is for arbitrary
radix q > 0. For a prime radix, the new indices at a digit are exactly the
characters of the new exact prime-power order.
-/

noncomputable section

open Finset
open scoped ComplexConjugate

namespace CF.Fourier

def root (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

theorem primitive {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem unit_phase {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.norm_eq_one_of_pow_eq_one hz hn.ne', one_pow, Complex.ofReal_one]

/-- Orthogonality of all powers of two n-th roots. -/
theorem power_kernel {n : ℕ} (hn : 0 < n) {z w : ℂ}
    (hz : z ^ n = 1) (hw : w ^ n = 1) :
    (∑ t ∈ range n, z ^ t * conj (w ^ t)) = if w = z then (n : ℂ) else 0 := by
  simp only [map_pow, ← mul_pow]
  by_cases h : w = z
  · subst w
    simp [unit_phase hn hz]
  · rw [if_neg h]
    have hne : z * conj w ≠ 1 := by
      intro he
      have h0 : conj w ≠ 0 := right_ne_zero_of_mul_eq_one (unit_phase hn hw)
      exact h (mul_right_cancel₀ h0 ((unit_phase hn hw).trans he.symm))
    have hs := geom_sum_mul (z * conj w) n
    rw [mul_pow, hz, ← map_pow, hw, map_one, one_mul, sub_self] at hs
    exact (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hne)

theorem root_phase {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (root n ^ r) ^ n = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, (primitive hn).pow_eq_one, one_pow]

theorem letter_kernel {n : ℕ} (hn : 0 < n) {r s : ℕ} (hr : r < n) (hs : s < n) :
    (∑ t ∈ range n, (root n ^ r) ^ t * conj ((root n ^ s) ^ t)) =
      if s = r then (n : ℂ) else 0 := by
  rw [power_kernel hn (root_phase hn r) (root_phase hn s)]
  have he : root n ^ s = root n ^ r ↔ s = r :=
    ⟨(primitive hn).pow_inj hs hr, fun e => by rw [e]⟩
  simp only [he]

open CF.Tree

variable {q : ℕ} {X Y : Type} (a : X → ℕ → Fin q) (b : Y → ℕ → Fin q)

/-- Numeric value of the first h digits, least significant digit first. -/
def value (h : ℕ) (x : X) : ℕ := ∑ i ∈ range h, q ^ i * (a x i).val

theorem value_succ (h : ℕ) (x : X) :
    value a (h+1) x = value a h x + q ^ h * (a x h).val :=
  sum_range_succ _ _

theorem value_lt (h : ℕ) (x : X) : value a h x < q ^ h := by
  induction h with
  | zero => simp [value]
  | succ h ih =>
    rw [value_succ]
    calc
      _ < q ^ h + q ^ h * (a x h).val := Nat.add_lt_add_right ih _
      _ = q ^ h * ((a x h).val + 1) := by ring
      _ ≤ q ^ h * q := Nat.mul_le_mul_left _ (a x h).isLt
      _ = _ := (pow_succ _ _).symm

theorem value_eq_iff (h : ℕ) (x : X) (y : Y) :
    value a h x = value b h y ↔ node a h x = node b h y := by
  induction h with
  | zero => simp [value, node_zero a b x y]
  | succ h ih =>
    rw [value_succ, value_succ, node_succ, ← ih]
    constructor
    · intro e
      have hpre := congrArg (fun z : ℕ => z % q ^ h) e
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (value_lt _ _ _)] at hpre
      rw [hpre] at e
      exact ⟨hpre, Fin.ext (Nat.mul_left_cancel (Nat.zero_lt_of_lt (value_lt a h x))
        (Nat.add_left_cancel e))⟩
    · rintro ⟨e, f⟩
      rw [e, f]

/-- Fundamental phase of a digit prefix including the next letter. -/
def phase (h : ℕ) (x : X) : ℂ := root (q ^ (h+1)) ^ value a (h+1) x

/-- The frequencies gained at this level. -/
def indices (q h : ℕ) : Finset ℕ := (range (q ^ (h+1))).filter fun t => ¬ q ∣ t

/-- When q is prime each listed frequency has the stated exact order. -/
theorem primitive_index (hq : Nat.Prime q) {h t : ℕ} (ht : t ∈ indices q h) :
    IsPrimitiveRoot (root (q ^ (h+1)) ^ t) (q ^ (h+1)) :=
  (primitive (pow_pos hq.pos _)).pow_of_coprime t
    (((hq.coprime_iff_not_dvd.mpr (mem_filter.mp ht).2).symm).pow_right _)

theorem phase_pow (h : ℕ) (x : X) :
    phase a h x ^ q = root (q ^ (h+1)) ^ (value a h x * q) := by
  have hq : 0 < q := Nat.zero_lt_of_lt (a x h).isLt
  rw [phase, value_succ, pow_add, mul_pow, ← pow_mul, ← pow_mul,
    show q ^ h * (a x h).val * q = q ^ (h+1) * (a x h).val by ring,
    pow_mul _ (q ^ (h+1)), (primitive (pow_pos hq _)).pow_eq_one, one_pow, mul_one]

theorem phase_pow_eq_iff (h : ℕ) (x : X) (y : Y) :
    phase a h x ^ q = phase b h y ^ q ↔ node a h x = node b h y := by
  have hq : 0 < q := Nat.zero_lt_of_lt (a x h).isLt
  rw [phase_pow, phase_pow, ← value_eq_iff]
  constructor
  · intro e
    have hx : value a h x * q < q ^ (h+1) := by
      rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right (value_lt a _ x) hq
    have hy : value b h y * q < q ^ (h+1) := by
      rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right (value_lt b _ y) hq
    exact Nat.mul_right_cancel hq ((primitive (pow_pos hq _)).pow_inj hx hy e)
  · intro e
    rw [e]

theorem phase_order (h : ℕ) (x : X) : phase a h x ^ (q ^ (h+1)) = 1 :=
  root_phase (Nat.zero_lt_of_lt (value_lt a _ x)) _

theorem phase_lower (h : ℕ) (x : X) : (phase a h x ^ q) ^ (q ^ h) = 1 := by
  rw [← pow_mul, ← pow_succ', phase_order]

theorem sum_multiples (hq : 0 < q) (h : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ range (q ^ h), f (q * i)) =
      ∑ t ∈ range (q ^ (h+1)) with q ∣ t, f t := by
  apply sum_bij (fun i _ => q * i)
  · intro i hi
    rw [mem_filter, mem_range, pow_succ']
    exact ⟨Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hq, dvd_mul_right _ _⟩
  · intro i _ j _ e
    exact Nat.mul_left_cancel hq e
  · intro t ht
    rw [mem_filter, mem_range, pow_succ'] at ht
    obtain ⟨hbound, i, rfl⟩ := ht
    exact ⟨i, mem_range.mpr (Nat.lt_of_mul_lt_mul_left hbound), rfl⟩
  · intro _ _
    rfl

/-- A complete orbit at one exact order, evaluated on two row words. -/
def orbit (h : ℕ) (x : X) (y : Y) : ℂ :=
  ∑ t ∈ indices q h, phase a h x ^ t * conj (phase b h y ^ t)

/-- The Ramanujan calculation (ram) after removing the first common
letter, with an arbitrary pair of digit words. -/
theorem orbit_eq (h : ℕ) (x : X) (y : Y) :
    orbit a b h x y = (q : ℂ) ^ h * (shell a b h x y : ℂ) := by
  have hq : 0 < q := Nat.zero_lt_of_lt (a x h).isLt
  let f := fun t : ℕ => phase a h x ^ t * conj (phase b h y ^ t)
  have hall : (∑ t ∈ range (q ^ (h+1)), f t) =
      if node b (h+1) y = node a (h+1) x then (↑(q ^ (h+1) : ℕ) : ℂ) else 0 := by
    unfold f phase
    rw [letter_kernel (pow_pos hq _) (value_lt a _ x) (value_lt b _ y)]
    simp only [value_eq_iff]
  have hlower : (∑ t ∈ range (q ^ (h+1)) with q ∣ t, f t) =
      if node b h y = node a h x then (↑(q ^ h : ℕ) : ℂ) else 0 := by
    rw [← sum_multiples hq h f]
    simp only [f, pow_mul]
    rw [power_kernel (pow_pos hq h) (phase_lower a _ x) (phase_lower b _ y)]
    simp only [phase_pow_eq_iff]
  have hs := sum_filter_add_sum_filter_not (range (q ^ (h+1))) (fun t => q ∣ t) f
  rw [hall, hlower] at hs
  unfold orbit indices
  rw [eq_sub_of_add_eq' hs, shell]
  split_ifs <;> push_cast <;> ring

variable [Fintype X]

/-- Test the missing as well as the occupied children by an arbitrary
probe word, without needing a row in the child being tested. -/
theorem probe_sum {h : ℕ} {x : X} {y : Y} (e : node b h y = node a h x) :
    (∑ w, shell b a h y w) =
      (q : ℝ) * #(children a h x (b y h)) - #(cell a h x) := by
  have hnext : univ.filter (fun w => node a (h+1) w = node b (h+1) y) =
      children a h x (b y h) := by
    ext w
    simp [children, cell, node_succ, e]
  unfold shell
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, hnext, e,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]
  rfl

/-- Vanishing of the sums at every frequency in this orbit forces each
level-h cell to divide equally among all letters. -/
theorem uniform_of_zero (h : ℕ)
    (hz : ∀ t ∈ indices q h, (∑ x, phase a h x ^ t) = 0) :
    Uniform a h := by
  intro x
  have hq : 0 < q := Nat.zero_lt_of_lt (a x h).isLt
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have he : ∀ i, (q : ℝ) * #(children a h x i) = #(cell a h x) := by
    intro i
    let probe := fun (_ : Unit) (l : ℕ) => if l = h then i else a x l
    have hpre : node probe h () = node a h x := by
      funext t
      exact if_neg t.isLt.ne
    have ho : (∑ w, orbit probe a h () w) = 0 := by
      unfold orbit
      rw [sum_comm]
      apply sum_eq_zero
      intro t ht
      rw [← mul_sum, ← map_sum, hz t ht, map_zero, mul_zero]
    simp_rw [orbit_eq] at ho
    rw [← mul_sum, ← Complex.ofReal_sum, probe_sum a probe hpre] at ho
    have hs := (mul_eq_zero.mp ho).resolve_left (pow_ne_zero h hq')
    simp only [Complex.ofReal_eq_zero, sub_eq_zero, probe, if_pos rfl] at hs
    exact hs
  intro i j
  have hcard := mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hq.ne')
    ((he i).trans (he j).symm)
  exact Nat.cast_injective (R := ℝ) hcard

end CF.Fourier

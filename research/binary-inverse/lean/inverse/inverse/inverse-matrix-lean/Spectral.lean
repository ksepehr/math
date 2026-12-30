import Majority
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Extracting the majority and the complementary spectral cutoff

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). A single subset of eigenvectors gives the two inputs.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Module

variable {ι κ : Type} {n r : ℕ}

section Eigenbasis

variable [Fintype ι] [DecidableEq ι]

def spectral (U : Mat ι) (v : ι → ℝ) : Mat ι :=
  U * diagonal v * Uᵀ

theorem spectral_basis (H : Mat ι) (hH : H.IsHermitian) :
    ∃ (U : Mat ι) (v : ι → ℝ), Uᵀ * U = 1 ∧ H = spectral U v := by
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    exact h

/-- Restrict columns of the chosen orthogonal basis. -/
def axes (U : Mat ι) (S : Finset ι) : Matrix ι S ℝ :=
  U * shift (fun i : S => i.val)

def band (U : Mat ι) (S : Finset ι) : Space ι :=
  (axes U S).toEuclideanLin.range

theorem axes_isometry {U : Mat ι} (hU : Uᵀ * U = 1) (S : Finset ι) :
    (axes U S)ᵀ * axes U S = 1 := by
  rw [axes, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᵀ, hU,
    Matrix.mul_one, isometry_shift (show Function.Injective (fun i : S => i.val) from Subtype.val_injective)]

theorem band_rank {U : Mat ι} (hU : Uᵀ * U = 1) (S : Finset ι) :
    finrank ℝ (band U S) = S.card := by
  have hi : Function.LeftInverse (axes U S)ᵀ.toEuclideanLin (axes U S).toEuclideanLin := by
    intro x
    rw [← apply_product, axes_isometry hU, lin_apply, one_mulVec, WithLp.toLp_ofLp]
  rw [band, LinearMap.finrank_range_of_inj hi.injective, finrank_euclideanSpace,
    Fintype.card_coe]

theorem band_codim_compl {U : Mat ι} (hU : Uᵀ * U = 1) (S : Finset ι) :
    codim (band U Sᶜ) = S.card := by
  have h := codim_add (band U Sᶜ)
  rw [band_rank hU, finrank_euclideanSpace, card_compl] at h
  have hh := card_le_univ S
  omega

theorem spectral_axes {U : Mat ι} (hU : Uᵀ * U = 1) (v : ι → ℝ) (S : Finset ι) :
    spectral U v * axes U S = axes U S * diagonal (fun i : S => v i.val) := by
  have hd : diagonal v * shift (fun i : S => i.val) =
      shift (fun i : S => i.val) * diagonal (fun i : S => v i.val) := by
    ext i j
    rw [diagonal_mul, mul_diagonal]
    simp only [shift, Matrix.of_apply]
    split_ifs with h
    · rw [h, one_mul, mul_one]
    · simp
  rw [spectral, axes, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᵀ, hU, Matrix.mul_one,
    Matrix.mul_assoc, hd, Matrix.mul_assoc]

theorem spectral_agree {U : Mat ι} (hU : Uᵀ * U = 1)
    {v w : ι → ℝ} {S : Finset ι} (h : ∀ i ∈ S, v i = w i)
    {x : Vec ι} (hx : x ∈ band U S) :
    (spectral U v).toEuclideanLin x = (spectral U w).toEuclideanLin x := by
  obtain ⟨y, rfl⟩ := hx
  change (spectral U v).toEuclideanLin ((axes U S).toEuclideanLin y) =
    (spectral U w).toEuclideanLin ((axes U S).toEuclideanLin y)
  rw [← apply_product, ← apply_product, spectral_axes hU, spectral_axes hU,
    show (fun i : S => v i.val) = (fun i : S => w i.val) from funext (fun i => h _ i.property)]

omit [DecidableEq ι] in
theorem q_rect [Fintype κ] (A : Matrix ι κ ℝ) (H : Mat ι) (x : κ → ℝ) :
    q H (A *ᵥ x) = q (Aᵀ * H * A) x := by
  simpa only [transpose_transpose] using (q_pull H Aᵀ x).symm

theorem q_axes {U : Mat ι} (hU : Uᵀ * U = 1) (v : ι → ℝ)
    (S : Finset ι) (x : Vec S) :
    q (spectral U v) ((axes U S).toEuclideanLin x).ofLp =
      ∑ i : S, v i.val * x.ofLp i ^ 2 := by
  rw [lin_apply, WithLp.ofLp_toLp, q_rect, Matrix.mul_assoc, spectral_axes hU,
    ← Matrix.mul_assoc, axes_isometry hU, Matrix.one_mul]
  simp only [q, dotProduct, Matrix.mulVec, diagonal_apply, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, if_true]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem q_axes_one {U : Mat ι} (hU : Uᵀ * U = 1)
    (S : Finset ι) (x : Vec S) :
    q 1 ((axes U S).toEuclideanLin x).ofLp = ∑ i, x.ofLp i ^ 2 := by
  rw [lin_apply, WithLp.ofLp_toLp, q_rect, Matrix.mul_one, axes_isometry hU, q_one]

/-- One exchange proves the cutoff property, including ties. -/
theorem top_subset (v : ι → ℝ) (hr : 0 < r) (hr' : r ≤ Fintype.card ι) :
    ∃ (S : Finset ι) (L : ℝ), S.card = r ∧ 0 ≤ L ∧
      (∀ i ∈ S, L ≤ |v i|) ∧ (∀ i ∉ S, |v i| ≤ L) := by
  have hne : (univ.powersetCard r : Finset (Finset ι)).Nonempty := by
    obtain ⟨S, hS⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := r) (by simpa)
    exact ⟨S, mem_powersetCard.mpr hS⟩
  obtain ⟨S, hS, hmax⟩ := (univ.powersetCard r).exists_max_image (fun T => ∑ k ∈ T, |v k|) hne
  have hcard := (mem_powersetCard.mp hS).2
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image (fun i => |v i|) (card_pos.mp (hcard.symm ▸ hr))
  refine ⟨S, |v a|, hcard, abs_nonneg _, hmin, fun b hb => ?_⟩
  have hb' : b ∉ S.erase a := fun h => hb (erase_subset _ _ h)
  have hh := hmax (insert b (S.erase a)) (mem_powersetCard.mpr
    ⟨subset_univ _, by rw [card_insert_of_notMem hb', card_erase_of_mem ha, hcard]; omega⟩)
  rw [sum_insert hb', ← add_sum_erase S (fun i => |v i|) ha] at hh
  exact le_of_add_le_add_right hh

theorem spectral_majority {U : Mat ι} (hU : Uᵀ * U = 1) (v : ι → ℝ)
    (S : Finset ι) {L : ℝ} (h : ∀ i ∈ S, L ≤ |v i|) : Majority (spectral U v) S.card L := by
  let A := S.filter (fun i => v i ≤ 0)
  let B := S.filter (fun i => ¬ v i ≤ 0)
  have hab : A.card + B.card = S.card := card_filter_add_card_filter_not (fun i => v i ≤ 0)
  by_cases hA : S.card ≤ 2 * A.card
  · refine ⟨band U A, by rwa [band_rank hU], by rw [band_rank hU]; omega, Or.inl ?_⟩
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    change q _ ((axes U A).toEuclideanLin y).ofLp ≤ -L * q 1 ((axes U A).toEuclideanLin y).ofLp
    rw [q_axes hU, q_axes_one hU, Finset.mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    obtain ⟨hi, hi'⟩ := mem_filter.mp i.property
    have hh := h i.val hi
    rw [abs_of_nonpos hi'] at hh
    linarith
  · refine ⟨band U B, by rw [band_rank hU]; omega, by rw [band_rank hU]; omega, Or.inr ?_⟩
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    change L * q 1 ((axes U B).toEuclideanLin y).ofLp ≤ q _ ((axes U B).toEuclideanLin y).ofLp
    rw [q_axes hU, q_axes_one hU, Finset.mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    obtain ⟨hi, hi'⟩ := mem_filter.mp i.property
    have hh := h i.val hi
    rwa [abs_of_pos (lt_of_not_ge hi')] at hh

/-- The cutoff can be taken at the r-th largest absolute eigenvalue. The
complement has codimension exactly r and agrees with any spectral function
that fixes the interval [-L,L]. -/
theorem spectral_selection (H : Mat ι) (hH : H.IsHermitian)
    (hr : 0 < r) (hr' : r ≤ Fintype.card ι) :
    ∃ (U : Mat ι) (v : ι → ℝ) (S : Finset ι) (L : ℝ),
      Uᵀ * U = 1 ∧ H = spectral U v ∧ S.card = r ∧ 0 ≤ L ∧
      (∀ i ∉ S, |v i| ≤ L) ∧ Majority H r L := by
  obtain ⟨U, v, hU, he⟩ := spectral_basis H hH
  obtain ⟨S, L, hs, hL, hin, hout⟩ := top_subset v hr hr'
  exact ⟨U, v, S, L, hU, he, hs, hL, hout, by rw [he, ← hs]; exact spectral_majority hU v S hin⟩

end Eigenbasis

theorem hankel_hermitian (m : ℕ) (c : ℕ → ℝ) (a : ℕ) : (hankel m c a).IsHermitian := by
  rw [isHermitian_iff_isSymm, Matrix.IsSymm]
  ext i j
  simp [hankel, Nat.add_comm i.val j.val]

end Opposed

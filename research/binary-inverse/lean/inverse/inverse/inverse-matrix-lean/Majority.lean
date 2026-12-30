import Projections

/-!
# A majority-sign subspace pays the reserve cost

Research directed by Sepehr Karimi. Mathematical argument and Lean by OpenAI
Codex (GPT-6.3 Astra). This proof bypasses comparison of the positive and
negative spectral sums. Pull the positive subspace back through J when it is
larger, then test the defect on the actual cut projector.
-/

set_option autoImplicit false

noncomputable section
namespace Opposed
open Finset Matrix Module

variable {ι : Type} {n r : ℕ}

section Transport

variable [Fintype ι] [DecidableEq ι]

theorem orthogonal_comap_rank {J : Mat ι} (hJ : Jᵀ * J = 1) (U : Space ι) :
    finrank ℝ (U.comap J.toEuclideanLin) = finrank ℝ U := by
  have hj : J * Jᵀ = 1 := mul_eq_one_comm.mp hJ
  have hh : (U.comap J.toEuclideanLin).comap Jᵀ.toEuclideanLin = U := by
    ext x
    simp only [Submodule.mem_comap, lin_apply, mulVec_mulVec, hj, one_mulVec,
      WithLp.toLp_ofLp]
  have h1 := codim_comap U J.toEuclideanLin
  have h2 := codim_comap (U.comap J.toEuclideanLin) Jᵀ.toEuclideanLin
  rw [hh] at h2
  have h3 := codim_add U
  have h4 := codim_add (U.comap J.toEuclideanLin)
  rw [le_antisymm h1 h2] at h4
  exact Nat.add_left_cancel (h4.trans h3.symm)

theorem q_conjugate (J H : Mat ι) (x : Vec ι) :
    q (Jᵀ * H * J) x.ofLp = q H (J.toEuclideanLin x).ofLp := by
  simpa only [transpose_transpose, lin_apply, WithLp.ofLp_toLp] using q_pull H Jᵀ x.ofLp

theorem q_orthogonal {J : Mat ι} (hJ : Jᵀ * J = 1) (x : Vec ι) :
    q 1 (J.toEuclideanLin x).ofLp = q 1 x.ofLp := by
  rw [← q_conjugate, Matrix.mul_one, hJ]

/-- A large subspace of one sign is enough. Its sign does not need to be
prescribed in advance. -/
def Majority (H : Mat ι) (r : ℕ) (L : ℝ) : Prop :=
  ∃ U : Space ι, r ≤ 2 * finrank ℝ U ∧ finrank ℝ U ≤ r ∧
    ((∀ x : Vec ι, x ∈ U → q H x.ofLp ≤ -L * q 1 x.ofLp) ∨
     (∀ x : Vec ι, x ∈ U → L * q 1 x.ofLp ≤ q H x.ofLp))

/-- Pulling back the positive subspace turns it into a negative trace bound
up to the cost of one tested defect. This works simultaneously for every cut. -/
theorem majority_transport {J H : Mat ι} {L E : ℝ} (hJ : Jᵀ * J = 1)
    (hE : 0 ≤ E) (h : ∀ W : Space ι, |trace (defect J H * proj W)| ≤ E)
    (hm : Majority H r L) :
    ∃ U : Space ι, r ≤ 2 * finrank ℝ U ∧ finrank ℝ U ≤ r ∧
      ∀ W : Space ι, W ≤ U → trace (H * proj W) ≤ -L * (finrank ℝ W : ℝ) + E := by
  obtain ⟨A, ha, hb, hsign⟩ := hm
  rcases hsign with hneg | hpos
  · refine ⟨A, ha, hb, fun W hw => ?_⟩
    exact (trace_proj_upper W (fun x hx => hneg x (hw hx))).trans (le_add_of_nonneg_right hE)
  · refine ⟨A.comap J.toEuclideanLin, by rwa [orthogonal_comap_rank hJ],
        by rwa [orthogonal_comap_rank hJ], fun W hw => ?_⟩
    have hp : L * (finrank ℝ W : ℝ) ≤ trace (Jᵀ * H * J * proj W) := by
      refine trace_proj_lower W fun x hx => ?_
      have hh := hpos (J.toEuclideanLin x) (hw hx)
      rwa [q_orthogonal hJ, ← q_conjugate] at hh
    have hd := (abs_le.mp (h W)).2
    rw [defect, Matrix.add_mul, trace_add] at hd
    linarith

end Transport

/-- Tested form of the sign-symmetry hypothesis. This is the only input
required from the anticommutator estimate. -/
def DefectBound (J : Mat (Core n)) (c : ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ (a : ℕ) (W : Space (Core n)), |trace (defect J (hankel (2 * n) c a) * proj W)| ≤ E

section Reserve

variable [NeZero n]

/-- For every admissible padding length, the weights may depend on the
padding and the covariance but are fixed simultaneously for all real tests. -/
def Envelope (r : ℕ) (C : Mat (Site n)) : Prop :=
  ∀ (m : ℕ) [NeZero m], 6*n ≤ m →
    ∃ w : ZMod m → ℝ, (∀ k, 0 ≤ w k ∧ w k ≤ 2 * (n : ℝ) / m) ∧
      (∑ k, w k) ≤ r ∧
      ∀ z, q C z ≤ (m : ℝ) / n * ∑ k, w k * power (pad z) k

omit [NeZero n] in
theorem restricted_envelope {J : Mat (Core n)} (hJ : Jᵀ * J = 1)
    (U : Space (Core n)) (V : Space (Site n)) (hU : finrank ℝ U ≤ r) :
    Envelope r (reserve J (restricted U V J)) := by
  intro m _ hm
  refine ⟨weight J (proj U) (positions n m),
    fun k => ⟨weight_nonneg J (proj_psd U) _ k, ?_⟩, ?_,
    reserve_weighted hm J (proj_psd U) (restricted_le U V J)⟩
  · simpa only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] using
      weight_le hJ (proj_le_one U) (positions n m) k
  · rw [sum_weight hJ _ (positions_inj hm), proj_trace]
    exact_mod_cast hU

/-- All reserve constraints, including the stronger half-identity bound.
The trace ceiling, while useful, is not needed in the main paper. -/
structure Admissible (V : Space (Site n)) (r : ℕ) (C : Mat (Site n)) : Prop where
  psd : C.PosSemidef
  half : ((1/2 : ℝ) • 1 - C).PosSemidef
  range : ∀ x : Vec (Site n), C.toEuclideanLin x ∈ V
  diagonal : ∀ b : Site n, C b b ≤ (r : ℝ) / (2 * (n : ℝ))
  tr : trace C ≤ (r : ℝ)
  fourier : ∀ z, q C z ≤ 8 * topEnergy r z
  common : Envelope r C

theorem restricted_admissible {J : Mat (Core n)} (hJ : Jᵀ * J = 1)
    (U : Space (Core n)) (V : Space (Site n)) (hr : 0 < r) (hr' : r ≤ 8*n)
    (hU : finrank ℝ U ≤ r) : Admissible V r (reserve J (restricted U V J)) := by
  have htr : trace (proj U) ≤ (r : ℝ) := by rw [proj_trace]; exact_mod_cast hU
  have hp (s : Fin n) : (restricted U V J s).PosSemidef := proj_psd _
  refine ⟨reserve_psd J hp, reserve_half hJ hp (fun _ => proj_le_one _),
    reserve_mem U V J, fun b => ?_, ?_,
    reserve_fourier hJ (proj_psd U) (proj_le_one U) (restricted_le U V J) hr hr' htr,
    restricted_envelope hJ U V hU⟩
  · exact (diag_reserve hJ (proj_psd U) (restricted_le U V J) b).trans
      (div_le_div_of_nonneg_right htr (by positivity))
  · rw [trace_reserve hJ, inv_mul_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))]
    calc
      _ ≤ ∑ _ : Fin n, (r : ℝ) := by
        refine sum_le_sum fun s _ => ?_
        rw [restricted, proj_trace]
        exact_mod_cast (Submodule.finrank_mono (cut_le U V J s)).trans hU
      _ = _ := by simp [nsmul_eq_mul]

/-- Opposite translations, including two simultaneous inverse-image cuts,
the exact codimension cost and the trace gain for an arbitrary fixed dual c. -/
theorem reserve_from_majority (V : Space (Site n)) (c : ℕ → ℝ)
    {J : Mat (Core n)} {L E : ℝ} (hJ : Jᵀ * J = 1)
    (hL : 0 ≤ L) (hE : 0 ≤ E) (hr : 0 < r) (hr' : r ≤ 8*n)
    (hd : DefectBound J c E) (hm : Majority (central n c) r L) :
    ∃ C : Mat (Site n), Admissible V r C ∧
      trace (wide n c * C) ≤ -((r : ℝ) - 4 * codim V) * L / 2 + 2 * E := by
  obtain ⟨U, hu, hu', huT⟩ := majority_transport hJ hE (hd (4*n)) hm
  refine ⟨reserve J (restricted U V J), restricted_admissible hJ U V hr hr' hu', ?_⟩
  have ht (s : Fin n) :
      trace (central n c * restricted U V J s) ≤ -((r : ℝ) - 4 * codim V) * L / 2 + E := by
    have hb : r ≤ 2 * finrank ℝ (cut U V J s) + 4 * codim V := by
      have hc := cut_cost U V J s
      omega
    have hrank : (r : ℝ) ≤ 2 * finrank ℝ (cut U V J s) + 4 * codim V := by exact_mod_cast hb
    refine (huT _ (cut_le U V J s)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hrank hL]
  refine (reserve_trace_bound J (restricted U V J) c E _ (fun s a => hd a (cut U V J s)) ht).trans ?_
  linarith

end Reserve
end Opposed

module

public import SteklovLean.Costa.C2HolderQuotient
public import SteklovLean.Costa.FlowLinearLocalBootstrap

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 2000000
local instance localInstance_e9b5e24a_1 : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_e9b5e24a_2 : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance localInstance_e9b5e24a_3 : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_e9b5e24a_4 : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

theorem costaLinearQuotient_flat_equation_data (q : ℂ → ℝ × ℝ × ℝ) (F w : ℂ → ℝ)
    (x : ℂ) (α : ℝ≥0) (hα : α ≤ 1) (LU LF M c C : ℝ) (B : ℝ≥0)
    (hLU : 0 ≤ LU) (hLF : 0 ≤ LF) (hM : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hq : ContDiffAt ℝ 2 q x) (hF : ContDiffAt ℝ 1 F x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x) (hqLip : LipschitzOnWith B q S)
    (hqbound : ∀ y ∈ S, ‖q y‖ ≤ M)
    (hellip : ∀ y ∈ S, ∀ ξ : ℝ × ℝ,
      c * (ξ.1^2+ξ.2^2) ≤ (q y).1*ξ.1^2+2*(q y).2.1*ξ.1*ξ.2+(q y).2.2*ξ.2^2 ∧
      (q y).1*ξ.1^2+2*(q y).2.1*ξ.1*ξ.2+(q y).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2))
    (he : ∀ y ∈ S, ContDiffAt ℝ 2 w y ∧
      costaLinearOperator q F y (fderiv ℝ (fderiv ℝ w) y) = 0)
    (hU : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ w) y) (fderiv ℝ (fderiv ℝ w) z) ≤ LU * dist y z ^ (α:ℝ))
    (hFh : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ F y) (fderiv ℝ F z) ≤ LF * dist y z ^ (α:ℝ)) :
    ∃ r N J W : ℝ, 0 < r ∧ 0 < N ∧ 0 ≤ J ∧ 0 < W ∧
      ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
    let φ := costaHeightFlatChart (costaHeightFlatOrigin x r) r
    let A := costaHeightFlatLinear r
    let Q := fun z => q (φ z+a)
    let G := fun z => r^2 * costaLinearDifferenceForcing q F w a h (φ z)
    let d := (h⁻¹ • ((fun y => w (y+a)) - w)) ∘ φ
    (∀ z ∈ costaGTOuterHalfSquare,
      ContDiffAt ℝ 2 d z ∧
      costaGTFlatOperator (fun y => (Q y).1) (fun y => (Q y).2.1)
        (fun y => (Q y).2.2) 0 0 0 d z = G z) ∧
    (∀ z ∈ costaGTOuterHalfSquare, ‖Q z‖ ≤ M ∧ ∀ ξ : ℝ × ℝ,
      c * (ξ.1^2+ξ.2^2) ≤ (Q z).1 * ξ.1^2 + 2*(Q z).2.1*ξ.1*ξ.2 + (Q z).2.2*ξ.2^2 ∧
      (Q z).1 * ξ.1^2 + 2*(Q z).2.1*ξ.1*ξ.2 + (Q z).2.2*ξ.2^2 ≤ C * (ξ.1^2+ξ.2^2)) ∧
    (∀ y ∈ costaGTOuterHalfSquare, ∀ z ∈ costaGTOuterHalfSquare,
      dist (Q y) (Q z) ≤ (B:ℝ) * ‖A‖ * dist y z) ∧
    (∀ z ∈ costaGTOuterHalfSquare, ‖G z‖ ≤ r^2*N) ∧
    (∀ y ∈ costaGTOuterHalfSquare, ∀ z ∈ costaGTOuterHalfSquare,
      dist (G y) (G z) ≤ r^2 * J * ‖A‖ ^ (α:ℝ) * dist y z ^ (α:ℝ)) ∧
    (∀ z ∈ costaGTOuterHalfSquare, ‖d z‖ ≤ W ∧ ‖fderiv ℝ d z‖ ≤ W * ‖A‖) ∧
    (∀ y ∈ costaGTOuterHalfSquare, ∀ z ∈ costaGTOuterHalfSquare,
      dist (d y) (d z) ≤ W * ‖A‖ * dist y z) ∧
    (∀ y ∈ costaGTOuterHalfSquare, ∀ z ∈ costaGTOuterHalfSquare,
      dist (fderiv ℝ d y) (fderiv ℝ d z) ≤
        (LU * ‖A‖ ^ (α:ℝ) * ‖A‖) * dist y z ^ (α:ℝ)) ∧
    C2Holder α d costaGTOuterHalfSquare := by
  obtain ⟨R,hR,hflat⟩ := costaLinearQuotient_local_flat_equation q F w x S hS he
  obtain ⟨T,N,J,W,hT,hN,hJ,hW,hdata⟩ := costaLinearQuotient_local_data
    q F w x α LU LF (by exact_mod_cast hα) hLU hLF hq hF S hS
    (fun y hy => (he y hy).1) hU hFh
  obtain ⟨U,hU',hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  obtain ⟨V,hV,hquot⟩ := (C2Germ.of_dist hS hLU (fun y hy => (he y hy).1) hU).flat_quotient
    (by exact_mod_cast hα)
  let r := min (min R V) (min T (U/2))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hrV : r ≤ V := (min_le_left _ _).trans (min_le_right _ _)
  have hrT : r ≤ T := (min_le_right _ _).trans (min_le_left _ _)
  have hrU : r ≤ U/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,N,J,W,hr,hN,hJ,hW,?_⟩
  intro a h ha' hah hn φ A Q G d
  have hf := hflat r hr hrR a (ha'.trans hrR) h
  have hj := hdata a h (ha'.trans hrT) hah hn
  have hm (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) : φ z ∈ closedBall x r :=
    costaHeightFlatOrigin_ball x r hr z hz
  have hmU (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) :
      φ z ∈ S ∧ φ z+a ∈ S := by
    have hz' := mem_closedBall.mp (hm z hz)
    refine ⟨hsub (mem_closedBall.mpr (by linarith)),hsub ?_⟩
    apply mem_closedBall.mpr
    apply (dist_triangle _ (φ z) _).trans
    rw [dist_eq_norm,add_sub_cancel_left]
    linarith
  let g : ℂ → ℝ := (h⁻¹ : ℝ) • ((fun y => w (y+a)) - w)
  have hd (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) : DifferentiableAt ℝ g (φ z) := by
    have h1 := (he (φ z) (hmU z hz).1).1.differentiableAt (by norm_num)
    have h2 := (he (φ z+a) (hmU z hz).2).1.differentiableAt (by norm_num)
    exact ((h2.comp (φ z) (differentiableAt_id.add (differentiableAt_const a))).sub h1).const_smul (h⁻¹ : ℝ)
  have hg := costaHeightFlatChart_gradient_control (costaHeightFlatOrigin x r) r g
    costaGTOuterHalfSquare W LU α hLU α.coe_nonneg hd
    (fun z hz => (hj.2.2.1 (φ z) (closedBall_subset_closedBall hrT (hm z hz))).2)
    (fun y hy z hz => hj.2.2.2.2 (φ y) (closedBall_subset_closedBall hrT (hm y hy))
      (φ z) (closedBall_subset_closedBall hrT (hm z hz)))
  refine ⟨hf,?_,?_,?_,?_,?_,?_,hg.2,hquot r hr hrV a (ha'.trans hrV) h⁻¹⟩
  · intro z hz
    exact ⟨hqbound _ (hmU z hz).2,hellip _ (hmU z hz).2⟩
  · intro y hy z hz
    have hp := hqLip.dist_le_mul (φ y+a) (hmU y hy).2 (φ z+a) (hmU z hz).2
    rw [dist_add_right] at hp
    have ht := costaHeightFlatChart_dist (costaHeightFlatOrigin x r) r y z
    exact hp.trans (by nlinarith [mul_le_mul_of_nonneg_left ht B.coe_nonneg])
  · intro z hz
    dsimp [G]
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left (hj.1 (φ z) (closedBall_subset_closedBall hrT (hm z hz))) (sq_nonneg r)
  · intro y hy z hz
    dsimp [G]
    rw [dist_eq_norm,← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r),← dist_eq_norm]
    have ht := Real.rpow_le_rpow dist_nonneg (costaHeightFlatChart_dist
      (costaHeightFlatOrigin x r) r y z) α.coe_nonneg
    rw [Real.mul_rpow (norm_nonneg _) dist_nonneg] at ht
    have hh' := hj.2.1 (φ y) (closedBall_subset_closedBall hrT (hm y hy))
      (φ z) (closedBall_subset_closedBall hrT (hm z hz))
    calc
      r^2 * dist _ _ ≤ r^2 * (J * (‖A‖ ^ (α:ℝ) * dist y z ^ (α:ℝ))) :=
        mul_le_mul_of_nonneg_left (hh'.trans (mul_le_mul_of_nonneg_left ht hJ)) (sq_nonneg r)
      _ = _ := by ring
  · intro z hz
    exact ⟨(hj.2.2.1 (φ z) (closedBall_subset_closedBall hrT (hm z hz))).1,hg.1 z hz⟩
  · intro y hy z hz
    have hv := hj.2.2.2.1 (φ y) (closedBall_subset_closedBall hrT (hm y hy))
      (φ z) (closedBall_subset_closedBall hrT (hm z hz))
    have ht := costaHeightFlatChart_dist (costaHeightFlatOrigin x r) r y z
    exact hv.trans (by nlinarith [mul_le_mul_of_nonneg_left ht hW.le])

end SteklovLean.Costa

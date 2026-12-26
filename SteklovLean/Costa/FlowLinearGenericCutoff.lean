module

public import SteklovLean.Costa.FlowHeightFlatHolder
public import SteklovLean.Costa.FlowLinearGenericFlat

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 2000000
local instance localInstance_9f74e97d_1 : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_9f74e97d_2 : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance localInstance_9f74e97d_3 : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance localInstance_9f74e97d_4 : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

theorem costaLinearQuotient_cutoff_source (coeff : ℂ → ℝ × ℝ × ℝ) (source u : ℂ → ℝ)
    (x : ℂ) (α : ℝ≥0) (hα : α ≤ 1) (LU LF M c C : ℝ) (B : ℝ≥0)
    (hLU : 0 ≤ LU) (hLF : 0 ≤ LF) (hM : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hq : ContDiffAt ℝ 2 coeff x) (hF : ContDiffAt ℝ 1 source x)
    (S : Set ℂ) (hS : S ∈ 𝓝 x) (hqLip : LipschitzOnWith B coeff S)
    (hqbound : ∀ y ∈ S, ‖coeff y‖ ≤ M)
    (hellip : ∀ y ∈ S, ∀ ξ : ℝ × ℝ,
      c * (ξ.1^2+ξ.2^2) ≤ (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ∧
      (coeff y).1*ξ.1^2+2*(coeff y).2.1*ξ.1*ξ.2+(coeff y).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2))
    (he : ∀ y ∈ S, ContDiffAt ℝ 2 u y ∧
      costaLinearOperator coeff source y (fderiv ℝ (fderiv ℝ u) y) = 0)
    (hU : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ u) z) ≤ LU * dist y z ^ (α:ℝ))
    (hFh : ∀ y ∈ S, ∀ z ∈ S,
      dist (fderiv ℝ source y) (fderiv ℝ source z) ≤ LF * dist y z ^ (α:ℝ)) :
    ∃ r W : ℝ, ∃ k : ℝ≥0, 0 < r ∧ 0 < W ∧ ∃ Bsource Hc : ℝ≥0,
          ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
            let φ := costaHeightFlatChart (costaHeightFlatOrigin x r) r
            let q := fun z => coeff (φ z+a)
            let w := (h⁻¹ • ((fun y => u (y+a)) - u)) ∘ φ
            let v := fun z => costaHeightCutoff z * w z
            let P := costaGTFlatOperator (fun y => (q y).1) (fun y => (q y).2.1)
              (fun y => (q y).2.2) 0 0 0
            (∀ z ∈ costaGTOuterHalfSquare, ContDiffAt ℝ 2 v z ∧ ‖v z‖ ≤ W ∧
              ‖q z‖ ≤ M ∧ ∀ ξ : CostaGTPlane,
                c*(ξ.1^2+ξ.2^2) ≤ (q z).1*ξ.1^2+2*(q z).2.1*ξ.1*ξ.2+(q z).2.2*ξ.2^2 ∧
                (q z).1*ξ.1^2+2*(q z).2.1*ξ.1*ξ.2+(q z).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2)) ∧
            HolderOnWith k α q costaGTOuterHalfSquare ∧
            (∀ z ∈ costaGTOuterHalfSquare, ‖P v z‖ ≤ Bsource) ∧
            HolderOnWith Hc α (P v) costaGTOuterHalfSquare ∧
            (∀ t : ℝ, fderiv ℝ v (t,0) (0,1) + v (t,0) = 0) ∧
            v =ᶠ[𝓝 ((0,-1/128) : CostaGTPlane)] w ∧
            C2Holder α v costaGTOuterHalfSquare := by
  obtain ⟨r,N,J,W,hr,hN,hJ,hW,hdata⟩ := costaLinearQuotient_flat_equation_data
    coeff source u x α hα LU LF M c C B hLU hLF hM hc hC hq hF S hS hqLip hqbound hellip he hU hFh
  let A := costaHeightFlatLinear r
  let m : ℝ := 1 + M + r^2*N + W + W*‖A‖
  let k : ℝ := 1 + (B:ℝ)*‖A‖ + r^2*J*‖A‖^(α:ℝ) +
    W*‖A‖ + LU*‖A‖^(α:ℝ)*‖A‖
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  obtain ⟨P,Q,hcut⟩ := costaHeightCutoff_uniform_of_real_estimates
    m.toNNReal k.toNNReal α hα
  refine ⟨r,W,((B:ℝ)*‖A‖).toNNReal,hr,hW,P,Q,?_⟩
  intro a h ha' hh hn φ q w v Op
  let F := fun z => r^2 * costaLinearDifferenceForcing coeff source u a h (φ z)
  have hd := hdata a h ha' hh hn
  have hm' : (m.toNNReal:ℝ) = m := Real.coe_toNNReal m hm
  have hk' : (k.toNNReal:ℝ) = k := Real.coe_toNNReal k hk
  have hnorm (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) : ‖z‖ ≤ 1 := by
    have hz0 : (0: CostaGTPlane) ∈ costaGTOuterHalfSquare := by
      constructor <;> constructor <;> norm_num [costaGTOuterHalfSquare]
    simpa using costaGTOuterHalfSquare_diameter z hz 0 hz0
  have hcut' := hcut q w F hd.1 (by
    intro z hz
    rw [hm']
    have h1 := (hd.2.1 z hz).1
    have h2 := hd.2.2.2.1 z hz
    have h3 := hd.2.2.2.2.2.1 z hz
    change |F z| ≤ r^2*N at h2
    change |w z| ≤ W ∧ ‖fderiv ℝ w z‖ ≤ W*‖A‖ at h3
    dsimp [m]
    have : 0 ≤ r^2*N := mul_nonneg (sq_nonneg _) hN.le
    have : 0 ≤ W*‖A‖ := mul_nonneg hW.le (norm_nonneg _)
    exact ⟨by linarith [hnorm z hz],by linarith,by linarith,by linarith,by linarith⟩)
    (by intro y hy z hz; rw [hk']; have hp := hd.2.2.1 y hy z hz
        apply hp.trans; apply mul_le_mul_of_nonneg_right _ dist_nonneg
        dsimp [k]
        have h1 : 0 ≤ (B:ℝ)*‖A‖ := mul_nonneg B.coe_nonneg (norm_nonneg _)
        have h2 : 0 ≤ r^2*J*‖A‖^(α:ℝ) := by positivity
        have h3 : 0 ≤ W*‖A‖ := by positivity
        have h4 : 0 ≤ LU*‖A‖^(α:ℝ)*‖A‖ := by positivity
        linarith)
    (by intro y hy z hz; rw [hk']; have hp := hd.2.2.2.2.1 y hy z hz
        apply hp.trans; apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
        dsimp [k]
        have h1 : 0 ≤ (B:ℝ)*‖A‖ := mul_nonneg B.coe_nonneg (norm_nonneg _)
        have h2 : 0 ≤ r^2*J*‖A‖^(α:ℝ) := by positivity
        have h3 : 0 ≤ W*‖A‖ := by positivity
        have h4 : 0 ≤ LU*‖A‖^(α:ℝ)*‖A‖ := by positivity
        linarith)
    (by intro y hy z hz; rw [hk']; have hp := hd.2.2.2.2.2.2.1 y hy z hz
        apply hp.trans; apply mul_le_mul_of_nonneg_right _ dist_nonneg
        dsimp [k]
        have h1 : 0 ≤ (B:ℝ)*‖A‖ := mul_nonneg B.coe_nonneg (norm_nonneg _)
        have h2 : 0 ≤ r^2*J*‖A‖^(α:ℝ) := by positivity
        have h3 : 0 ≤ W*‖A‖ := by positivity
        have h4 : 0 ≤ LU*‖A‖^(α:ℝ)*‖A‖ := by positivity
        linarith)
    (by intro y hy z hz; rw [hk']; have hp := hd.2.2.2.2.2.2.2.1 y hy z hz
        apply hp.trans; apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
        dsimp [k]
        have h1 : 0 ≤ (B:ℝ)*‖A‖ := mul_nonneg B.coe_nonneg (norm_nonneg _)
        have h2 : 0 ≤ r^2*J*‖A‖^(α:ℝ) := by positivity
        have h3 : 0 ≤ W*‖A‖ := by positivity
        have h4 : 0 ≤ LU*‖A‖^(α:ℝ)*‖A‖ := by positivity
        linarith)
  refine ⟨?_,?_,hcut'.1,hcut'.2.1,hcut'.2.2,costaHeightCutoff_center w,
    C2Holder.cutoff (by exact_mod_cast hα) hd.2.2.2.2.2.2.2.2⟩
  · intro z hz
    have hχ : ‖costaHeightCutoff z‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact costaHeightVerticalBump.le_one
      · exact costaHeightVerticalBump.nonneg
    have hv := (hd.2.2.2.2.2.1 z hz).1
    change ‖w z‖ ≤ W at hv
    constructor
    · exact (costaHeightCutoff_smooth.contDiffAt.of_le (by simp)).mul (hd.1 z hz).1
    constructor
    · change ‖costaHeightCutoff z * w z‖ ≤ W
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hχ (norm_nonneg _)).trans (by simpa only [one_mul] using hv)
    · exact hd.2.1 z hz
  · apply costaGTOuterHalfSquare_lipschitz_holder α hα
    exact hd.2.2.1

end SteklovLean.Costa

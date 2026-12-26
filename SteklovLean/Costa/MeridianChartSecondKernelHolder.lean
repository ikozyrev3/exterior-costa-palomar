module

public import SteklovLean.Costa.BoundaryHessianClosedSource
public import SteklovLean.Costa.FlowHeightFlatHolder
public import SteklovLean.Costa.FlowSaddleSecondDifferentialLipschitz
public import SteklovLean.Costa.MeridianChartCarrierBall

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal
set_option maxHeartbeats 6000000

/-- On every sufficiently small assembled boundary chart, the scaled article-kernel
second differential along the actual source value has one uniform Hölder modulus. -/
theorem costaActualGTChart_scaledKernelSecondDifferential_holder
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (harticle : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ C : ℝ≥0, ∃ δ > 0, ∃ e > 0, ∀ (s : ℝ) (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α), ‖u‖ ≤ δ →
      ∀ (t₀ : ℝ) (W : CostaActualGTChartAssembly H s hs α u t₀ K),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      HolderOnWith C α (fun a => s • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D))
        (ψ a,s * W.problem.solution a)) costaGTOuterHalfSquare := by
  obtain ⟨C,hC,δ,hδ,e,he,hkernel⟩ := costaArticleSectionKernel_scaledSecondDifferential_carrier_holder_near_saddle H D harticle
  refine ⟨Real.toNNReal (2*C),min δ 1,by positivity,min δ e,by positivity,?_⟩
  intro s hs hslt u hu t₀ W ψ
  have hsδ : s < δ := (lt_min_iff.mp hslt).1
  have hse : s < e := (lt_min_iff.mp hslt).2
  have huδ : ‖u‖ ≤ δ := (le_min_iff.mp hu).1
  have hu1 : ‖u‖ ≤ 1 := (le_min_iff.mp hu).2
  let P := costaGTPhysicalArticleCarrierMap s W.rho W.delta W.rho_pos W.delta_pos
    W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0:ℝ) ∈ Icc (-(1/32:ℝ)) (1/32) ∧ (0:ℝ) ∈ Icc (-(1/32:ℝ)) 0
    norm_num
  have hcenter := costaGTPhysicalArticleCarrierMap_center_weight_eq H s W.rho W.delta hs W.scale_lt
    W.rho_pos W.delta_pos W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed
  change costaPhysicalHoleWeight H s (P 0) = s at hcenter
  have hP (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) :
      (P a).val = costaTorusProjection (ψ a) := by
    simp [P,ψ,costaGTPhysicalArticleCarrierMap,ha]
  have hread (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) :
      (costaCarrierTimeJet H s hs α u (P a)).1 = s * W.problem.solution a := by
    have hh := costaActualGTChartAssembly_scaled_solution_eq_closed_source H s hs α u t₀ K W a ha
    have heq : costaPhysicalHoleClosedReading s
        ⟨ψ a,costaGTPhysicalArticleMap_mem_closedLift s W.rho W.delta W.rho_pos W.delta_pos
          W.rho_eq W.delta_small W.gamma t₀ W.chart W.level_closed a ha⟩ = P a := by
      apply Subtype.ext
      exact (hP a ha).symm
    change s * W.problem.solution a = costaPhysicalHoleWeightedSourceValue H s hs α u _ at hh
    rw [heq] at hh
    change costaPhysicalHoleWeightedSourceValue H s hs α u (P a) = _
    exact hh.symm
  have hball (a : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) :
      P a ∈ ball (P 0) (s / (8*Real.pi)) := by
    have hh := costaActualGTChartAssembly_carrier_in_center_ball H α K s hs u t₀ W a ha
    change P a ∈ ball (P 0) (costaPhysicalHoleWeight H s (P 0) / (8 * Real.pi)) at hh
    simpa [hcenter] using hh
  have hgraph := W.chart.graph_deriv_norm_le_one W.gamma W.gamma_smooth W.acceleration_bound t₀ W.speed_lower
  have hmap := costaGTPhysicalArticleMap_lipschitzOn_scaled s W.rho hs W.rho_pos W.rho_le
    W.gamma t₀ W.chart W.speed_upper hgraph
  have hρ := W.rho_pos
  have hcoeff : (Real.toNNReal (12 * s * W.rho / Real.pi) : ℝ) ≤ s := by
    rw [Real.coe_toNNReal _ (by positivity)]
    apply (div_le_iff₀ Real.pi_pos).2
    have hh := mul_le_mul_of_nonneg_left W.rho_le hs.le
    nlinarith [Real.pi_gt_three]
  have hdist (a b : CostaGTPlane) (ha : a ∈ costaGTOuterHalfSquare) (hb : b ∈ costaGTOuterHalfSquare) :
      dist (P a) (P b) / s ≤ dist a b := by
    have ht := (costaTorusProjection_lipschitz.dist_le_mul (ψ a) (ψ b))
    have hh := hmap.dist_le_mul a ha b hb
    have hPdist : dist (P a) (P b) ≤ s * dist a b := by
      rw [Subtype.dist_eq,hP a ha,hP b hb]
      exact (ht.trans (by simpa using hh)).trans (mul_le_mul_of_nonneg_right hcoeff dist_nonneg)
    exact (div_le_iff₀ hs).2 (by nlinarith)
  apply costaHolderOnWith_of_dist_bound
  intro a ha b hb
  have hk := hkernel s hs hse α hα u huδ (P 0) (P a) (P b)
    (by simpa [hcenter] using hsδ) (by simpa [hcenter] using hball a ha)
    (by simpa [hcenter] using hball b hb) (ψ a) (ψ b) (hP a ha).symm (hP b hb).symm
  rw [hread a ha,hread b hb,hcenter] at hk
  have hrpow : (dist (P a) (P b) / s) ^ (α : ℝ) ≤ dist a b ^ (α : ℝ) :=
    Real.rpow_le_rpow (div_nonneg dist_nonneg hs.le) (hdist a b ha hb) (NNReal.coe_nonneg α)
  rw [dist_eq_norm]
  calc
    _ ≤ C * (1 + ‖u‖) * (dist (P a) (P b) / s) ^ (α : ℝ) := hk
    _ ≤ (2*C) * dist a b ^ (α : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hrpow (show 0 ≤ C * (1+‖u‖) by positivity)
      have hp : 0 ≤ dist a b ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
      nlinarith [mul_nonneg (sub_nonneg.mpr hu1) hp]

end SteklovLean.Costa

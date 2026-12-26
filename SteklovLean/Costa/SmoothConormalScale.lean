module

public import SteklovLean.Costa.InducedBoundaryConormal

@[expose] public section

/-! Genuine smoothness of the induced conformal factor and normal scale. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology ContDiff Manifold Bundle
open SteklovLean.ImmersionPullbackMetric

lemma costaEuclideanTorusDifferential_chart_readout
    (q p : costaRegularTorusOpen) (hp : p ∈ (chartAt ℂ q).source) (v : ℂ) :
    mvfderiv 𝓘(ℝ, ℂ) costaEuclideanTorusMap p v =
      fderiv ℝ (costaEuclideanTorusMap ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) p) v := by
  let c := chartAt ℂ q
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) q
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hp)).mdifferentiableAt (by simp)
  have hφ := ((contMDiff_costaEuclideanTorusMap (c.symm (c p))).mdifferentiableAt (by simp)).comp (c p) hi
  have hchart := (contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp)
  have hchain : mvfderiv 𝓘(ℝ, ℂ) ((costaEuclideanTorusMap ∘ c.symm) ∘ c) p v =
      mvfderiv 𝓘(ℝ, ℂ) (costaEuclideanTorusMap ∘ c.symm) (c p)
        (mvfderiv 𝓘(ℝ, ℂ) c p v) :=
    congrArg (fun D => D v) (mfderiv_comp (g := costaEuclideanTorusMap ∘ c.symm) p hφ hchart)
  have hnear : ((costaEuclideanTorusMap ∘ c.symm) ∘ c) =ᶠ[𝓝 p] costaEuclideanTorusMap := by
    filter_upwards [c.open_source.mem_nhds hp] with r hr
    change costaEuclideanTorusMap (c.symm (c r)) = costaEuclideanTorusMap r
    rw [c.left_inv hr]
  have hread : mvfderiv 𝓘(ℝ, ℂ) ((costaEuclideanTorusMap ∘ c.symm) ∘ c) p v =
      mvfderiv 𝓘(ℝ, ℂ) costaEuclideanTorusMap p v :=
    congrArg (fun D => D v) (hnear.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, CostaAmbient)))
  rw [← hread, hchain, mvfderiv_costa_source_chart q p hp v]
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma costaConformalMetricFactor_eq_differential_norm (q : costaRegularTorusOpen) :
    costaConformalMetricFactor q = ‖mvfderiv 𝓘(ℝ, ℂ) costaEuclideanTorusMap q (1 : ℂ)‖ ^ 2 := by
  have hm := pullbackInner_costaTorus q (1 : ℂ) (1 : ℂ)
  rw [pullbackInner_apply costaTorusC2Immersion q (1 : ℂ) (1 : ℂ), real_inner_self_eq_norm_sq] at hm
  change ‖mvfderiv 𝓘(ℝ, ℂ) costaEuclideanTorusMap q (1 : ℂ)‖ ^ 2 =
    costaConformalMetricFactor q * ((1 : ℂ).re * (1 : ℂ).re + (1 : ℂ).im * (1 : ℂ).im) at hm
  simpa only [Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero] using hm.symm

set_option maxHeartbeats 1600000 in
lemma contMDiff_costaConformalMetricFactor :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ costaConformalMetricFactor := by
  intro q
  let c := chartAt ℂ q
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) q
  have hsource : q ∈ c.source := mem_chart_source ℂ q
  have hX : ContDiffAt ℝ ∞ (costaEuclideanTorusMap ∘ c.symm) (c q) :=
    ((contMDiff_costaEuclideanTorusMap (c.symm (c q))).comp (c q)
      (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hsource))).contDiffAt
  have hd := (hX.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ => (1 : ℂ)) (c q))
  have hDc := hd.contMDiffAt.comp q (contMDiffAt_of_mem_maximalAtlas hc hsource)
  have hnorm : ContDiff ℝ ∞ (fun v : CostaAmbient => ‖v‖ ^ 2) := contDiff_norm_sq ℝ
  have hcomp := hnorm.contDiffAt.contMDiffAt.comp q hDc
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hsource] with p hp
  rw [costaConformalMetricFactor_eq_differential_norm,
    costaEuclideanTorusDifferential_chart_readout q p hp (1 : ℂ)]
  rfl

def costaConformalLogFactor (q : costaRegularTorusOpen) : ℝ :=
  Real.log (Real.sqrt (costaConformalMetricFactor q))

lemma exp_costaConformalLogFactor (q : costaRegularTorusOpen) :
    Real.exp (costaConformalLogFactor q) = Real.sqrt (costaConformalMetricFactor q) :=
  Real.exp_log (Real.sqrt_pos.mpr (costaConformalMetricFactor_pos q))


lemma contMDiff_costaConformalLogFactor :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ costaConformalLogFactor := by
  intro q
  have hg : ContDiffAt ℝ ∞ (fun x : ℝ => Real.log (Real.sqrt x)) (costaConformalMetricFactor q) :=
    (Real.contDiffAt_sqrt (costaConformalMetricFactor_pos q).ne').log
      (Real.sqrt_pos.mpr (costaConformalMetricFactor_pos q)).ne'
  have hcompose : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      ((fun x : ℝ => Real.log (Real.sqrt x)) ∘ costaConformalMetricFactor) q :=
    hg.contMDiffAt.comp q (contMDiff_costaConformalMetricFactor q)
  exact hcompose

lemma costaBoundaryConormalScale_eq_exp_neg
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    costaBoundaryConormalScale hHM ε hερ q =
      Real.exp (-costaConformalLogFactor (costaPhysicalBoundaryToRegular hHM ε hερ q)) := by
  rw [Real.exp_neg, exp_costaConformalLogFactor]
  rfl

lemma contMDiff_costaBoundaryConormalScale
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (costaBoundaryConormalScale hHM ε hερ) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (costaBoundaryConormalScale hHM ε hερ)
  intro q
  let p := costaPhysicalBoundaryToRegular hHM ε hερ q
  have hfactor := (contMDiff_costaConformalMetricFactor.comp
    (contMDiff_costaPhysicalBoundaryToRegular hHM ε hε hερ)) q
  have hg : ContDiffAt ℝ ∞ (fun x : ℝ => (Real.sqrt x)⁻¹) (costaConformalMetricFactor p) :=
    (Real.contDiffAt_sqrt (costaConformalMetricFactor_pos p).ne').inv
      (Real.sqrt_pos.mpr (costaConformalMetricFactor_pos p)).ne'
  have hcompose : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      ((fun x : ℝ => (Real.sqrt x)⁻¹) ∘
        (costaConformalMetricFactor ∘ costaPhysicalBoundaryToRegular hHM ε hερ)) q :=
    hg.contMDiffAt.comp q hfactor
  exact hcompose


end SteklovLean.Costa

module

public import SteklovLean.ChartConformalLaplacian
public import SteklovLean.Costa.CoverScalarLaplacian
public import SteklovLean.Costa.IntrinsicScalarLaplacian
public import SteklovLean.Costa.SourceChartDifferential

@[expose] public section

/-! Exact equality of the actual intrinsic and covering scalar Laplacians. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Bundle Filter InnerProductSpace Laplacian
open scoped Topology Manifold Bundle ContDiff

lemma costa_scalar_source_chart_readout (q : costaRegularTorusOpen) (u : costaRegularTorusOpen → ℝ) :
    (u ∘ (chartAt ℂ q).symm) =ᶠ[𝓝 (Quotient.out (q : CostaParameterTorus))]
      costaScalarCoverReadout u := by
  have ht := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
  rw [costa_source_chart_center] at ht
  filter_upwards [(chartAt ℂ q).open_target.mem_nhds ht] with w hw
  have hp := costa_source_chart_inverse_projection q hw
  have hr : w ∈ costaRegularParameters := (mem_costaRegularTorusDomain w).mp (by
    change costaTorusProjection w ∈ costaRegularTorusDomain
    rw [← hp]
    exact ((chartAt ℂ q).symm w).property)
  change u ((chartAt ℂ q).symm w) = costaScalarCoverReadout u w
  rw [costaScalarCoverReadout, dite_eq_left hr]
  apply congrArg u
  apply Subtype.ext
  exact hp

set_option backward.isDefEq.respectTransparency false in
lemma costaIntrinsicScalarLaplacian_scaled (u : costaBoundedC2ScalarDomain) (q : costaRegularTorusOpen) :
    costaConformalMetricFactor q * costaIntrinsicScalarLaplacian u q = costaCoverScalarLaplacian u q := by
  let := costaIntrinsicRiemannianBundle
  let := costaIntrinsicContinuousRiemannianBundle
  let := costaIntrinsicContMDiffRiemannianBundle
  have h := SteklovLean.ChartConformalLaplacian.scaled_laplacian 𝓘(ℝ, ℂ)
    costaExtrinsicTangentConnection costaExtrinsicTangentConnection_metric
    costaExtrinsicTangentConnection_torsion_zero (chartAt ℂ q)
    (contMDiffOn_costa_source_chart q) (contMDiffOn_costa_source_chart_symm q)
    (fun p ↦ (costaConformalMetricFactor p)⁻¹)
    (fun p _ ↦ inv_ne_zero (ne_of_gt (costaConformalMetricFactor_pos p)))
    (costa_source_chart_conformal_metric q) Complex.orthonormalBasisOneI
    (u : costaRegularTorusOpen → ℝ) u.property.1.contMDiffOn (mem_chart_source ℂ q)
  rw [costa_source_chart_center] at h
  rw [(laplacian_congr_nhds (costa_scalar_source_chart_readout q u)).eq_of_nhds] at h
  simpa only [inv_inv, costaIntrinsicScalarLaplacian, costaCoverScalarLaplacian,
    LinearMap.coe_mk, AddHom.coe_mk] using! h


end SteklovLean.Costa

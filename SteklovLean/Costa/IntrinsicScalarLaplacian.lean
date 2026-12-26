module

public import SteklovLean.Costa.BoundedScalarDomain
public import SteklovLean.Costa.IntrinsicCompleteness
public import SteklovLean.CovariantHessian
public import SteklovLean.ImmersionExtrinsicConnection

@[expose] public section

/-! The actual metric-compatible torsion-free extrinsic connection and scalar trace-Hessian. -/
noncomputable section
namespace SteklovLean.Costa
open Manifold Bundle
open scoped Manifold Bundle ContDiff

lemma costaIntrinsicContMDiffRiemannianBundle :
    letI := costaIntrinsicRiemannianBundle
    IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ
      (fun p : costaRegularTorusOpen ↦ TangentSpace 𝓘(ℝ, ℂ) p) := by
  let := costaIntrinsicRiemannianBundle
  let g := SteklovLean.ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric costaTorusC2Immersion
  exact ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩

def costaExtrinsicTangentConnection :
    CovariantDerivative 𝓘(ℝ, ℂ) ℂ (fun p : costaRegularTorusOpen ↦ TangentSpace 𝓘(ℝ, ℂ) p) :=
  SteklovLean.ImmersionExtrinsicConnection.extrinsicTangentConnection costaTorusC2Immersion

lemma costaExtrinsicTangentConnection_torsion_zero : costaExtrinsicTangentConnection.torsion = 0 :=
  SteklovLean.ImmersionExtrinsicConnection.extrinsicTangentConnection_torsion_eq_zero costaTorusC2Immersion

lemma costaExtrinsicTangentConnection_metric :
    letI := costaIntrinsicRiemannianBundle
    SteklovLean.TangentContorsion.TangentMetricCompatible costaExtrinsicTangentConnection :=
  SteklovLean.ImmersionExtrinsicConnection.extrinsicTangentConnection_metric costaTorusC2Immersion

lemma costaBoundedC2Scalar_hasDiffGrad (u : costaBoundedC2ScalarDomain) :
    letI := costaIntrinsicRiemannianBundle
    SteklovLean.ContGrad.HasDiffGrad 𝓘(ℝ, ℂ) (u : costaRegularTorusOpen → ℝ) := by
  let := costaIntrinsicRiemannianBundle
  let := costaIntrinsicContinuousRiemannianBundle
  let := costaIntrinsicContMDiffRiemannianBundle
  exact SteklovLean.ContGrad.hasDiffGrad_of_contMDiff_two 𝓘(ℝ, ℂ) u.property.1

def costaIntrinsicScalarLaplacian : costaBoundedC2ScalarDomain →ₗ[ℝ] (costaRegularTorusOpen → ℝ) := by
  let := costaIntrinsicRiemannianBundle
  let := costaIntrinsicContinuousRiemannianBundle
  exact
    { toFun := fun u ↦ SteklovLean.CovariantHessian.laplacian 𝓘(ℝ, ℂ) costaExtrinsicTangentConnection u
      map_add' := by
        intro f g
        funext q
        exact SteklovLean.CovariantHessian.laplacian_add 𝓘(ℝ, ℂ) costaExtrinsicTangentConnection
          (costaBoundedC2Scalar_hasDiffGrad f) (costaBoundedC2Scalar_hasDiffGrad g) q
      map_smul' := by
        intro c f
        funext q
        exact SteklovLean.CovariantHessian.laplacian_smul 𝓘(ℝ, ℂ) costaExtrinsicTangentConnection
          c (costaBoundedC2Scalar_hasDiffGrad f) q }

end SteklovLean.Costa

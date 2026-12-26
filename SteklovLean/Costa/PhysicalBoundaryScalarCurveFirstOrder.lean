module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.Costa.ActualGTRobinPhysicalCurve
public import SteklovLean.Costa.UniformBoundaryHessianTrace

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Bundle
open scoped Topology ContDiff Manifold Bundle NNReal RealInnerProductSpace
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- A general smooth physical boundary field inherits uniform first-order
estimates along the actual article boundary curve from a scaled arclength
Hölder estimate. The field and both bounds remain explicit. -/
theorem costaPhysicalBoundary_scalar_firstOrder_article_curve
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ y : ℂ, ‖y‖ = 1 →
      ∃ hn : ε < costaBoundaryNormalRadius H,
      letI := costaPhysicalBoundaryChartedSpace H ε hε (hn.trans_le (costaBoundaryNormalRadius_le H))
      letI := costaPhysicalBoundary_isManifold H ε hε (hn.trans_le (costaBoundaryNormalRadius_le H))
      ∃ radius : ℝ → ℝ, ContDiff ℝ ∞ radius ∧
        (∀ t : ℝ, radius t ∈ Ioo (1 / 2) (3 / 2) ∧
          ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖ε • (radius t • saddleUnitCircleDirection y t)‖ ^ 2 +
            saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t)) ^ 2 = ε ^ 2) ∧
        ContDiff ℝ ∞ (saddleRescaledBoundaryArticleCoordinate ε radius y) ∧
        ∃ hfront : ∀ t : ℝ, costaTorusProjection
          (omega + ((ε / Real.pi : ℝ) : ℂ) *
            saddleRescaledBoundaryArticleCoordinate ε radius y t) ∈
            frontier (costaPhysicalHoleDomain ε),
        ∀ (g G : C(CostaPhysicalHoleBoundary ε,ℝ)) (M R : ℝ), 0 ≤ R →
          ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g →
          (∀ q, costaBoundaryArclengthDerivative H ε hε hn g q = G q) →
          MemHolder α G → ε * costaScaledHolderSize ε α G ≤ R → ‖g‖ ≤ M →
          let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) *
            saddleRescaledBoundaryArticleCoordinate ε radius y t
          let q := costaPhysicalHoleFrontierCurve ε z hfront
          let b : ℝ → ℝ := fun t => g (q t)
          (∀ t, |b t| ≤ M) ∧ (∀ t, |deriv b t| ≤ 2*R) ∧
            ∀ t u, |deriv b t - deriv b u| ≤ 8*R*|t-u|^(α:ℝ) := by
  obtain ⟨δ,hδ,hgeom⟩ := costaPhysicalHoleBoundary_article_curve_speed_controls H α hα
  refine ⟨δ,hδ,?_⟩
  intro ε hε he y hy
  obtain ⟨hn,radius,hradius,hspec,hcurve,hfront,hnormal,hqLip,hchainAll,hspeedHolder,hspeed⟩ :=
    hgeom ε hε he y hy
  letI := costaPhysicalBoundaryChartedSpace H ε hε (hn.trans_le (costaBoundaryNormalRadius_le H))
  letI := costaPhysicalBoundary_isManifold H ε hε (hn.trans_le (costaBoundaryNormalRadius_le H))
  refine ⟨hn,radius,hradius,hspec,hcurve,hfront,?_⟩
  intro g G M R hR hgreg hderiv mG hGsize hgSup z q b
  let F : CostaPhysicalHoleBoundary ε → ℝ := g
  let d : CostaPhysicalHoleBoundary ε → ℝ := costaBoundaryArclengthDerivative H ε hε hn F
  have hd : d = G := by
    funext q
    exact hderiv q
  have hDsup : ε * ‖G‖ ≤ R := by
    unfold costaScaledHolderSize at hGsize
    nlinarith [mul_nonneg hε.le (mul_nonneg (Real.rpow_nonneg hε.le (α : ℝ)) (NNReal.coe_nonneg (nnHolderNorm α G)))]
  have hDholder : ε ^ (1 + (α:ℝ)) * (nnHolderNorm α d : ℝ) ≤ R := by
    rw [hd]
    unfold costaScaledHolderSize at hGsize
    rw [Real.rpow_add hε,Real.rpow_one]
    nlinarith [mul_nonneg hε.le (norm_nonneg G)]
  let z : ℝ → ℂ := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) *
    saddleRescaledBoundaryArticleCoordinate ε radius y t
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  let speed : ℝ → ℝ := fun t => ‖deriv z t‖
  let B : ℝ → ℝ := fun t => F (q t)
  have hDsup' : ∀ x ∈ (Set.univ : Set ℝ), ε * |d (q x)| ≤ R := by
    intro x _
    rw [hd,← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (G.norm_coe_le_norm _) hε.le).trans hDsup
  have hratio : ε / Real.pi ≤ ε := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hspeedPair : ∀ x ∈ (Set.univ : Set ℝ), |speed x| ≤ 2 * ε := by
    intro x _
    rw [abs_of_nonneg (norm_nonneg _)]
    calc
      ‖deriv z x‖ ≤ 2 * (ε / Real.pi) := by simpa [z] using hspeed x
      _ ≤ 2 * ε := mul_le_mul_of_nonneg_left hratio (by norm_num)
  have hspeedCoeff : ((Real.toNNReal (ε / Real.pi) * (4 : NNReal) : NNReal) : ℝ) ≤ 4 * ε := by
    rw [NNReal.coe_mul,Real.coe_toNNReal (ε / Real.pi) (by positivity)]
    norm_num only [NNReal.coe_ofNat]
    nlinarith [hratio]
  have hspeedPairHolder : ∀ x ∈ (Set.univ : Set ℝ), ∀ y ∈ (Set.univ : Set ℝ),
      |speed x - speed y| ≤ 4 * ε * |x - y| ^ (α:ℝ) := by
    intro x _ y _
    have hpoint := hspeedHolder.dist_le x y
    change |speed x - speed y| ≤ _ at hpoint
    exact hpoint.trans (mul_le_mul_of_nonneg_right hspeedCoeff (Real.rpow_nonneg (abs_nonneg _) _))
  have hchain : ∀ x ∈ (Set.univ : Set ℝ), deriv B x = d (q x) * speed x := by
    intro x _
    simpa [B,F,d,q,speed,z] using hchainAll F (hgreg.of_le (by simp)) x
  have ht := costaActualRobinBoundaryData_derivative_transport_of_holder_norm
    H ε hε hn (Set.univ : Set ℝ) α hα R R 2 4 hR hR F q speed B
    hDsup' (by change MemHolder α d; rw [hd]; exact mG) hDholder hqLip hspeedPair hspeedPairHolder hchain
  refine ⟨?_,?_,?_⟩
  · intro t
    rw [← Real.norm_eq_abs]
    exact (g.norm_coe_le_norm _).trans hgSup
  · intro t
    exact ht.1 t (Set.mem_univ t)
  · intro t u
    have h := ht.2 t (Set.mem_univ t) u (Set.mem_univ u)
    convert h using 1 <;> ring

end SteklovLean.Costa

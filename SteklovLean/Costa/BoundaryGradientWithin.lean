module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Costa.ActualGTBoundaryPullback

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter
open scoped Topology NNReal

/-- The Hessian trace curried as the derivative of the gradient field. -/
def costaGTHessianCurry
    (H : CostaGTPlane [×2]→L[ℝ] ℝ) : CostaGTPlane →L[ℝ] (CostaGTPlane →L[ℝ] ℝ) :=
  (continuousMultilinearCurryFin1 ℝ CostaGTPlane ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp H.curryLeft

/-- Currying the Hessian is itself a bounded linear operation. -/
def costaGTHessianCurryMap :
    (CostaGTPlane [×2]→L[ℝ] ℝ) →L[ℝ] (CostaGTPlane →L[ℝ] (CostaGTPlane →L[ℝ] ℝ)) :=
  ((ContinuousLinearMap.compL ℝ CostaGTPlane (CostaGTPlane [×1]→L[ℝ] ℝ) (CostaGTPlane →L[ℝ] ℝ))
    (continuousMultilinearCurryFin1 ℝ CostaGTPlane ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

theorem costaGTHessianCurryMap_apply (H : CostaGTPlane [×2]→L[ℝ] ℝ) :
    costaGTHessianCurryMap H = costaGTHessianCurry H := rfl

theorem costaGTHessianCurry_apply (H : CostaGTPlane [×2]→L[ℝ] ℝ) (v w : CostaGTPlane) :
    costaGTHessianCurry H v w = H ![v,w] := by
  simp [costaGTHessianCurry,continuousMultilinearCurryFin1_apply]

/-- The continuous one-sided Hessian trace is the within-derivative of the
entire gradient field on the closed square, not only of its boundary slices. -/
theorem costaGTFlatObliqueProblem_gradient_hasFDerivWithinAt
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) :
    HasFDerivWithinAt P.solutionGradient (costaGTHessianCurry (P.solutionHessian z))
      costaGTOuterHalfSquare z := by
  let S := costaGTOuterHalfSquareInterior
  let D : CostaGTPlane → (CostaGTPlane →L[ℝ] (CostaGTPlane →L[ℝ] ℝ)) :=
    fun z => costaGTHessianCurryMap (P.solutionHessian z)
  have hclosure : closure S = costaGTOuterHalfSquare := costaGTOuterHalfSquareInterior_closure
  have hopen : IsOpen S := isOpen_interior
  have hconv : Convex ℝ S := costaGTOuterHalfSquare_convex.interior
  have hdiff (w : CostaGTPlane) (hw : w ∈ S) : HasFDerivAt P.solutionGradient (D w) w := by
    have hc := P.solution_regular_interior.contDiffAt (hopen.mem_nhds hw)
    have hlocal : P.solutionGradient =ᶠ[𝓝 w] fderiv ℝ P.solution := by
      filter_upwards [hopen.mem_nhds hw] with y hy
      exact P.solution_gradient_eq_fderiv y hy
    have hd : DifferentiableAt ℝ (fderiv ℝ P.solution) w :=
      (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have he : fderiv ℝ (fderiv ℝ P.solution) w = D w := by
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro u
      rw [show D w v u = P.solutionHessian w ![v,u] from by
        simp [D,costaGTHessianCurryMap_apply,costaGTHessianCurry_apply]]
      rw [P.solution_hessian_eq_iteratedFDeriv w hw]
      simp [iteratedFDeriv_two_apply]
    rw [← he]
    exact hd.hasFDerivAt.congr_of_eventuallyEq hlocal
  have hcontD : ContinuousOn D costaGTOuterHalfSquare :=
    costaGTHessianCurryMap.continuous.comp_continuousOn P.solution_hessian_continuous
  have hdiff' : DifferentiableOn ℝ P.solutionGradient S :=
    fun w hw => (hdiff w hw).differentiableAt.differentiableWithinAt
  have hcont : ∀ w ∈ closure S, ContinuousWithinAt P.solutionGradient S w := by
    intro w hw
    exact (P.solution_gradient_continuous w (hclosure ▸ hw)).mono (by rw [← hclosure]; exact subset_closure)
  have hlimD : Tendsto D (𝓝[S] z) (𝓝 (D z)) :=
    (hcontD z hz).mono (by rw [← hclosure]; exact subset_closure)
  have heq : (fun w => fderiv ℝ P.solutionGradient w) =ᶠ[𝓝[S] z] D := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hdiff w hw).fderiv
  have hlim : Tendsto (fun w => fderiv ℝ P.solutionGradient w) (𝓝[S] z) (𝓝 (D z)) := hlimD.congr' heq.symm
  have h := hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff' hconv hopen hcont hlim
  rw [hclosure] at h
  simpa [D,costaGTHessianCurryMap_apply] using h

/-- Currying does not increase the Hessian norm. -/
theorem costaGTHessianCurry_norm_le (H : CostaGTPlane [×2]→L[ℝ] ℝ) :
    ‖costaGTHessianCurry H‖ ≤ ‖H‖ := by
  unfold costaGTHessianCurry
  calc
    _ ≤ ‖(continuousMultilinearCurryFin1 ℝ CostaGTPlane ℝ).toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖H.curryLeft‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖H.curryLeft‖ := by
      have hi : ‖(continuousMultilinearCurryFin1 ℝ CostaGTPlane ℝ).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
        (continuousMultilinearCurryFin1 ℝ CostaGTPlane ℝ).toLinearIsometry.norm_toContinuousLinearMap_le
      nlinarith [norm_nonneg H.curryLeft]
    _ = ‖H‖ := by rw [ContinuousMultilinearMap.curryLeft_norm,one_mul]


/-- The recorded one-sided gradient is the within-derivative of the solution
on the entire closed half-square. -/
theorem costaGTFlatObliqueProblem_solution_hasFDerivWithinAt
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) :
    HasFDerivWithinAt P.solution (P.solutionGradient z) costaGTOuterHalfSquare z := by
  let S := costaGTOuterHalfSquareInterior
  have hclosure : closure S = costaGTOuterHalfSquare := costaGTOuterHalfSquareInterior_closure
  have hopen : IsOpen S := isOpen_interior
  have hconv : Convex ℝ S := costaGTOuterHalfSquare_convex.interior
  have hdiff (w : CostaGTPlane) (hw : w ∈ S) : HasFDerivAt P.solution (P.solutionGradient w) w := by
    have hc := P.solution_regular_interior.contDiffAt (hopen.mem_nhds hw)
    rw [P.solution_gradient_eq_fderiv w hw]
    exact (hc.differentiableAt (by norm_num)).hasFDerivAt
  have hdiff' : DifferentiableOn ℝ P.solution S :=
    fun w hw => (hdiff w hw).differentiableAt.differentiableWithinAt
  have hcont : ∀ w ∈ closure S, ContinuousWithinAt P.solution S w := by
    intro w hw
    exact (P.solution_continuous w (hclosure ▸ hw)).mono (by rw [← hclosure]; exact subset_closure)
  have hlimD : Tendsto P.solutionGradient (𝓝[S] z) (𝓝 (P.solutionGradient z)) :=
    (P.solution_gradient_continuous z hz).mono (by rw [← hclosure]; exact subset_closure)
  have heq : (fun w => fderiv ℝ P.solution w) =ᶠ[𝓝[S] z] P.solutionGradient := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (hdiff w hw).fderiv
  have hlim : Tendsto (fun w => fderiv ℝ P.solution w) (𝓝[S] z) (𝓝 (P.solutionGradient z)) := hlimD.congr' heq.symm
  have h := hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff' hconv hopen hcont hlim
  rwa [hclosure] at h


end SteklovLean.Costa

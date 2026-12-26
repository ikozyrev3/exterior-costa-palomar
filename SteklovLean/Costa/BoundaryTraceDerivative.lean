module

public import SteklovLean.Costa.ActualGTBoundaryPullback
public import SteklovLean.Costa.BoundaryDifferenceSourceDerivative

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter
open scoped Topology

/-- A function with a continuous one-sided derivative trace has the
corresponding tangential derivative on the open boundary segment. The proof
uses only the interior derivative and continuity up to the closed face. -/
theorem costaGTBoundaryTrace_hasDerivAt
    (f : CostaGTPlane → ℝ) (D : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ)
    (hf : ContinuousOn f costaGTOuterHalfSquare)
    (hD : ContinuousOn D costaGTOuterHalfSquare)
    (hder : ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt f (D z) z)
    (x : ℝ) (hx : x ∈ costaGTBoundaryIntervalInterior) :
    HasDerivAt (fun t => f (t,0)) (D (x,0) (1,0)) x := by
  let S := costaGTOuterHalfSquareInterior
  let q : CostaGTPlane := (x,0)
  have hclosure : closure S = costaGTOuterHalfSquare := costaGTOuterHalfSquareInterior_closure
  have hopen : IsOpen S := isOpen_interior
  have hconv : Convex ℝ S := costaGTOuterHalfSquare_convex.interior
  have hq : q ∈ costaGTOuterHalfSquare := ⟨interior_subset hx,by norm_num [costaGTOuterHalfSquare]⟩
  have hdiff : DifferentiableOn ℝ f S := fun z hz => (hder z hz).differentiableAt.differentiableWithinAt
  have hcont : ∀ y ∈ closure S, ContinuousWithinAt f S y := by
    intro y hy
    have hy' : y ∈ costaGTOuterHalfSquare := hclosure ▸ hy
    exact (hf y hy').mono (by rw [← hclosure]; exact subset_closure)
  have hlimD : Tendsto D (𝓝[S] q) (𝓝 (D q)) :=
    (hD q hq).mono (by rw [← hclosure]; exact subset_closure)
  have heq : (fun y => fderiv ℝ f y) =ᶠ[𝓝[S] q] D := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hder y hy).fderiv
  have hlim : Tendsto (fun y => fderiv ℝ f y) (𝓝[S] q) (𝓝 (D q)) := hlimD.congr' heq.symm
  have hwithin : HasFDerivWithinAt f (D q) costaGTOuterHalfSquare q := by
    rw [← hclosure]
    exact hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff hconv hopen hcont hlim
  have hline : HasDerivAt (fun t : ℝ => (t,0)) ((1,0) : CostaGTPlane) x := by
    simpa using (hasDerivAt_id x).prodMk (hasDerivAt_const x (0:ℝ))
  have hmem : ∀ᶠ t : ℝ in 𝓝 x, (t,0) ∈ costaGTOuterHalfSquare := by
    filter_upwards [(isOpen_interior.mem_nhds hx)] with t ht
    exact ⟨interior_subset ht,by norm_num [costaGTOuterHalfSquare]⟩
  exact hwithin.comp_hasDerivAt x hline hmem

/-- Every tangential derivative of the one-sided gradient trace equals the
corresponding continuous Hessian trace. This follows from the Schauder
problem data alone; no extra boundary differentiability is assumed. -/
theorem costaGTFlatObliqueProblem_boundaryGradient_hasDerivAt
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (v : CostaGTPlane) (x : ℝ) (hx : x ∈ costaGTBoundaryIntervalInterior) :
    HasDerivAt (fun t => P.solutionGradient (t,0) v)
      (P.solutionHessian (x,0) ![(1,0),v]) x := by
  let L : (CostaGTPlane [×1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (continuousMultilinearCurryFin1 ℝ CostaGTPlane ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let Amap : (CostaGTPlane [×2]→L[ℝ] ℝ) →L[ℝ] (CostaGTPlane →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ CostaGTPlane (CostaGTPlane [×1]→L[ℝ] ℝ) ℝ) L).comp
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let f : CostaGTPlane → ℝ := fun z => P.solutionGradient z v
  let D : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ := fun z => Amap (P.solutionHessian z)
  have hslice (z w : CostaGTPlane) : D z w = P.solutionHessian z ![w,v] := by
    simp [D,Amap,L,continuousMultilinearCurryFin1_apply]
  have hf : ContinuousOn f costaGTOuterHalfSquare := by
    exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn P.solution_gradient_continuous)
  have hD : ContinuousOn D costaGTOuterHalfSquare := Amap.continuous.comp_continuousOn P.solution_hessian_continuous
  have hopen : IsOpen costaGTOuterHalfSquareInterior := isOpen_interior
  have hder (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquareInterior) : HasFDerivAt f (D z) z := by
    have hC2 := P.solution_regular_interior.contDiffAt (hopen.mem_nhds hz)
    have hlocal : f =ᶠ[𝓝 z] (fun y => fderiv ℝ P.solution y v) := by
      filter_upwards [hopen.mem_nhds hz] with y hy
      exact congrArg (fun G : CostaGTPlane →L[ℝ] ℝ => G v) (P.solution_gradient_eq_fderiv y hy)
    have hd : DifferentiableAt ℝ (fun y => fderiv ℝ P.solution y v) z :=
      ((hC2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const v)
    have he : fderiv ℝ (fun y => fderiv ℝ P.solution y v) z = D z := by
      apply ContinuousLinearMap.ext
      intro w
      rw [hessian_slice_eq_iteratedFDeriv_two hC2 w v, ← P.solution_hessian_eq_iteratedFDeriv z hz]
      exact (hslice z w).symm
    rw [← he]
    exact hd.hasFDerivAt.congr_of_eventuallyEq hlocal
  have h := costaGTBoundaryTrace_hasDerivAt f D hf hD hder x hx
  simpa only [f,hslice] using h

/-- On the fixed inner segment the derivative of the quotient boundary
forcing is expressed entirely through the given Hessian trace. Only
smoothness of the two oblique coefficients remains to be supplied. -/
theorem costaGTTangentialDifferenceBoundarySource_inner_hessian_formula
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h x : ℝ) (hh : |h| ≤ 1/128) (hx : x ∈ Icc (-(1/64:ℝ)) (1/64))
    (hb10 : DifferentiableAt ℝ P.beta1 x) (hb11 : DifferentiableAt ℝ P.beta1 (x+h))
    (hb20 : DifferentiableAt ℝ P.beta2 x) (hb21 : DifferentiableAt ℝ P.beta2 (x+h)) :
    HasDerivAt (costaGTTangentialDifferenceBoundarySource K P h)
      (costaGTBoundaryDifference h (deriv P.boundaryData) x -
        (costaGTBoundaryDifference h (deriv P.beta1) x * P.solutionGradient (x+h,0) (1,0) +
          costaGTBoundaryDifference h P.beta1 x * P.solutionHessian (x+h,0) ![(1,0),(1,0)]) -
        (costaGTBoundaryDifference h (deriv P.beta2) x * P.solutionGradient (x+h,0) (0,1) +
          costaGTBoundaryDifference h P.beta2 x * P.solutionHessian (x+h,0) ![(1,0),(0,1)])) x := by
  have hh' := abs_le.mp hh
  have hx1 : x+h ∈ costaGTBoundaryIntervalInterior := by
    change x+h ∈ interior (Icc (-(1/32:ℝ)) (1/32))
    exact mem_interior_iff_mem_nhds.mpr (Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2]))
  have h1 := costaGTFlatObliqueProblem_boundaryGradient_hasDerivAt K P (1,0) (x+h) hx1
  have h2 := costaGTFlatObliqueProblem_boundaryGradient_hasDerivAt K P (0,1) (x+h) hx1
  have h := costaGTTangentialDifferenceBoundarySource_inner_hasDerivAt K P h x hh hx
    hb10 hb11 hb20 hb21 h1.differentiableAt h2.differentiableAt
  simpa only [h1.deriv,h2.deriv] using h

/-- The derivative formula uses the already supplied continuous boundary
source-derivative trace rather than the ambient `deriv` operation. -/
theorem costaGTTangentialDifferenceBoundarySource_inner_traced_formula
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h x : ℝ) (hh : |h| ≤ 1/128) (hx : x ∈ Icc (-(1/64:ℝ)) (1/64))
    (hb10 : DifferentiableAt ℝ P.beta1 x) (hb11 : DifferentiableAt ℝ P.beta1 (x+h))
    (hb20 : DifferentiableAt ℝ P.beta2 x) (hb21 : DifferentiableAt ℝ P.beta2 (x+h)) :
    HasDerivAt (costaGTTangentialDifferenceBoundarySource K P h)
      (costaGTBoundaryDifference h P.boundaryDerivative x -
        (costaGTBoundaryDifference h (deriv P.beta1) x * P.solutionGradient (x+h,0) (1,0) +
          costaGTBoundaryDifference h P.beta1 x * P.solutionHessian (x+h,0) ![(1,0),(1,0)]) -
        (costaGTBoundaryDifference h (deriv P.beta2) x * P.solutionGradient (x+h,0) (0,1) +
          costaGTBoundaryDifference h P.beta2 x * P.solutionHessian (x+h,0) ![(1,0),(0,1)])) x := by
  have hh' := abs_le.mp hh
  have hx0 : x ∈ costaGTBoundaryIntervalInterior := by
    change x ∈ interior (Icc (-(1/32:ℝ)) (1/32))
    exact mem_interior_iff_mem_nhds.mpr (Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2]))
  have hx1 : x+h ∈ costaGTBoundaryIntervalInterior := by
    change x+h ∈ interior (Icc (-(1/32:ℝ)) (1/32))
    exact mem_interior_iff_mem_nhds.mpr (Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2]))
  have heq : costaGTBoundaryDifference h (deriv P.boundaryData) x =
      costaGTBoundaryDifference h P.boundaryDerivative x := by
    simp [costaGTBoundaryDifference, P.boundary_derivative_eq_deriv x hx0,
      P.boundary_derivative_eq_deriv (x+h) hx1]
  have h := costaGTTangentialDifferenceBoundarySource_inner_hessian_formula K P h x hh hx hb10 hb11 hb20 hb21
  rw [heq] at h
  exact h

end SteklovLean.Costa

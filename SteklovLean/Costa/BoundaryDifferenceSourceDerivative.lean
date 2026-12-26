module

public import SteklovLean.Costa.BoundaryDifferenceOverlap

@[expose] public section

/-! Tangential derivatives of the explicit quotient boundary forcing. The
coefficient and trace differentiability hypotheses are displayed; their
verification for the actual Costa boundary is a separate obligation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SteklovLean.Costa
open Set

/-- Tangential differentiation commutes exactly with a finite difference
when both endpoint derivatives exist. -/
theorem costaGTBoundaryDifference_hasDerivAt (h x : ℝ) (f : ℝ → ℝ)
    (h0 : DifferentiableAt ℝ f x) (h1 : DifferentiableAt ℝ f (x+h)) :
    HasDerivAt (costaGTBoundaryDifference h f)
      (costaGTBoundaryDifference h (deriv f) x) x := by
  have hshift : HasDerivAt (fun t : ℝ => t+h) 1 x := by
    simpa using (hasDerivAt_id x).add_const h
  have hd := ((h1.hasDerivAt.comp x hshift).sub h0.hasDerivAt).const_mul h⁻¹
  change HasDerivAt (fun t : ℝ => h⁻¹ * (f (t+h) - f t)) _ x
  simpa only [costaGTBoundaryDifference, mul_one, Function.comp_apply, Pi.sub_apply] using hd

/-- Exact first tangential derivative of the inhomogeneous oblique datum for
the difference quotient, including the shifted gradient-trace derivatives. -/
theorem costaGTTangentialDifferenceBoundarySource_hasDerivAt
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h x : ℝ)
    (hg0 : DifferentiableAt ℝ P.boundaryData x)
    (hg1 : DifferentiableAt ℝ P.boundaryData (x+h))
    (hb10 : DifferentiableAt ℝ P.beta1 x) (hb11 : DifferentiableAt ℝ P.beta1 (x+h))
    (hb20 : DifferentiableAt ℝ P.beta2 x) (hb21 : DifferentiableAt ℝ P.beta2 (x+h))
    (hG1 : DifferentiableAt ℝ (fun t => P.solutionGradient (t,0) (1,0)) (x+h))
    (hG2 : DifferentiableAt ℝ (fun t => P.solutionGradient (t,0) (0,1)) (x+h)) :
    HasDerivAt (costaGTTangentialDifferenceBoundarySource K P h)
      (costaGTBoundaryDifference h (deriv P.boundaryData) x -
        (costaGTBoundaryDifference h (deriv P.beta1) x * P.solutionGradient (x+h,0) (1,0) +
          costaGTBoundaryDifference h P.beta1 x *
            deriv (fun t => P.solutionGradient (t,0) (1,0)) (x+h)) -
        (costaGTBoundaryDifference h (deriv P.beta2) x * P.solutionGradient (x+h,0) (0,1) +
          costaGTBoundaryDifference h P.beta2 x *
            deriv (fun t => P.solutionGradient (t,0) (0,1)) (x+h))) x := by
  have hshift : HasDerivAt (fun t : ℝ => t+h) 1 x := by
    simpa using (hasDerivAt_id x).add_const h
  have hg := costaGTBoundaryDifference_hasDerivAt h x P.boundaryData hg0 hg1
  have hb1 := costaGTBoundaryDifference_hasDerivAt h x P.beta1 hb10 hb11
  have hb2 := costaGTBoundaryDifference_hasDerivAt h x P.beta2 hb20 hb21
  have h1 := hG1.hasDerivAt.comp x hshift
  have h2 := hG2.hasDerivAt.comp x hshift
  have he := (hg.sub (hb1.mul h1)).sub (hb2.mul h2)
  change HasDerivAt (fun t : ℝ => costaGTBoundaryDifference h P.boundaryData t -
    costaGTBoundaryDifference h P.beta1 t * P.solutionGradient (t+h,0) (1,0) -
    costaGTBoundaryDifference h P.beta2 t * P.solutionGradient (t+h,0) (0,1)) _ x
  convert he using 1 <;> simp [Function.comp_def]
  funext t
  rfl

/-- The boundary datum of an existing Schauder problem is differentiable at
both ends of every allowed shift from the fixed inner boundary segment. -/
theorem costaGTFlatObliqueProblem_boundaryData_shift_differentiable
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h x : ℝ) (hh : |h| ≤ 1/128) (hx : x ∈ Icc (-(1/64:ℝ)) (1/64)) :
    DifferentiableAt ℝ P.boundaryData x ∧ DifferentiableAt ℝ P.boundaryData (x+h) := by
  have hh' := abs_le.mp hh
  rcases hx with ⟨hl,hr⟩
  have hx0 : x ∈ costaGTBoundaryIntervalInterior := by
    change x ∈ interior (Icc (-(1/32:ℝ)) (1/32))
    exact mem_interior_iff_mem_nhds.mpr (Icc_mem_nhds (by linarith) (by linarith))
  have hx1 : x+h ∈ costaGTBoundaryIntervalInterior := by
    change x+h ∈ interior (Icc (-(1/32:ℝ)) (1/32))
    exact mem_interior_iff_mem_nhds.mpr (Icc_mem_nhds (by linarith) (by linarith))
  have hopen : IsOpen costaGTBoundaryIntervalInterior := isOpen_interior
  exact ⟨(P.boundary_regular_interior.contDiffAt (hopen.mem_nhds hx0)).differentiableAt (by norm_num),
    (P.boundary_regular_interior.contDiffAt (hopen.mem_nhds hx1)).differentiableAt (by norm_num)⟩

/-- On the fixed inner boundary, differentiability of the original datum is
a consequence of the Schauder problem; only the two oblique coefficients and
the shifted gradient traces require additional differentiability. -/
theorem costaGTTangentialDifferenceBoundarySource_inner_hasDerivAt
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h x : ℝ) (hh : |h| ≤ 1/128) (hx : x ∈ Icc (-(1/64:ℝ)) (1/64))
    (hb10 : DifferentiableAt ℝ P.beta1 x) (hb11 : DifferentiableAt ℝ P.beta1 (x+h))
    (hb20 : DifferentiableAt ℝ P.beta2 x) (hb21 : DifferentiableAt ℝ P.beta2 (x+h))
    (hG1 : DifferentiableAt ℝ (fun t => P.solutionGradient (t,0) (1,0)) (x+h))
    (hG2 : DifferentiableAt ℝ (fun t => P.solutionGradient (t,0) (0,1)) (x+h)) :
    HasDerivAt (costaGTTangentialDifferenceBoundarySource K P h)
      (costaGTBoundaryDifference h (deriv P.boundaryData) x -
        (costaGTBoundaryDifference h (deriv P.beta1) x * P.solutionGradient (x+h,0) (1,0) +
          costaGTBoundaryDifference h P.beta1 x *
            deriv (fun t => P.solutionGradient (t,0) (1,0)) (x+h)) -
        (costaGTBoundaryDifference h (deriv P.beta2) x * P.solutionGradient (x+h,0) (0,1) +
          costaGTBoundaryDifference h P.beta2 x *
            deriv (fun t => P.solutionGradient (t,0) (0,1)) (x+h))) x := by
  obtain ⟨hg0,hg1⟩ := costaGTFlatObliqueProblem_boundaryData_shift_differentiable K P h x hh hx
  exact costaGTTangentialDifferenceBoundarySource_hasDerivAt K P h x hg0 hg1 hb10 hb11 hb20 hb21 hG1 hG2

end SteklovLean.Costa

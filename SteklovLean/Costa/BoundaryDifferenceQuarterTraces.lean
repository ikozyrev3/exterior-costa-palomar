module

public import SteklovLean.Costa.BoundaryDifferenceQuarterRescale
public import SteklovLean.Costa.BoundaryDifferenceRescaledTraces
public import SteklovLean.Costa.HolderClass

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped ContDiff Topology

/-- Quotient value and continuous one-sided jets in the standard-size chart. -/
def costaGTQuarterRescaledDifferenceValue (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (h : ℝ) (z : CostaGTPlane) : ℝ :=
  costaGTTangentialDifference h P.solution (costaGTSpatialDilation (1/4) z)

def costaGTQuarterRescaledDifferenceGradient (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (h : ℝ) (z : CostaGTPlane) : CostaGTPlane →L[ℝ] ℝ :=
  (1/4:ℝ) • costaGTTangentialDifferenceGradient h P.solutionGradient (costaGTSpatialDilation (1/4) z)

def costaGTQuarterRescaledDifferenceHessian (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) (h : ℝ) (z : CostaGTPlane) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ :=
  (1/4:ℝ)^2 • costaGTTangentialDifferenceHessian h P.solutionHessian (costaGTSpatialDilation (1/4) z)

/-- All three rescaled quotient traces are continuous on the full closed
standard square, including the physical boundary. -/
theorem costaGTQuarterRescaledDifference_traces_continuous
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h : ℝ) (hh : |h| ≤ 1/128) :
    ContinuousOn (costaGTQuarterRescaledDifferenceValue K P h) costaGTOuterHalfSquare ∧
    ContinuousOn (costaGTQuarterRescaledDifferenceGradient K P h) costaGTOuterHalfSquare ∧
    ContinuousOn (costaGTQuarterRescaledDifferenceHessian K P h) costaGTOuterHalfSquare := by
  obtain ⟨hv,hg,hH,_,_,_⟩ := costaGTFlatObliqueProblem_fixed_tangentialDifference K P h hh
  have hd : Continuous (costaGTSpatialDilation (1/4)) := by unfold costaGTSpatialDilation; fun_prop
  have hm := costaGTQuarterDilation_outer_to_inner
  refine ⟨?_,?_,?_⟩
  · exact hv.comp hd.continuousOn hm
  · exact (hg.comp hd.continuousOn hm).const_smul (1/4:ℝ)
  · exact (hH.comp hd.continuousOn hm).const_smul ((1/4:ℝ)^2)

/-- The difference of two shifts of a Hölder Hessian is Hölder. The constant
depends on the step; it enters no estimate. -/
theorem costaGTQuarterRescaledDifference_hessian_holder
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h : ℝ) (hh : |h| ≤ 1/128) :
    ∃ A : NNReal, HolderOnWith A K.alpha (costaGTQuarterRescaledDifferenceHessian K P h)
      costaGTOuterHalfSquare := by
  have hP := HolderClass.of_holder outerSquare_compact K.alpha_pos P.solution_hessian_holder
  have hl : LipschitzWith 1 (costaGTSpatialDilation (1/4)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist ((1/4:ℝ) • x) ((1/4:ℝ) • y) ≤ _
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have := dist_nonneg (x := x) (y := y)
    simp only [NNReal.coe_one]
    linarith
  have hs : LipschitzWith 1 (costaGTTangentialShift h) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist (x+(h,0)) (y+(h,0)) ≤ _
    rw [dist_add_right,NNReal.coe_one,one_mul]
  have ho := costaGTInnerHalfSquare_tangential_overlap h hh
  have h0 := hP.comp (φ := costaGTSpatialDilation (1/4)) (U := costaGTOuterHalfSquare)
    hl.lipschitzOnWith (fun z hz => (ho (costaGTQuarterDilation_outer_to_inner hz)).1)
  have h1 := hP.comp (φ := costaGTTangentialShift h ∘ costaGTSpatialDilation (1/4))
    (U := costaGTOuterHalfSquare) (hs.comp hl).lipschitzOnWith
    (fun z hz => (ho (costaGTQuarterDilation_outer_to_inner hz)).2)
  refine (((h1.add (h0.const_smul (-1))).const_smul h⁻¹).const_smul ((1/4:ℝ)^2)).congr
    (fun z _ => ?_) |>.holder
  simp only [costaGTQuarterRescaledDifferenceHessian,costaGTTangentialDifferenceHessian,
    Function.comp_apply,neg_one_smul,sub_eq_add_neg]

/-- The rescaled gradient trace is the genuine derivative at each interior
point of the standard square. -/
theorem costaGTQuarterRescaledDifference_gradient_eq_fderiv
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h : ℝ) (hh : |h| ≤ 1/128) (z : CostaGTPlane)
    (hz : z ∈ costaGTOuterHalfSquareInterior) :
    fderiv ℝ (costaGTQuarterRescaledDifferenceValue K P h) z = costaGTQuarterRescaledDifferenceGradient K P h z := by
  let r : ℝ := 1/4
  let y := costaGTSpatialDilation r z
  have hy : y ∈ interior costaGTInnerHalfSquare := costaGTQuarterDilation_outerInterior_to_innerInterior hz
  obtain ⟨_,_,_,hjet,_,_⟩ := costaGTFlatObliqueProblem_fixed_tangentialDifference K P h hh
  have hmatch := (hjet y hy).1
  obtain ⟨hy0,hy1⟩ := costaGTInnerHalfSquareInterior_tangential_overlap h hh hy
  have hopen : IsOpen costaGTOuterHalfSquareInterior := isOpen_interior
  have h0 : ContDiffAt ℝ 2 P.solution y := P.solution_regular_interior.contDiffAt (hopen.mem_nhds hy0)
  have h1 : ContDiffAt ℝ 2 P.solution (costaGTTangentialShift h y) :=
    P.solution_regular_interior.contDiffAt (hopen.mem_nhds hy1)
  have ht : ContDiffAt ℝ 2 (costaGTTangentialShift h) y := by unfold costaGTTangentialShift; fun_prop
  have hw : ContDiffAt ℝ 2 (costaGTTangentialDifference h P.solution) y := by
    change ContDiffAt ℝ 2 (fun z => h⁻¹ * ((P.solution ∘ costaGTTangentialShift h) z - P.solution z)) y
    exact contDiffAt_const.mul ((h1.comp y ht).sub h0)
  have hd : HasFDerivAt (costaGTSpatialDilation r) (r • ContinuousLinearMap.id ℝ CostaGTPlane) z := by
    change HasFDerivAt (fun w : CostaGTPlane => r • w) _ z
    exact (hasFDerivAt_id (𝕜 := ℝ) z).const_smul r
  have hchain := (hw.differentiableAt (by norm_num)).hasFDerivAt.comp z hd
  rw [hmatch] at hchain
  have he : (costaGTTangentialDifferenceGradient h P.solutionGradient y).comp
      (r • ContinuousLinearMap.id ℝ CostaGTPlane) =
      r • costaGTTangentialDifferenceGradient h P.solutionGradient y := by
    apply ContinuousLinearMap.ext
    intro v
    simp
  rw [he] at hchain
  exact hchain.fderiv

/-- The rescaled Hessian trace is the actual second derivative on the
interior of the standard square. -/
theorem costaGTQuarterRescaledDifference_hessian_eq_iteratedFDeriv
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h : ℝ) (hh : |h| ≤ 1/128) (z : CostaGTPlane)
    (hz : z ∈ costaGTOuterHalfSquareInterior) :
    iteratedFDeriv ℝ 2 (costaGTQuarterRescaledDifferenceValue K P h) z =
      costaGTQuarterRescaledDifferenceHessian K P h z := by
  let y := costaGTSpatialDilation (1/4) z
  have hy : y ∈ interior costaGTInnerHalfSquare := costaGTQuarterDilation_outerInterior_to_innerInterior hz
  obtain ⟨_,_,_,hjet,_,_⟩ := costaGTFlatObliqueProblem_fixed_tangentialDifference K P h hh
  obtain ⟨hy0,hy1⟩ := costaGTInnerHalfSquareInterior_tangential_overlap h hh hy
  have hopen : IsOpen costaGTOuterHalfSquareInterior := isOpen_interior
  have h0 : ContDiffAt ℝ 2 P.solution y := P.solution_regular_interior.contDiffAt (hopen.mem_nhds hy0)
  have h1 : ContDiffAt ℝ 2 P.solution (costaGTTangentialShift h y) :=
    P.solution_regular_interior.contDiffAt (hopen.mem_nhds hy1)
  have ht : ContDiffAt ℝ 2 (costaGTTangentialShift h) y := by unfold costaGTTangentialShift; fun_prop
  have hw : ContDiffAt ℝ 2 (costaGTTangentialDifference h P.solution) y := by
    change ContDiffAt ℝ 2 (fun z => h⁻¹ * ((P.solution ∘ costaGTTangentialShift h) z - P.solution z)) y
    exact contDiffAt_const.mul ((h1.comp y ht).sub h0)
  change iteratedFDeriv ℝ 2 ((costaGTTangentialDifference h P.solution) ∘ costaGTSpatialDilation (1/4)) z = _
  rw [costaIteratedFDeriv_two_comp_dilation _ _ _ hw,(hjet y hy).2]
  rfl

/-- The rescaled quotient is C² on the open standard half-square. -/
theorem costaGTQuarterRescaledDifference_contDiffOn_interior
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h : ℝ) (hh : |h| ≤ 1/128) :
    ContDiffOn ℝ 2 (costaGTQuarterRescaledDifferenceValue K P h) costaGTOuterHalfSquareInterior := by
  intro z hz
  let y := costaGTSpatialDilation (1/4) z
  have hy : y ∈ interior costaGTInnerHalfSquare := costaGTQuarterDilation_outerInterior_to_innerInterior hz
  obtain ⟨hy0,hy1⟩ := costaGTInnerHalfSquareInterior_tangential_overlap h hh hy
  have hopen : IsOpen costaGTOuterHalfSquareInterior := isOpen_interior
  have h0 : ContDiffAt ℝ 2 P.solution y := P.solution_regular_interior.contDiffAt (hopen.mem_nhds hy0)
  have h1 : ContDiffAt ℝ 2 P.solution (costaGTTangentialShift h y) :=
    P.solution_regular_interior.contDiffAt (hopen.mem_nhds hy1)
  have ht : ContDiffAt ℝ 2 (costaGTTangentialShift h) y := by unfold costaGTTangentialShift; fun_prop
  have hw : ContDiffAt ℝ 2 (costaGTTangentialDifference h P.solution) y := by
    change ContDiffAt ℝ 2 (fun z => h⁻¹ * ((P.solution ∘ costaGTTangentialShift h) z - P.solution z)) y
    exact contDiffAt_const.mul ((h1.comp y ht).sub h0)
  have hd : ContDiffAt ℝ 2 (costaGTSpatialDilation (1/4)) z := by
    change ContDiffAt ℝ 2 (fun w : CostaGTPlane => (1/4:ℝ) • w) z
    fun_prop
  exact (hw.comp z hd).contDiffWithinAt

/-- The rescaled quotient satisfies the transformed differential equation
with its actual Fréchet derivatives on the full standard interior. -/
theorem costaGTQuarterRescaledDifference_interior_equation
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h : ℝ) (hh : |h| ≤ 1/128) (z : CostaGTPlane)
    (hz : z ∈ costaGTOuterHalfSquareInterior) :
    let r : ℝ := 1/4
    costaGTFlatOperator (costaGTScaledA11 r P.a11) (costaGTScaledA12 r P.a12)
      (costaGTScaledA22 r P.a22) (costaGTScaledB1 r P.b1)
      (costaGTScaledB2 r P.b2) (costaGTScaledC r P.c)
      (costaGTQuarterRescaledDifferenceValue K P h) z =
      costaGTScaledSource r (costaGTTangentialDifferenceSource K P h) z := by
  dsimp only
  rw [costaGTFlatOperator_eq_jet,costaGTQuarterRescaledDifference_gradient_eq_fderiv K P h hh z hz,
    costaGTQuarterRescaledDifference_hessian_eq_iteratedFDeriv K P h hh z hz]
  exact costaGTFlatObliqueProblem_quarterRescaled_tangential_jet_equation K P h hh z hz

/-- The rescaled quotient's one-sided trace satisfies the transformed
oblique boundary equation on the full standard boundary segment. -/
theorem costaGTQuarterRescaledDifference_boundary_equation
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (h : ℝ) (hh : |h| ≤ 1/128) (x : ℝ) (hx : x ∈ costaGTBoundaryInterval) :
    let r : ℝ := 1/4
    costaGTScaledBeta1 r P.beta1 x * costaGTQuarterRescaledDifferenceGradient K P h (x,0) (1,0) +
      costaGTScaledBeta2 r P.beta2 x * costaGTQuarterRescaledDifferenceGradient K P h (x,0) (0,1) +
      costaGTQuarterRescaledDifferenceValue K P h (x,0) =
      costaGTScaledBoundaryData r (costaGTTangentialDifferenceBoundarySource K P h) x := by
  have he := costaGTFlatObliqueProblem_quarterRescaled_tangential_boundary K P h hh x hx
  simpa [costaGTQuarterRescaledDifferenceGradient,costaGTQuarterRescaledDifferenceValue,
    costaGTSpatialDilation,Prod.smul_mk,smul_eq_mul] using he

end SteklovLean.Costa

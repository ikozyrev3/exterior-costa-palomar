module

public import SteklovLean.Costa.ActualGTBoundaryPullback
public import SteklovLean.Costa.BoundaryDifferenceSup

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Metric
open scoped Topology

/-- The one-sided derivative-extension argument works on every horizontal
slice of the closed half-square, including the physical boundary. -/
theorem costaGTHorizontalSlice_hasDerivAt
    (f : CostaGTPlane → ℝ) (D : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ)
    (hf : ContinuousOn f costaGTOuterHalfSquare)
    (hD : ContinuousOn D costaGTOuterHalfSquare)
    (hder : ∀ z ∈ costaGTOuterHalfSquareInterior, HasFDerivAt f (D z) z)
    (x y : ℝ) (hx : x ∈ costaGTBoundaryIntervalInterior)
    (hy : y ∈ Ioc (-(1/32:ℝ)) 0) :
    HasDerivAt (fun t => f (t,y)) (D (x,y) (1,0)) x := by
  let S := costaGTOuterHalfSquareInterior
  let q : CostaGTPlane := (x,y)
  have hclosure : closure S = costaGTOuterHalfSquare := costaGTOuterHalfSquareInterior_closure
  have hopen : IsOpen S := isOpen_interior
  have hconv : Convex ℝ S := costaGTOuterHalfSquare_convex.interior
  have hq : q ∈ costaGTOuterHalfSquare := ⟨interior_subset hx,⟨hy.1.le,hy.2⟩⟩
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
  have hline : HasDerivAt (fun t : ℝ => (t,y)) ((1,0) : CostaGTPlane) x := by
    simpa using (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hmem : ∀ᶠ t : ℝ in 𝓝 x, (t,y) ∈ costaGTOuterHalfSquare := by
    filter_upwards [(isOpen_interior.mem_nhds hx)] with t ht
    exact ⟨interior_subset ht,⟨hy.1.le,hy.2⟩⟩
  exact hwithin.comp_hasDerivAt x hline hmem

theorem costaGTFlatObliqueProblem_horizontalGradient_hasDerivAt
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (v : CostaGTPlane) (x y : ℝ) (hx : x ∈ costaGTBoundaryIntervalInterior)
    (hy : y ∈ Ioc (-(1/32:ℝ)) 0) :
    HasDerivAt (fun t => P.solutionGradient (t,y) v)
      (P.solutionHessian (x,y) ![(1,0),v]) x := by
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
  have h := costaGTHorizontalSlice_hasDerivAt f D hf hD hder x y hx hy
  simpa only [f,hslice] using h


/-- The derivative of the solution along any horizontal slice of the closed
half-square equals the first component of its one-sided gradient trace. -/
theorem costaGTFlatObliqueProblem_horizontalValue_hasDerivAt
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (x y : ℝ) (hx : x ∈ costaGTBoundaryIntervalInterior)
    (hy : y ∈ Ioc (-(1/32:ℝ)) 0) :
    HasDerivAt (fun t => P.solution (t,y)) (P.solutionGradient (x,y) (1,0)) x := by
  apply costaGTHorizontalSlice_hasDerivAt P.solution P.solutionGradient
    P.solution_continuous P.solution_gradient_continuous
  · intro z hz
    have hc := P.solution_regular_interior.contDiffAt (isOpen_interior.mem_nhds hz)
    rw [P.solution_gradient_eq_fderiv z hz]
    exact (hc.differentiableAt (by norm_num)).hasFDerivAt
  · exact hx
  · exact hy

/-- The quotient value and both horizontal coordinate readings of its
one-sided gradient are uniformly bounded on the whole closed inner square,
with a constant depending only on the original Schauder problem. -/
theorem costaGTFlatObliqueProblem_tangentialDifference_uniform_trace_bounds
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/128 →
      ∀ z ∈ costaGTInnerHalfSquare,
        ‖costaGTTangentialDifference h P.solution z‖ ≤ M ∧
        ‖costaGTTangentialDifferenceGradient h P.solutionGradient z (1,0)‖ ≤ M ∧
        ‖costaGTTangentialDifferenceGradient h P.solutionGradient z (0,1)‖ ≤ M := by
  have hg : ContinuousOn (fun z => P.solutionGradient z (1,0)) costaGTOuterHalfSquare :=
    P.solution_gradient_continuous.clm_apply continuousOn_const
  have hh1 : ContinuousOn (fun z => P.solutionHessian z ![(1,0),(1,0)]) costaGTOuterHalfSquare :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![(1,0),(1,0)]).continuous.comp_continuousOn
      P.solution_hessian_continuous
  have hh2 : ContinuousOn (fun z => P.solutionHessian z ![(1,0),(0,1)]) costaGTOuterHalfSquare :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![(1,0),(0,1)]).continuous.comp_continuousOn
      P.solution_hessian_continuous
  have hc : IsCompact costaGTOuterHalfSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀,hM₀⟩ := hc.exists_bound_of_continuousOn hg
  obtain ⟨M₁,hM₁⟩ := hc.exists_bound_of_continuousOn hh1
  obtain ⟨M₂,hM₂⟩ := hc.exists_bound_of_continuousOn hh2
  let M := max 0 (max M₀ (max M₁ M₂))
  have h0 : M₀ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h1 : M₁ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h2 : M₂ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨M,le_max_left _ _,?_⟩
  intro h hh hs z hz
  let S := Icc (-(1/64:ℝ)) (1/64)
  let J := costaGTBoundaryIntervalInterior
  have hstrip : ∀ x ∈ S, ∀ t ∈ closedBall (0:ℝ) |h|, x+t ∈ J := by
    intro x hx t ht
    have ht' : |t| ≤ |h| := by simpa [mem_closedBall,Real.dist_eq] using ht
    have ht'' := abs_le.mp (ht'.trans hs)
    change x+t ∈ interior (Icc (-(1/32:ℝ)) (1/32))
    exact mem_interior_iff_mem_nhds.mpr (Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2]))
  have hy : z.2 ∈ Ioc (-(1/32:ℝ)) 0 := ⟨by linarith [hz.2.1],hz.2.2⟩
  have hpoint (t : ℝ) (ht : t ∈ J) : (t,z.2) ∈ costaGTOuterHalfSquare :=
    ⟨interior_subset ht,⟨hy.1.le,hy.2⟩⟩
  let f0 : ℝ → ℝ := fun t => P.solution (t,z.2)
  let f1 : ℝ → ℝ := fun t => P.solutionGradient (t,z.2) (1,0)
  let f2 : ℝ → ℝ := fun t => P.solutionGradient (t,z.2) (0,1)
  have d0 (t : ℝ) (ht : t ∈ J) : HasDerivAt f0 (P.solutionGradient (t,z.2) (1,0)) t :=
    costaGTFlatObliqueProblem_horizontalValue_hasDerivAt K P t z.2 ht hy
  have d1 (t : ℝ) (ht : t ∈ J) : HasDerivAt f1 (P.solutionHessian (t,z.2) ![(1,0),(1,0)]) t :=
    costaGTFlatObliqueProblem_horizontalGradient_hasDerivAt K P (1,0) t z.2 ht hy
  have d2 (t : ℝ) (ht : t ∈ J) : HasDerivAt f2 (P.solutionHessian (t,z.2) ![(1,0),(0,1)]) t :=
    costaGTFlatObliqueProblem_horizontalGradient_hasDerivAt K P (0,1) t z.2 ht hy
  have b0 := costaGTBoundaryDifference_norm_le_of_derivative f0 S J M h hh hstrip
    (fun t ht => (d0 t ht).differentiableAt) (fun t ht => by rw [(d0 t ht).deriv]; exact (hM₀ _ (hpoint t ht)).trans h0)
  have b1 := costaGTBoundaryDifference_norm_le_of_derivative f1 S J M h hh hstrip
    (fun t ht => (d1 t ht).differentiableAt) (fun t ht => by rw [(d1 t ht).deriv]; exact (hM₁ _ (hpoint t ht)).trans h1)
  have b2 := costaGTBoundaryDifference_norm_le_of_derivative f2 S J M h hh hstrip
    (fun t ht => (d2 t ht).differentiableAt) (fun t ht => by rw [(d2 t ht).deriv]; exact (hM₂ _ (hpoint t ht)).trans h2)
  have hzS : z.1 ∈ S := hz.1
  have hq0 := b0 z.1 hzS
  have hq1 := b1 z.1 hzS
  have hq2 := b2 z.1 hzS
  have hq : ‖costaGTBoundaryDifference h f0 z.1‖ ≤ M ∧
      ‖costaGTBoundaryDifference h f1 z.1‖ ≤ M ∧
      ‖costaGTBoundaryDifference h f2 z.1‖ ≤ M := ⟨hq0,hq1,hq2⟩
  have hshift : z + (h,0) = (z.1+h,z.2) := by ext <;> simp
  simpa [f0,f1,f2,costaGTBoundaryDifference,costaGTTangentialDifference,
    costaGTTangentialDifferenceGradient,costaGTTangentialShift,smul_apply,sub_apply,smul_eq_mul,
    Prod.eta,hshift] using hq

/-- A covector on the flat plane is bounded by the two coordinate readings. -/
theorem costaGTPlane_covector_norm_le_coordinates (L : CostaGTPlane →L[ℝ] ℝ) (M : ℝ)
    (hM : 0 ≤ M) (h1 : ‖L (1,0)‖ ≤ M) (h2 : ‖L (0,1)‖ ≤ M) :
    ‖L‖ ≤ 2*M := by
  apply L.opNorm_le_bound (by positivity)
  intro v
  have hv : v = v.1 • ((1,0) : CostaGTPlane) + v.2 • ((0,1) : CostaGTPlane) := by
    ext <;> simp
  calc
    ‖L v‖ = ‖v.1 • L (1,0) + v.2 • L (0,1)‖ := by
      congr 1
      calc
        L v = L (v.1 • ((1,0) : CostaGTPlane) + v.2 • ((0,1) : CostaGTPlane)) := congrArg L hv
        _ = _ := by rw [map_add,map_smul,map_smul]
    _ ≤ ‖v.1 • L (1,0)‖ + ‖v.2 • L (0,1)‖ := norm_add_le _ _
    _ = ‖v.1‖ * ‖L (1,0)‖ + ‖v.2‖ * ‖L (0,1)‖ := by rw [norm_smul,norm_smul]
    _ ≤ ‖v‖ * M + ‖v‖ * M := by
      gcongr <;> first | exact norm_fst_le v | exact norm_snd_le v
    _ = (2*M) * ‖v‖ := by ring

/-- A Schauder problem itself supplies a bound, independent of nonzero step,
for the quotient value and the full one-sided gradient norm on the closed
inner square. -/
theorem costaGTFlatObliqueProblem_tangentialDifference_uniform_norms
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ 1/128 →
      ∀ z ∈ costaGTInnerHalfSquare,
        ‖costaGTTangentialDifference h P.solution z‖ ≤ M ∧
        ‖costaGTTangentialDifferenceGradient h P.solutionGradient z‖ ≤ M := by
  obtain ⟨M,hM,hbound⟩ := costaGTFlatObliqueProblem_tangentialDifference_uniform_trace_bounds K P
  refine ⟨2*M,by positivity,?_⟩
  intro h hh hs z hz
  obtain ⟨hv,h1,h2⟩ := hbound h hh hs z hz
  exact ⟨hv.trans (by linarith),costaGTPlane_covector_norm_le_coordinates _ M hM h1 h2⟩

end SteklovLean.Costa

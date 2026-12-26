module

public import SteklovLean.Costa.MeridianCanonicalTangentialSource
public import SteklovLean.Costa.MeridianDifferentiatedBulkOuterAllOrders
public import SteklovLean.Costa.MeridianOuterPrincipalAllOrders
public import SteklovLean.Costa.MeridianRobinBoundarySharpAllOrders
public import SteklovLean.Costa.MeridianTangentialBulkRescale
public import SteklovLean.Costa.MeridianTangentialRescaledJets
public import SteklovLean.Costa.MeridianTangentialScaledVector
public import SteklovLean.Costa.MeridianTangentialTwiceAssembly

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- The twice-scaled Robin data have their exact ordinary derivative from
finite boundary regularity, including at both ends of the target interval. -/
theorem costaGTBoundary_twiceScaledRobin_hasDerivAt_of_finiteData
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (hdata : ContDiffOn ℝ 1 P.boundaryDerivative costaGTBoundaryInterval) :
    ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt (fun t => (1/4:ℝ) * costaGTTangentialRobinData K P ((1/16:ℝ)*t))
        ((1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x)) x := by
  intro x hx
  let y := (1/16:ℝ)*x
  have hy : y ∈ costaGTBoundaryIntervalInterior := by
    change x ∈ Icc (-(1/32:ℝ)) (1/32) at hx
    change y ∈ interior (Icc (-(1/32:ℝ)) (1/32))
    rw [interior_Icc]
    dsimp [y]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hyI : y ∈ costaGTBoundaryInterval := interior_subset hy
  have hb1 := ((hβ y hyI).1.derivWithin (m := 1) (by simp)).differentiableAt (by norm_num)
  have hb2 := ((hβ y hyI).2.derivWithin (m := 1) (by simp)).differentiableAt (by norm_num)
  have hd0 : DifferentiableAt ℝ P.boundaryDerivative y :=
    ((hdata y hyI).contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset)).differentiableAt (by norm_num)
  have hR := costaGTTangentialRobinData_hasDerivAt K P y hy hb1 hb2 hd0
  have hs : HasDerivAt (fun t : ℝ => (1/16:ℝ)*t) (1/16:ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (1/16:ℝ)
  have hh := (hR.comp x hs).const_mul (1/4:ℝ)
  have he : (1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x) =
      (1/4:ℝ) * ((deriv P.boundaryDerivative y -
        (deriv (deriv P.beta1) y * P.solutionGradient (y,0) (1,0) +
          deriv P.beta1 y * P.solutionHessian (y,0) ![(1,0),(1,0)]) -
        (deriv (deriv P.beta2) y * P.solutionGradient (y,0) (0,1) +
          deriv P.beta2 y * P.solutionHessian (y,0) ![(1,0),(0,1)])) * (1/16:ℝ)) := by
    change (1/64:ℝ) * deriv (costaGTTangentialRobinData K P) y = _
    rw [hR.deriv]
    ring
  convert hh using 1
  rfl

/-- A zero-lower-order flat problem with genuine C³,α height and C²,α
coefficient and boundary jets produces the next twice-scaled tangential
problem with its exact canonical data and inherited C¹,α jets. -/
theorem costaGTTwiceQuarter_assemble_tangential_of_finiteJets
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (CH CA CS CD : ℝ≥0)
    (hf : ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith CH K.alpha (iteratedFDerivWithin ℝ 3
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hA : ContDiffOn ℝ 2 (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),
      P.a12 (costaGTSpatialDilation (1/4) q),P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare)
    (hAH : HolderOnWith CA K.alpha (iteratedFDerivWithin ℝ 2
      (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),P.a12 (costaGTSpatialDilation (1/4) q),
        P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ 2 (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hsH : HolderOnWith CS K.alpha (iteratedFDerivWithin ℝ 2
      (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hdata : ContDiffOn ℝ 2 P.boundaryDerivative costaGTBoundaryInterval)
    (hdataH : HolderOnWith CD K.alpha (iteratedFDerivWithin ℝ 2 P.boundaryDerivative costaGTBoundaryInterval)
      costaGTBoundaryInterval) :
    let d := costaGTSpatialDilation (1/4)
    let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
    let f := fun q => (P.source (d q),P.a11 (d q),P.a12 (d q),P.a22 (d q))
    let F := fun z => costaGTTangentialBulkFromJets
      ((4:ℝ) • (fderivWithin ℝ f costaGTQuarterHalfSquare z) (1,0),P.solutionHessian (d z))
    ∃ Q : CostaGTFlatObliqueProblem (costaGTQuarterControls (costaGTQuarterControls K)),
      Q.a11 = costaGTScaledA11 (1/4) (costaGTScaledA11 (1/4) P.a11) ∧
      Q.a12 = costaGTScaledA12 (1/4) (costaGTScaledA12 (1/4) P.a12) ∧
      Q.a22 = costaGTScaledA22 (1/4) (costaGTScaledA22 (1/4) P.a22) ∧
      Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
      Q.beta1 = costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) P.beta1) ∧
      Q.beta2 = costaGTScaledBeta2 (1/4) (costaGTScaledBeta2 (1/4) P.beta2) ∧
      Q.solution = (fun z => v (d z)) ∧
      Q.source = (fun z => (1/1024:ℝ) * F (d z)) ∧
      Q.boundaryData = (fun x => (1/4:ℝ) * costaGTTangentialRobinData K P ((1/16:ℝ)*x)) ∧
      Q.boundaryDerivative = (fun x => (1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x)) ∧
      CostaGTBoundaryVectorFirstOrderControls (costaGTQuarterControls (costaGTQuarterControls K)) Q B H ∧
      (ContDiffOn ℝ 1 Q.source costaGTOuterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 1 Q.source costaGTOuterHalfSquare) costaGTOuterHalfSquare) ∧
      (ContDiffOn ℝ 1 Q.boundaryDerivative costaGTBoundaryInterval ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 1 Q.boundaryDerivative costaGTBoundaryInterval) costaGTBoundaryInterval) ∧
      (let A := fun z => (Q.a11 z,Q.a12 z,Q.a22 z); ContDiffOn ℝ 1 A costaGTOuterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 1 A costaGTOuterHalfSquare) costaGTOuterHalfSquare) ∧
      (ContDiffOn ℝ 2 Q.solution costaGTOuterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 2 Q.solution costaGTOuterHalfSquare)
          costaGTOuterHalfSquare) ∧
      (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ Q.beta1 x ∧ ContDiffAt ℝ ∞ Q.beta2 x) := by
  intro d v f F
  obtain ⟨hv,_,Cv,hvH⟩ := costaGTQuarter_tangentialDerivative_CnHolder 2 K.alpha CH _ hf hH
  have hread (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
      v z = (1/4:ℝ) * P.solutionGradient (d z) (1,0) := by
    have hh := costaGTQuarter_compWithinDerivative P.solution P.solutionGradient
      (costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K P) z hz
    have he := hh.fderivWithin (costaGTQuarter_uniqueDiffOn z hz)
    change (fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z) (1,0) = _
    rw [he]
    simp [d,smul_apply,smul_eq_mul]
  obtain ⟨J,AJ,hJ,_⟩ := costaGTQuarter_rescaled_C2Holder_jets K.alpha Cv v hv hvH
  obtain ⟨hFreg,⟨CF,hFH⟩,hFinter,hD⟩ := costaGTQuarter_canonicalTangentialSource_CnHolder 1 K P CH CA CS
    hf hH hA hAH hs hsH
  have hcompact : IsCompact costaGTQuarterHalfSquare := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ costaGTQuarterHalfSquare := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨L,hL⟩ := hFreg.exists_lipschitzOnWith one_ne_zero hconv hcompact
  obtain ⟨L',hFL⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨L,hL.holderOnWith⟩ K.alpha_lt_one.le hcompact.isBounded
  obtain ⟨CF',hFscaled⟩ := costaGTQuarter_rescaledTangential_source_holder K.alpha L' F hFL
  have hbd := costaGTBoundary_twiceScaledRobin_hasDerivAt_of_finiteData K P hβ (hdata.of_le (by norm_num))
  obtain ⟨hdreg,CD',hdH⟩ := costaGTBoundary_scaledRobinDerivative_CnHolder_of_finiteData 1 K P CH CD
    hβ hdata hdataH hf hH
  have hcI : IsCompact costaGTBoundaryInterval := isCompact_Icc
  have hvI : Convex ℝ costaGTBoundaryInterval := convex_Icc _ _
  obtain ⟨LG,hLG⟩ := hdreg.exists_lipschitzOnWith one_ne_zero hvI hcI
  obtain ⟨CG,hdgH⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨LG,hLG.holderOnWith⟩ K.alpha_lt_one.le hcI.isBounded
  have hbulk := costaGTFlatObliqueProblem_scaled_tangential_interior_equation K P hb1 hb2 hc hf F hFinter hD
  have heq := costaGTQuarter_rescaledTangential_bulk_equation K P v hv hread J hf F hbulk
  have hbeta : ∀ x ∈ costaGTBoundaryInterval, DifferentiableAt ℝ P.beta1 x ∧ DifferentiableAt ℝ P.beta2 x :=
    fun x hx => ⟨((hβ x hx).1).differentiableAt (by simp),((hβ x hx).2).differentiableAt (by simp)⟩
  have hrobin := costaGTQuarter_rescaledTangential_robin_equation K P v hv hread hbeta J
  obtain ⟨Q,ha11,ha12,ha22,hb1',hb2',hc',hβ1,hβ2,hsol,hgrad,hhess,hsource,hboundary,hboundaryD,hcontrols⟩ :=
    costaGTTwiceQuarter_assemble_zeroLowerOrder_problem K P B H hP _ J ⟨AJ,hJ⟩ _ CF' hFscaled _ _ CG hbd hdgH heq hrobin
  refine ⟨Q,ha11,ha12,ha22,hb1',hb2',hc',hβ1,hβ2,hsol,hsource,hboundary,hboundaryD,hcontrols,?_,?_,?_,?_,?_⟩
  · rw [hsource]
    exact costaGTOuter_twiceRescaledSource_CnHolder 1 K.alpha CF F hFreg hFH
  · rw [hboundaryD]
    exact ⟨hdreg,CD',hdH⟩
  · exact costaGTOuter_twiceScaledPrincipal_CnHolder 1 K _ P Q ha11 ha12 ha22 hA
  · rw [hsol]
    exact costaGTOuter_tangentialDerivative_CnHolder 2 K.alpha CH _ hf hH
  · exact (costaGTTwiceScaledProblem_vector_regular K P Q hβ hβ1 hβ2).1


/-- On a compact convex unique-differentiability carrier, a finite Hölder
jet controls every lower jet without extending across the boundary. -/
theorem costaContDiffOn_lowerHolder_of_higher
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Set X) (hu : UniqueDiffOn ℝ S) (hc : IsCompact S) (hv : Convex ℝ S)
    (n k : ℕ) (α C : ℝ≥0) (hα : α ≤ 1) (f : X → Y)
    (hf : ContDiffOn ℝ (n+k) f S)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ (n+k) f S) S) :
    ContDiffOn ℝ n f S ∧ ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ n f S) S := by
  have hn : ContDiffOn ℝ n f S := hf.of_le (by push_cast; simp)
  cases k with
  | zero =>
    exact ⟨hn,C,by simpa using hH⟩
  | succ k =>
    have hder : ContDiffOn ℝ 1 (iteratedFDerivWithin ℝ n f S) S := by
      intro x hx
      apply (hf x hx).iteratedFDerivWithin_right hu ?_ hx
      push_cast
      exact_mod_cast (show 1+n ≤ n+(k+1) by omega)
    obtain ⟨A,hA⟩ := hder.exists_lipschitzOnWith one_ne_zero hv hc
    obtain ⟨A',hA'⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨A,hA.holderOnWith⟩ hα hc.isBounded
    exact ⟨hn,A',hA'⟩

/-- The complete tangential problem construction preserves finite jets at any order. -/
theorem costaGTTwiceQuarter_assemble_tangential_of_higherJets
    (k : ℕ)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (CH CA CS CD : ℝ≥0)
    (hf : ContDiffOn ℝ (k+3) (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith CH K.alpha (iteratedFDerivWithin ℝ (k+3)
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hA : ContDiffOn ℝ (k+2) (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),
      P.a12 (costaGTSpatialDilation (1/4) q),P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare)
    (hAH : HolderOnWith CA K.alpha (iteratedFDerivWithin ℝ (k+2)
      (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),P.a12 (costaGTSpatialDilation (1/4) q),
        P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ (k+2) (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hsH : HolderOnWith CS K.alpha (iteratedFDerivWithin ℝ (k+2)
      (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hdata : ContDiffOn ℝ (k+2) P.boundaryDerivative costaGTBoundaryInterval)
    (hdataH : HolderOnWith CD K.alpha (iteratedFDerivWithin ℝ (k+2) P.boundaryDerivative costaGTBoundaryInterval)
      costaGTBoundaryInterval) :
    let d := costaGTSpatialDilation (1/4)
    let v := fun z => fderivWithin ℝ (fun q => P.solution (d q)) costaGTQuarterHalfSquare z (1,0)
    let f := fun q => (P.source (d q),P.a11 (d q),P.a12 (d q),P.a22 (d q))
    let F := fun z => costaGTTangentialBulkFromJets
      ((4:ℝ) • (fderivWithin ℝ f costaGTQuarterHalfSquare z) (1,0),P.solutionHessian (d z))
    ∃ Q : CostaGTFlatObliqueProblem (costaGTQuarterControls (costaGTQuarterControls K)),
      Q.a11 = costaGTScaledA11 (1/4) (costaGTScaledA11 (1/4) P.a11) ∧
      Q.a12 = costaGTScaledA12 (1/4) (costaGTScaledA12 (1/4) P.a12) ∧
      Q.a22 = costaGTScaledA22 (1/4) (costaGTScaledA22 (1/4) P.a22) ∧
      Q.b1 = 0 ∧ Q.b2 = 0 ∧ Q.c = 0 ∧
      Q.beta1 = costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) P.beta1) ∧
      Q.beta2 = costaGTScaledBeta2 (1/4) (costaGTScaledBeta2 (1/4) P.beta2) ∧
      Q.solution = (fun z => v (d z)) ∧
      Q.source = (fun z => (1/1024:ℝ) * F (d z)) ∧
      Q.boundaryData = (fun x => (1/4:ℝ) * costaGTTangentialRobinData K P ((1/16:ℝ)*x)) ∧
      Q.boundaryDerivative = (fun x => (1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x)) ∧
      CostaGTBoundaryVectorFirstOrderControls (costaGTQuarterControls (costaGTQuarterControls K)) Q B H ∧
      (ContDiffOn ℝ (k+1) Q.source costaGTOuterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+1) Q.source costaGTOuterHalfSquare) costaGTOuterHalfSquare) ∧
      (ContDiffOn ℝ (k+1) Q.boundaryDerivative costaGTBoundaryInterval ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+1) Q.boundaryDerivative costaGTBoundaryInterval) costaGTBoundaryInterval) ∧
      (let A := fun z => (Q.a11 z,Q.a12 z,Q.a22 z); ContDiffOn ℝ (k+1) A costaGTOuterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+1) A costaGTOuterHalfSquare) costaGTOuterHalfSquare) ∧
      (ContDiffOn ℝ (k+2) Q.solution costaGTOuterHalfSquare ∧
        ∃ C : ℝ≥0, HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (k+2) Q.solution costaGTOuterHalfSquare)
          costaGTOuterHalfSquare) ∧
      (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ Q.beta1 x ∧ ContDiffAt ℝ ∞ Q.beta2 x) := by
  intro d v f F
  have hqc : IsCompact costaGTQuarterHalfSquare := isCompact_Icc.prod isCompact_Icc
  have hqv : Convex ℝ costaGTQuarterHalfSquare := (convex_Icc _ _).prod (convex_Icc _ _)
  have hic : IsCompact costaGTBoundaryInterval := isCompact_Icc
  have hiv : Convex ℝ costaGTBoundaryInterval := convex_Icc _ _
  have hiu : UniqueDiffOn ℝ costaGTBoundaryInterval := uniqueDiffOn_Icc (by norm_num)
  obtain ⟨hf3,CH3,hH3⟩ := costaContDiffOn_lowerHolder_of_higher costaGTQuarterHalfSquare
    costaGTQuarter_uniqueDiffOn hqc hqv 3 k K.alpha CH K.alpha_lt_one.le _
    (by simpa [add_comm] using hf) (by rw [show 3+k=k+3 by omega]; simpa only [one_div] using hH)
  obtain ⟨hA2,CA2,hAH2⟩ := costaContDiffOn_lowerHolder_of_higher costaGTQuarterHalfSquare
    costaGTQuarter_uniqueDiffOn hqc hqv 2 k K.alpha CA K.alpha_lt_one.le _
    (by simpa [add_comm] using hA) (by rw [show 2+k=k+2 by omega]; simpa only [one_div] using hAH)
  obtain ⟨hs2,CS2,hsH2⟩ := costaContDiffOn_lowerHolder_of_higher costaGTQuarterHalfSquare
    costaGTQuarter_uniqueDiffOn hqc hqv 2 k K.alpha CS K.alpha_lt_one.le _
    (by simpa [add_comm] using hs) (by rw [show 2+k=k+2 by omega]; simpa only [one_div] using hsH)
  obtain ⟨hdata2,CD2,hdataH2⟩ := costaContDiffOn_lowerHolder_of_higher costaGTBoundaryInterval
    hiu hic hiv 2 k K.alpha CD K.alpha_lt_one.le P.boundaryDerivative
    (by simpa [add_comm] using hdata) (by rw [show 2+k=k+2 by omega]; exact hdataH)
  obtain ⟨Q,ha11,ha12,ha22,hb1',hb2',hc',hβ1,hβ2,hsol,hsource,hboundary,hboundaryD,hcontrols,_,_,_,_,hβQ⟩ :=
    costaGTTwiceQuarter_assemble_tangential_of_finiteJets K P hb1 hb2 hc B H hP hβ CH3 CA2 CS2 CD2
      (by simpa using hf3) (by simpa using hH3) (by simpa using hA2) (by simpa using hAH2)
      (by simpa using hs2) (by simpa using hsH2) (by simpa using hdata2) (by simpa using hdataH2)
  obtain ⟨hFreg,⟨CF,hFH⟩,_,_⟩ := costaGTQuarter_canonicalTangentialSource_CnHolder (k+1) K P CH CA CS
    (by convert hf using 1 <;> push_cast <;> norm_num [add_assoc])
    (by convert hH using 1 <;> congr 1 <;> omega)
    (by convert hA using 1 <;> push_cast <;> norm_num [add_assoc])
    (by convert hAH using 1 <;> congr 1 <;> omega)
    (by convert hs using 1 <;> push_cast <;> norm_num [add_assoc])
    (by convert hsH using 1 <;> congr 1 <;> omega)
  have hD := costaGTBoundary_scaledRobinDerivative_CnHolder_of_finiteData (k+1) K P CH CD hβ
    (by convert hdata using 1 <;> push_cast <;> norm_num [add_assoc])
    (by convert hdataH using 1 <;> congr 1 <;> omega)
    (by convert hf using 1 <;> push_cast <;> norm_num [add_assoc])
    (by convert hH using 1 <;> congr 1 <;> omega)
  refine ⟨Q,ha11,ha12,ha22,hb1',hb2',hc',hβ1,hβ2,hsol,hsource,hboundary,hboundaryD,hcontrols,?_,?_,?_,?_,hβQ⟩
  · rw [hsource]
    exact costaGTOuter_twiceRescaledSource_CnHolder (k+1) K.alpha CF F hFreg hFH
  · rw [hboundaryD]
    exact hD
  · exact costaGTOuter_twiceScaledPrincipal_CnHolder (k+1) K _ P Q ha11 ha12 ha22 (by
      convert hA using 1 <;> push_cast <;> norm_num [add_assoc])
  · rw [hsol]
    exact costaGTOuter_tangentialDerivative_CnHolder (k+2) K.alpha CH _
      (by convert hf using 1 <;> push_cast <;> norm_num [add_assoc])
      (by convert hH using 1 <;> congr 1 <;> omega)

/-- A closed C¹,α boundary jet gives the ordinary derivative bounds on
 the open standard interval required by the trace Schauder theorem. -/
theorem costaGTBoundary_C1Jet_outerBounds
    (α C : ℝ≥0) (hα : 0 < α) (g : ℝ → ℝ)
    (hreg : ContDiffOn ℝ 1 g costaGTBoundaryInterval)
    (hH : HolderOnWith C α (iteratedFDerivWithin ℝ 1 g costaGTBoundaryInterval) costaGTBoundaryInterval) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ g x) ∧
      costaGTRealHolderBound (Ioo (-(1/32:ℝ)) (1/32)) α M L (deriv g) := by
  let I := costaGTBoundaryInterval
  let E : (ℝ [×1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).comp
      (continuousMultilinearCurryFin1 ℝ ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hE : LipschitzOnWith ‖E‖₊ E Set.univ := E.lipschitzWith.lipschitzOnWith
  have hh := hE.holderOnWith.comp hH (by intro x hx; trivial)
  have heq (x : ℝ) (hx : x ∈ I) : derivWithin g I x = E (iteratedFDerivWithin ℝ 1 g I x) := by
    simp only [E,derivWithin,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
    change (fderivWithin ℝ g I x) 1 = (continuousMultilinearCurryFin1 ℝ ℝ ℝ (iteratedFDerivWithin ℝ 1 g I x)) 1
    rw [continuousMultilinearCurryFin1_apply]
    have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
    have hh1 := iteratedFDerivWithin_one_apply (f := g) (s := I) (hu x hx) (Fin.snoc 0 (1:ℝ))
    simpa using hh1.symm
  have hderH : HolderOnWith (‖E‖₊*C) α (derivWithin g I) I := by
    intro x hx y hy
    rw [heq x hx,heq y hy]
    simpa [E,I,Function.comp_def] using hh x hx y hy
  obtain ⟨M,L,hM,hL,hbound⟩ := costaGTBoundaryFiniteHolder_of_holderOnWith α (‖E‖₊*C) hα (derivWithin g I) hderH
  have hmem (x : ℝ) (hx : x ∈ Ioo (-(1/32:ℝ)) (1/32)) : I ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  refine ⟨M,L,hM,hL,?_,?_,?_⟩
  · intro x hx
    exact ((hreg x (mem_of_mem_nhds (hmem x hx))).contDiffAt (hmem x hx)).differentiableAt (by norm_num)
  · intro x hx
    rw [← derivWithin_of_mem_nhds (hmem x hx)]
    exact hbound.1 x (mem_of_mem_nhds (hmem x hx))
  · intro x hx y hy
    rw [← derivWithin_of_mem_nhds (hmem x hx),← derivWithin_of_mem_nhds (hmem y hy)]
    exact hbound.2 x (mem_of_mem_nhds (hmem x hx)) y (mem_of_mem_nhds (hmem y hy))

/-- The constructed problem supplies its own boundary derivative controls. -/
theorem costaGTTwiceQuarter_assembled_boundaryBounds_of_finiteJets
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (CH CA CS CD : ℝ≥0)
    (hf : ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith CH K.alpha (iteratedFDerivWithin ℝ 3
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hA : ContDiffOn ℝ 2 (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),
      P.a12 (costaGTSpatialDilation (1/4) q),P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare)
    (hAH : HolderOnWith CA K.alpha (iteratedFDerivWithin ℝ 2
      (fun q => (P.a11 (costaGTSpatialDilation (1/4) q),P.a12 (costaGTSpatialDilation (1/4) q),
        P.a22 (costaGTSpatialDilation (1/4) q))) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hs : ContDiffOn ℝ 2 (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hsH : HolderOnWith CS K.alpha (iteratedFDerivWithin ℝ 2
      (fun q => P.source (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hdata : ContDiffOn ℝ 2 P.boundaryDerivative costaGTBoundaryInterval)
    (hdataH : HolderOnWith CD K.alpha (iteratedFDerivWithin ℝ 2 P.boundaryDerivative costaGTBoundaryInterval)
      costaGTBoundaryInterval) :
    let g := fun x : ℝ => (1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x)
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ g x) ∧
      costaGTRealHolderBound (Ioo (-(1/32:ℝ)) (1/32)) K.alpha M L (deriv g) := by
  obtain ⟨Q,_,_,_,_,_,_,_,_,_,_,_,hbd,_,_,hbdjet,_⟩ :=
    costaGTTwiceQuarter_assemble_tangential_of_higherJets 0 K P hb1 hb2 hc B H hP hβ CH CA CS CD
      hf hH hA hAH hs hsH hdata hdataH
  obtain ⟨hreg,C,hholder⟩ := hbdjet
  have hh := costaGTBoundary_C1Jet_outerBounds K.alpha C K.alpha_pos Q.boundaryDerivative hreg hholder
  simpa only [hbd] using hh

/-- The assembled boundary controls from the actual bundled input jets. -/
theorem costaGTTwiceQuarter_assembled_boundaryBounds_of_bundledJets
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (hd : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.boundaryDerivative x)
    (CH : ℝ≥0)
    (hf : ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith CH K.alpha (iteratedFDerivWithin ℝ 3
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hA : let A := fun q => (P.a11 (costaGTSpatialDilation (1/4) q),
      P.a12 (costaGTSpatialDilation (1/4) q),P.a22 (costaGTSpatialDilation (1/4) q));
      ContDiffOn ℝ 2 A costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
        HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 2 A costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hs : let f := fun q => P.source (costaGTSpatialDilation (1/4) q);
      ContDiffOn ℝ 2 f costaGTQuarterHalfSquare ∧ ∃ C : ℝ≥0,
        HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 2 f costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let g := fun x : ℝ => (1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x)
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ g x) ∧
      costaGTRealHolderBound (Ioo (-(1/32:ℝ)) (1/32)) K.alpha M L (deriv g) := by
  obtain ⟨hA,CA,hAH⟩ := hA
  obtain ⟨hs,CS,hsH⟩ := hs
  obtain ⟨hdata,CD,hdataH⟩ := costaGTBoundary_smooth_CnHolder 2 K.alpha K.alpha_lt_one.le P.boundaryDerivative hd
  exact costaGTTwiceQuarter_assembled_boundaryBounds_of_finiteJets K P hb1 hb2 hc B H hP hβ CH CA CS CD
    hf hH hA hAH hs hsH hdata hdataH

end SteklovLean.Costa

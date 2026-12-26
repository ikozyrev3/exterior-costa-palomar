module

public import SteklovLean.Costa.MeridianDifferentiatedRobin

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 20000
set_option maxSynthPendingDepth 8
set_option linter.style.haveILetI false
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

/-- Continuous one-sided gradient fields are uniquely determined by their
interior derivatives, including on the closed boundary. -/
theorem costaGTClosedOneSidedJets_gradient_eq_within
    (V : CostaGTPlane → ℝ) (hV : ContDiffOn ℝ 2 V costaGTOuterHalfSquare)
    (J : CostaGTClosedOneSidedJets V) :
    ∀ z ∈ costaGTOuterHalfSquare, J.gradient z = costaGTClosedSquareGradient V z := by
  have hc := costaGTClosedSquareGradient_continuous V hV
  have he : Set.EqOn J.gradient (costaGTClosedSquareGradient V) costaGTOuterHalfSquareInterior := by
    intro z hz
    rw [J.gradient_eq_fderiv z hz]
    change fderiv ℝ V z = fderivWithin ℝ V costaGTOuterHalfSquare z
    exact (fderivWithin_of_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset)).symm
  exact he.of_subset_closure J.gradient_continuous hc interior_subset
    (by rw [costaGTOuterHalfSquareInterior_closure])

/-- The derivative of the scaled tangential height is the correctly scaled
one-sided Hessian of the original flat problem. -/
theorem costaGTQuarter_tangentialDerivative_hasFDerivWithinAt
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (v : CostaGTPlane → ℝ)
    (hv : ∀ z ∈ costaGTQuarterHalfSquare,
      v z = (1/4:ℝ) * P.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0))
    (z : CostaGTPlane) (hz : z ∈ costaGTQuarterHalfSquare) :
    HasFDerivWithinAt v
      ((1/16:ℝ) • (ContinuousLinearMap.apply ℝ ℝ ((1,0):CostaGTPlane)).comp
        (costaGTHessianCurry (P.solutionHessian (costaGTSpatialDilation (1/4) z))))
      costaGTQuarterHalfSquare z := by
  let E : (CostaGTPlane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1,0)
  have hgrad := costaGTQuarter_compWithinDerivative P.solutionGradient
    (fun y => costaGTHessianCurry (P.solutionHessian y))
    (costaGTFlatObliqueProblem_gradient_hasFDerivWithinAt K P) z hz
  have heval : HasFDerivAt E E (P.solutionGradient (costaGTSpatialDilation (1/4) z)) := E.hasFDerivAt
  have hh := (heval.comp_hasFDerivWithinAt z hgrad).const_smul (1/4:ℝ)
  have h' : HasFDerivWithinAt
      (fun q => (1/4:ℝ) * P.solutionGradient (costaGTSpatialDilation (1/4) q) (1,0))
      ((1/16:ℝ) • E.comp (costaGTHessianCurry (P.solutionHessian (costaGTSpatialDilation (1/4) z))))
      costaGTQuarterHalfSquare z := by
    convert hh using 1
    · funext q
      rfl
    · apply ContinuousLinearMap.ext
      intro w
      simp [E,smul_eq_mul]
      ring
  exact h'.congr hv (hv z hz)

/-- The standard-square one-sided gradient of the rescaled tangential
solution is the exact original Hessian trace with the factor 1/64. -/
theorem costaGTQuarter_rescaledTangential_gradient
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (v : CostaGTPlane → ℝ) (hv : ContDiffOn ℝ 2 v costaGTQuarterHalfSquare)
    (hread : ∀ z ∈ costaGTQuarterHalfSquare,
      v z = (1/4:ℝ) * P.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0))
    (J : CostaGTClosedOneSidedJets (fun z => v (costaGTSpatialDilation (1/4) z))) :
    ∀ z ∈ costaGTOuterHalfSquare, ∀ w : CostaGTPlane,
      J.gradient z w = (1/64:ℝ) * P.solutionHessian
        (costaGTSpatialDilation (1/4) (costaGTSpatialDilation (1/4) z)) ![w,(1,0)] := by
  let d := costaGTSpatialDilation (1/4)
  let V := fun z => v (d z)
  let L : CostaGTPlane →L[ℝ] CostaGTPlane := (1/4:ℝ) • ContinuousLinearMap.id ℝ CostaGTPlane
  let E : (CostaGTPlane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1,0)
  have hmap : MapsTo d costaGTOuterHalfSquare costaGTQuarterHalfSquare := costaGTQuarterDilation_outer_to_quarter
  have hdEq : d = L := by funext z; simp [d,L,costaGTSpatialDilation]
  have hV : ContDiffOn ℝ 2 V costaGTOuterHalfSquare := by
    exact hv.comp L.contDiff.contDiffOn (by simpa only [← hdEq] using hmap)
  intro z hz w
  have hvder := costaGTQuarter_tangentialDerivative_hasFDerivWithinAt K P v hread (d z) (hmap hz)
  have hd : HasFDerivWithinAt d L costaGTOuterHalfSquare z := by rw [hdEq]; exact L.hasFDerivAt.hasFDerivWithinAt
  have hcomp := hvder.comp z hd hmap
  have hcompEq : ((1/16:ℝ) • E.comp (costaGTHessianCurry (P.solutionHessian (d (d z))))).comp L =
      (1/64:ℝ) • E.comp (costaGTHessianCurry (P.solutionHessian (d (d z)))) := by
    apply ContinuousLinearMap.ext
    intro a
    simp [E,L,smul_eq_mul]
    ring
  change HasFDerivWithinAt V _ costaGTOuterHalfSquare z at hcomp
  rw [hcompEq] at hcomp
  have hJ := costaGTClosedOneSidedJets_gradient_eq_within V hV J z hz
  change J.gradient z = fderivWithin ℝ V costaGTOuterHalfSquare z at hJ
  rw [hJ,hcomp.fderivWithin (costaGTOuterHalfSquare_uniqueDiffOn z hz)]
  simp [E,d,costaGTHessianCurry_apply,smul_eq_mul]

/-- The continuous one-sided Hessian of a flat oblique problem remains
symmetric at its boundary, by interior symmetry and density. -/
theorem costaGTFlatObliqueProblem_hessian_symmetric_closed
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) (a b : CostaGTPlane) :
    P.solutionHessian z ![a,b] = P.solutionHessian z ![b,a] := by
  let Eab := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![a,b]
  let Eba := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ ![b,a]
  have hab : ContinuousOn (fun z => P.solutionHessian z ![a,b]) costaGTOuterHalfSquare :=
    Eab.continuous.comp_continuousOn P.solution_hessian_continuous
  have hba : ContinuousOn (fun z => P.solutionHessian z ![b,a]) costaGTOuterHalfSquare :=
    Eba.continuous.comp_continuousOn P.solution_hessian_continuous
  have he : Set.EqOn (fun z => P.solutionHessian z ![a,b])
      (fun z => P.solutionHessian z ![b,a]) costaGTOuterHalfSquareInterior := by
    intro q hq
    change P.solutionHessian q ![a,b] = P.solutionHessian q ![b,a]
    rw [P.solution_hessian_eq_iteratedFDeriv q hq]
    have hC2 := P.solution_regular_interior.contDiffAt (isOpen_interior.mem_nhds hq)
    exact (hC2.isSymmSndFDerivAt (by norm_num)).iteratedFDeriv_cons
  exact he.of_subset_closure hab hba interior_subset (by rw [costaGTOuterHalfSquareInterior_closure]) hz

/-- The actual tangential Robin equation on the standard square, with both
coordinate dilations and the exact scaled boundary datum. -/
theorem costaGTQuarter_rescaledTangential_robin_equation
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (v : CostaGTPlane → ℝ) (hv : ContDiffOn ℝ 2 v costaGTQuarterHalfSquare)
    (hread : ∀ z ∈ costaGTQuarterHalfSquare,
      v z = (1/4:ℝ) * P.solutionGradient (costaGTSpatialDilation (1/4) z) (1,0))
    (hbeta : ∀ x ∈ costaGTBoundaryInterval, DifferentiableAt ℝ P.beta1 x ∧ DifferentiableAt ℝ P.beta2 x)
    (J : CostaGTClosedOneSidedJets (fun z => v (costaGTSpatialDilation (1/4) z))) :
    ∀ x ∈ costaGTBoundaryInterval,
      costaGTScaledBeta1 (1/4) (costaGTScaledBeta1 (1/4) P.beta1) x * J.gradient (x,0) (1,0) +
      costaGTScaledBeta2 (1/4) (costaGTScaledBeta2 (1/4) P.beta2) x * J.gradient (x,0) (0,1) +
      v (costaGTSpatialDilation (1/4) (x,0)) =
        (1/4:ℝ) * costaGTTangentialRobinData K P ((1/16:ℝ)*x) := by
  intro x hx
  have hz : ((x,0) : CostaGTPlane) ∈ costaGTOuterHalfSquare := ⟨hx,by norm_num [costaGTOuterHalfSquare]⟩
  let d := costaGTSpatialDilation (1/4)
  have hmap : d (x,0) ∈ costaGTQuarterHalfSquare := costaGTQuarterDilation_outer_to_quarter hz
  have hxsmall : (1/16:ℝ)*x ∈ costaGTBoundaryIntervalInterior := by
    change (1/16:ℝ)*x ∈ interior (Icc (-(1/32:ℝ)) (1/32))
    exact mem_interior_iff_mem_nhds.mpr (Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2]))
  have hb := hbeta ((1/16:ℝ)*x) (interior_subset hxsmall)
  have hrobin := costaGTFlatObliqueProblem_tangential_robin_equation K P ((1/16:ℝ)*x) hxsmall hb.1 hb.2
  have hgrad1 := costaGTQuarter_rescaledTangential_gradient K P v hv hread J (x,0) hz (1,0)
  have hgrad2 := costaGTQuarter_rescaledTangential_gradient K P v hv hread J (x,0) hz (0,1)
  have hvalue := hread (d (x,0)) hmap
  have hsquare : d (d (x,0)) = (((1/16:ℝ)*x),0) := by
    ext <;> simp [d,costaGTSpatialDilation,smul_eq_mul] <;> ring
  have hsmallOuter : (((1/16:ℝ)*x),0) ∈ costaGTOuterHalfSquare := ⟨interior_subset hxsmall,by norm_num [costaGTOuterHalfSquare]⟩
  have hsym := costaGTFlatObliqueProblem_hessian_symmetric_closed K P _ hsmallOuter (0,1) (1,0)
  change J.gradient (x,0) (1,0) = (1/64:ℝ) * P.solutionHessian (d (d (x,0))) ![(1,0),(1,0)] at hgrad1
  change J.gradient (x,0) (0,1) = (1/64:ℝ) * P.solutionHessian (d (d (x,0))) ![(0,1),(1,0)] at hgrad2
  change v (d (x,0)) = (1/4:ℝ) * P.solutionGradient (d (d (x,0))) (1,0) at hvalue
  rw [hsquare] at hgrad1 hgrad2 hvalue
  rw [hsym] at hgrad2
  rw [hgrad1,hgrad2,hvalue]
  simp only [costaGTScaledBeta1,costaGTScaledBeta2,costaGTTangentialRobinData]
  have hxscale : (1/4:ℝ) * ((1/4:ℝ)*x) = (1/16:ℝ)*x := by ring
  rw [hxscale]
  nlinarith [hrobin]

end SteklovLean.Costa

module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import SteklovLean.Costa.BoundaryCompactSmoothBounds
public import SteklovLean.Costa.BoundaryDifferenceTangentialTrace
public import SteklovLean.Costa.BoundedWeightedRobinTrace

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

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


/-- Smooth oblique vectors and a C¹,α Robin derivative give the precise bounds required by the trace Schauder step. -/
theorem costaGTBoundary_smoothVector_holderDerivative_bounds
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hβ : ∀ b ∈ [P.beta1,P.beta2], ∀ x ∈ costaGTBoundaryInterval,
      ContDiffAt ℝ 3 b x)
    (M0 L0 : ℝ) (hM0 : 0 ≤ M0) (hL0 : 0 ≤ L0)
    (hg : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      costaGTRealHolderBound (Ioo (-(1/32:ℝ)) (1/32)) K.alpha M0 L0 (deriv P.boundaryDerivative)) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ b ∈ [P.beta1,P.beta2],
        (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
        (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
        (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ M) ∧
        (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ M) ∧
        (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
          dist (deriv b x) (deriv b y) ≤ L * dist x y ^ (K.alpha : ℝ)) ∧
        (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
          dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ L * dist x y ^ (K.alpha : ℝ))) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ M) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ L * dist x y ^ (K.alpha : ℝ)) := by
  have hα : K.alpha ≤ 1 := le_of_lt K.alpha_lt_one
  have hderiv {f : ℝ → ℝ} {n : ℕ} {x : ℝ} (hf : ContDiffAt ℝ (n+1) f x) :
      ContDiffAt ℝ n (deriv f) x := by
    have h := hf.fderiv_right (m := n) (by simp)
    simpa only [fderiv_apply_one_eq_deriv] using h.clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hβ1 := hβ P.beta1 (by simp)
  have hβ2 := hβ P.beta2 (by simp)
  have hd1 (x) (hx : x ∈ costaGTBoundaryInterval) : ContDiffAt ℝ 2 (deriv P.beta1) x := by
    exact hderiv (n := 2) ((hβ1 x hx).of_le (by exact_mod_cast (show 2+1 ≤ 3 by omega)))
  have hd2 (x) (hx : x ∈ costaGTBoundaryInterval) : ContDiffAt ℝ 2 (deriv P.beta2) x := by
    exact hderiv (n := 2) ((hβ2 x hx).of_le (by exact_mod_cast (show 2+1 ≤ 3 by omega)))
  have hdd1 (x) (hx : x ∈ costaGTBoundaryInterval) : ContDiffAt ℝ 1 (deriv (deriv P.beta1)) x :=
    hderiv (n := 1) ((hd1 x hx).of_le (by exact_mod_cast (show 1+1 ≤ 2 by omega)))
  have hdd2 (x) (hx : x ∈ costaGTBoundaryInterval) : ContDiffAt ℝ 1 (deriv (deriv P.beta2)) x :=
    hderiv (n := 1) ((hd2 x hx).of_le (by exact_mod_cast (show 1+1 ≤ 2 by omega)))
  obtain ⟨M1,L1,hM1,hL1,hb1,hh1⟩ := costaGTBoundary_compact_C1_bounds K.alpha hα _
    (fun x hx => (hd1 x hx).of_le (by norm_num))
  obtain ⟨M2,L2,hM2,hL2,hb2,hh2⟩ := costaGTBoundary_compact_C1_bounds K.alpha hα _ hdd1
  obtain ⟨M3,L3,hM3,hL3,hb3,hh3⟩ := costaGTBoundary_compact_C1_bounds K.alpha hα _
    (fun x hx => (hd2 x hx).of_le (by norm_num))
  obtain ⟨M4,L4,hM4,hL4,hb4,hh4⟩ := costaGTBoundary_compact_C1_bounds K.alpha hα _ hdd2
  let M := M1+M2+M3+M4+M0
  let L := L1+L2+L3+L4+L0
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hsub : Ioo (-(1/32:ℝ)) (1/32) ⊆ costaGTBoundaryInterval := Ioo_subset_Icc_self
  refine ⟨M,L,hM,hL,?_,?_,?_,?_⟩
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · refine ⟨fun x hx => (hβ1 x (hsub hx)).differentiableAt (by norm_num),
        fun x hx => (hd1 x (hsub hx)).differentiableAt (by norm_num),?_,?_,?_,?_⟩
      · intro x hx; exact (hb1 x (hsub hx)).trans (by dsimp [M]; linarith)
      · intro x hx; exact (hb2 x (hsub hx)).trans (by dsimp [M]; linarith)
      · intro x hx y hy; exact (hh1 x (hsub hx) y (hsub hy)).trans
          (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (Real.rpow_nonneg dist_nonneg _))
      · intro x hx y hy; exact (hh2 x (hsub hx) y (hsub hy)).trans
          (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (Real.rpow_nonneg dist_nonneg _))
    · refine ⟨fun x hx => (hβ2 x (hsub hx)).differentiableAt (by norm_num),
        fun x hx => (hd2 x (hsub hx)).differentiableAt (by norm_num),?_,?_,?_,?_⟩
      · intro x hx; exact (hb3 x (hsub hx)).trans (by dsimp [M]; linarith)
      · intro x hx; exact (hb4 x (hsub hx)).trans (by dsimp [M]; linarith)
      · intro x hx y hy; exact (hh3 x (hsub hx) y (hsub hy)).trans
          (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (Real.rpow_nonneg dist_nonneg _))
      · intro x hx y hy; exact (hh4 x (hsub hx) y (hsub hy)).trans
          (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (Real.rpow_nonneg dist_nonneg _))
  · intro z hz
    exact hg.1 z hz
  · intro z hz
    exact (hg.2.1 z hz).trans (by dsimp [M]; linarith)
  · intro x hx y hy
    exact (hg.2.2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (Real.rpow_nonneg dist_nonneg _))


/-- A closed-half-square C¹,α jet gives a bounded Hölder tangential
trace on the inner square, including the actual boundary. -/
theorem costaGTInner_tangentialTrace_bounds_of_C1Holder
    (α C : ℝ≥0) (hα : 0 < α) (f : CostaGTPlane → ℝ)
    (hf : ContDiffOn ℝ 1 f costaGTOuterHalfSquare)
    (hD : HolderOnWith C α (fderivWithin ℝ f costaGTOuterHalfSquare) costaGTOuterHalfSquare) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∃ df : CostaGTPlane → ℝ,
      (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
      (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ M) ∧
      (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ L * dist x y ^ (α:ℝ)) := by
  let S := costaGTOuterHalfSquare
  let D := fderivWithin ℝ f S
  let E : (CostaGTPlane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1,0)
  let df := E ∘ D
  have hE : LipschitzOnWith ‖E‖₊ E Set.univ := E.lipschitzWith.lipschitzOnWith
  have hdf : HolderOnWith (‖E‖₊*C) α df S := by
    simpa [df,D,Function.comp_def] using hE.holderOnWith.comp hD (by intro z hz; trivial)
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (hdf.continuousOn hα)
  have hsub : costaGTInnerHalfSquare ⊆ S := fun z hz =>
    (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1
  have hder (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquareInterior) : HasFDerivAt f (D z) z := by
    have hz' : z ∈ interior S := hz
    have hns : S ∈ 𝓝 z := Filter.mem_of_superset (isOpen_interior.mem_nhds hz') interior_subset
    have hfn := (hf z (interior_subset hz')).contDiffAt hns
    have heq : fderivWithin ℝ f S z = fderiv ℝ f z := fderivWithin_of_mem_nhds hns
    simpa [D,heq] using (hfn.differentiableAt (by norm_num)).hasFDerivAt
  have htrace := costaGTInner_tangentialTrace_of_oneSidedJet f D hf.continuousOn
    (hD.continuousOn hα) hder
  refine ⟨max M 0,‖E‖₊*C,le_max_right _ _,by positivity,df,?_,?_,?_⟩
  · intro z hz
    exact htrace z hz
  · intro z hz
    exact (hM z (hsub hz)).trans (le_max_left _ _)
  · intro x hx y hy
    exact hdf.dist_le (hsub hx) (hsub hy)

/-- A bounded linear reading preserves a C¹,α within-jet on the outer square. -/
theorem costaGTOuter_linearReading_C1Holder
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (α C : ℝ≥0) (f : CostaGTPlane → Y) (L : Y →L[ℝ] Z)
    (hf : ContDiffOn ℝ 1 f costaGTOuterHalfSquare)
    (hD : HolderOnWith C α (fderivWithin ℝ f costaGTOuterHalfSquare) costaGTOuterHalfSquare) :
    ContDiffOn ℝ 1 (L ∘ f) costaGTOuterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A α (fderivWithin ℝ (L ∘ f) costaGTOuterHalfSquare)
      costaGTOuterHalfSquare := by
  let S := costaGTOuterHalfSquare
  let R : (CostaGTPlane →L[ℝ] Y) →L[ℝ] (CostaGTPlane →L[ℝ] Z) :=
    (ContinuousLinearMap.compL ℝ CostaGTPlane Y Z) L
  have hR : LipschitzOnWith ‖R‖₊ R Set.univ := R.lipschitzWith.lipschitzOnWith
  have hh := hR.holderOnWith.comp hD (by intro z hz; trivial)
  have heq (z : CostaGTPlane) (hz : z ∈ S) :
      fderivWithin ℝ (L ∘ f) S z = R (fderivWithin ℝ f S z) := by
    have hfd := ((hf z hz).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    exact (L.hasFDerivAt.comp_hasFDerivWithinAt z hfd).fderivWithin
      (costaGTOuterHalfSquare_uniqueDiffOn z hz)
  refine ⟨L.contDiff.comp_contDiffOn hf,‖R‖₊*C,?_⟩
  intro x hx y hy
  rw [heq x hx,heq y hy]
  simpa [R,Function.comp_def] using hh x hx y hy

/-- Source and principal C¹,α jets, with zero lower-order terms, supply
all seven tangential coefficient traces required by the Schauder argument. -/
theorem costaGTFlatObliqueProblem_tangentialCoefficientControls_of_C1Holder
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (Cs CA : ℝ≥0)
    (hs : ContDiffOn ℝ 1 P.source costaGTOuterHalfSquare)
    (hsH : HolderOnWith Cs K.alpha (fderivWithin ℝ P.source costaGTOuterHalfSquare) costaGTOuterHalfSquare)
    (hA : ContDiffOn ℝ 1 (fun z => (P.a11 z,P.a12 z,P.a22 z)) costaGTOuterHalfSquare)
    (hAH : HolderOnWith CA K.alpha
      (fderivWithin ℝ (fun z => (P.a11 z,P.a12 z,P.a22 z)) costaGTOuterHalfSquare)
      costaGTOuterHalfSquare) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      ∀ f ∈ [P.source,P.a11,P.a12,P.a22,P.b1,P.b2,P.c],
        ∃ df : CostaGTPlane → ℝ,
        (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
        (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ M) ∧
        (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
          dist (df x) (df y) ≤ L * dist x y ^ (K.alpha : ℝ)) := by
  let A := fun z => (P.a11 z,P.a12 z,P.a22 z)
  let π1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  obtain ⟨ha1,C1,ha1H⟩ := costaGTOuter_linearReading_C1Holder K.alpha CA A π1 hA hAH
  obtain ⟨ha2,C2,ha2H⟩ := costaGTOuter_linearReading_C1Holder K.alpha CA A π2 hA hAH
  obtain ⟨ha3,C3,ha3H⟩ := costaGTOuter_linearReading_C1Holder K.alpha CA A π3 hA hAH
  have ha1' : ContDiffOn ℝ 1 P.a11 costaGTOuterHalfSquare := by simpa [A,π1,Function.comp_def] using ha1
  have ha2' : ContDiffOn ℝ 1 P.a12 costaGTOuterHalfSquare := by simpa [A,π2,Function.comp_def] using ha2
  have ha3' : ContDiffOn ℝ 1 P.a22 costaGTOuterHalfSquare := by simpa [A,π3,Function.comp_def] using ha3
  have h1' : HolderOnWith C1 K.alpha (fderivWithin ℝ P.a11 costaGTOuterHalfSquare) costaGTOuterHalfSquare := by
    simpa [A,π1,Function.comp_def] using ha1H
  have h2' : HolderOnWith C2 K.alpha (fderivWithin ℝ P.a12 costaGTOuterHalfSquare) costaGTOuterHalfSquare := by
    simpa [A,π2,Function.comp_def] using ha2H
  have h3' : HolderOnWith C3 K.alpha (fderivWithin ℝ P.a22 costaGTOuterHalfSquare) costaGTOuterHalfSquare := by
    simpa [A,π3,Function.comp_def] using ha3H
  obtain ⟨M0,L0,hM0,hL0,d0,hd0,hb0,hh0⟩ :=
    costaGTInner_tangentialTrace_bounds_of_C1Holder K.alpha Cs K.alpha_pos P.source hs hsH
  obtain ⟨M1,L1,hM1,hL1,d1,hd1,hb1',hh1⟩ :=
    costaGTInner_tangentialTrace_bounds_of_C1Holder K.alpha C1 K.alpha_pos P.a11 ha1' h1'
  obtain ⟨M2,L2,hM2,hL2,d2,hd2,hb2',hh2⟩ :=
    costaGTInner_tangentialTrace_bounds_of_C1Holder K.alpha C2 K.alpha_pos P.a12 ha2' h2'
  obtain ⟨M3,L3,hM3,hL3,d3,hd3,hb3,hh3⟩ :=
    costaGTInner_tangentialTrace_bounds_of_C1Holder K.alpha C3 K.alpha_pos P.a22 ha3' h3'
  let M := M0+M1+M2+M3
  let L := L0+L1+L2+L3
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hmono (f df : CostaGTPlane → ℝ) (m l : ℝ) (hm : m ≤ M) (hl : l ≤ L)
      (hd : ∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0)
      (hb : ∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ m)
      (hh : ∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
        dist (df x) (df y) ≤ l * dist x y ^ (K.alpha : ℝ)) :
      ∃ df : CostaGTPlane → ℝ,
        (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
        (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ M) ∧
        (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
          dist (df x) (df y) ≤ L * dist x y ^ (K.alpha : ℝ)) := by
    refine ⟨df,hd,fun z hz => (hb z hz).trans hm,?_⟩
    intro x hx y hy
    exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg dist_nonneg _))
  refine ⟨M,L,hM,hL,?_⟩
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmono _ d0 M0 L0 (by dsimp [M]; linarith) (by dsimp [L]; linarith) hd0 hb0 hh0
  · exact hmono _ d1 M1 L1 (by dsimp [M]; linarith) (by dsimp [L]; linarith) hd1 hb1' hh1
  · exact hmono _ d2 M2 L2 (by dsimp [M]; linarith) (by dsimp [L]; linarith) hd2 hb2' hh2
  · exact hmono _ d3 M3 L3 (by dsimp [M]; linarith) (by dsimp [L]; linarith) hd3 hb3 hh3
  all_goals
    first | rw [hb1] | rw [hb2] | rw [hc]
    refine ⟨fun _ => 0,?_,?_,?_⟩
    · intro z hz
      exact hasDerivAt_const 0 0
    · intro z hz
      simpa using hM
    · intro x hx y hy
      simp only [dist_self]
      positivity

/-- Explicit analytic controls needed to repeat the corrected tangential
Schauder argument. All traces are one-sided at the actual boundary. -/
def CostaGTRepeatTangentialControls (K : CostaGTFlatObliqueControls)
    (P : CostaGTFlatObliqueProblem K) : Prop :=
  ∃ MC LC MB LB : ℝ, 0 ≤ MC ∧ 0 ≤ LC ∧ 0 ≤ MB ∧ 0 ≤ LB ∧
    (∀ f ∈ [P.source,P.a11,P.a12,P.a22,P.b1,P.b2,P.c],
      ∃ df : CostaGTPlane → ℝ,
        (∀ z ∈ costaGTInnerHalfSquare, HasDerivAt (fun t : ℝ => f (z+(t,0))) (df z) 0) ∧
        (∀ z ∈ costaGTInnerHalfSquare, ‖df z‖ ≤ MC) ∧
        (∀ x ∈ costaGTInnerHalfSquare, ∀ y ∈ costaGTInnerHalfSquare,
          dist (df x) (df y) ≤ LC * dist x y ^ (K.alpha : ℝ))) ∧
    (∀ b ∈ [P.beta1,P.beta2],
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ b z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ (deriv b) z) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv b z‖ ≤ MB) ∧
      (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv (deriv b) z‖ ≤ MB) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv b x) (deriv b y) ≤ LB * dist x y ^ (K.alpha : ℝ)) ∧
      (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
        dist (deriv (deriv b) x) (deriv (deriv b) y) ≤ LB * dist x y ^ (K.alpha : ℝ))) ∧
    (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
    (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), ‖deriv P.boundaryDerivative z‖ ≤ MB) ∧
    (∀ x ∈ Ioo (-(1/32:ℝ)) (1/32), ∀ y ∈ Ioo (-(1/32:ℝ)) (1/32),
      dist (deriv P.boundaryDerivative x) (deriv P.boundaryDerivative y) ≤ LB * dist x y ^ (K.alpha : ℝ))

/-- The actual C¹,α bulk and boundary jets and smooth oblique vectors
construct every hypothesis of the repeated tangential Schauder estimate. -/
theorem costaGTFlatObliqueProblem_repeatTangentialControls_of_jets
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (hb1 : P.b1 = 0) (hb2 : P.b2 = 0) (hc : P.c = 0)
    (Cs CA : ℝ≥0)
    (hs : ContDiffOn ℝ 1 P.source costaGTOuterHalfSquare)
    (hsH : HolderOnWith Cs K.alpha (fderivWithin ℝ P.source costaGTOuterHalfSquare) costaGTOuterHalfSquare)
    (hA : ContDiffOn ℝ 1 (fun z => (P.a11 z,P.a12 z,P.a22 z)) costaGTOuterHalfSquare)
    (hAH : HolderOnWith CA K.alpha
      (fderivWithin ℝ (fun z => (P.a11 z,P.a12 z,P.a22 z)) costaGTOuterHalfSquare)
      costaGTOuterHalfSquare)
    (hβ : ∀ b ∈ [P.beta1,P.beta2], ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ 3 b x)
    (M0 L0 : ℝ) (hM0 : 0 ≤ M0) (hL0 : 0 ≤ L0)
    (hg : (∀ z ∈ Ioo (-(1/32:ℝ)) (1/32), DifferentiableAt ℝ P.boundaryDerivative z) ∧
      costaGTRealHolderBound (Ioo (-(1/32:ℝ)) (1/32)) K.alpha M0 L0 (deriv P.boundaryDerivative)) :
    CostaGTRepeatTangentialControls K P := by
  obtain ⟨MC,LC,hMC,hLC,hcoeff⟩ :=
    costaGTFlatObliqueProblem_tangentialCoefficientControls_of_C1Holder K P hb1 hb2 hc Cs CA hs hsH hA hAH
  obtain ⟨MB,LB,hMB,hLB,hbeta,hdiff,hbound,hholder⟩ :=
    costaGTBoundary_smoothVector_holderDerivative_bounds K P hβ M0 L0 hM0 hL0 hg
  exact ⟨MC,LC,MB,LB,hMC,hLC,hMB,hLB,hcoeff,hbeta,hdiff,hbound,hholder⟩

/-- The explicitly verified controls feed the existing corrected
one-sided tangential Schauder theorem. -/
theorem costaGTRepeatTangentialControls_hessianTrace
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (B H : ℝ≥0) (hP : CostaGTBoundaryVectorFirstOrderControls K P B H)
    (hc : CostaGTRepeatTangentialControls K P)
    (hreg : ∀ z ∈ interior costaGTQuarterHalfSquare,
      DifferentiableAt ℝ P.solutionHessian (costaGTSpatialDilation (1/4) z)) :
    ∃ A : ℝ≥0, ∃ T : CostaGTPlane → (CostaGTPlane [×2]→L[ℝ] ℝ),
      HolderOnWith A K.alpha T costaGTQuarterHalfSquare ∧
      ∀ z ∈ costaGTQuarterHalfSquare,
        HasDerivAt (fun t : ℝ => P.solutionHessian (costaGTSpatialDilation (1/4) z + (t,0))) (T z) 0 := by
  obtain ⟨MC,LC,MB,LB,hMC,hLC,hMB,hLB,hcoeff,hbeta,hd⟩ := hc
  exact costaGTHessianDifference_derivative_schauder_of_trace O K P B H hP MC LC MB LB
    hMC hLC hMB hLB hcoeff hbeta hd hreg

end SteklovLean.Costa

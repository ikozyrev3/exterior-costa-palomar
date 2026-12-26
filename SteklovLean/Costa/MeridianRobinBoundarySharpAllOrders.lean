module

public import SteklovLean.Costa.MeridianBoundaryCoefficientInputAllOrders
public import SteklovLean.Costa.MeridianBoundaryIntervalHolderAllOrders
public import SteklovLean.Costa.MeridianBoundaryTraceAllOrders
public import SteklovLean.Costa.MeridianSecondRobinHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- The exact Robin datum preserves its Cⁿ,α jet under finite-order
boundary-data jets; the boundary derivative need not be smooth. -/
theorem costaGTBoundary_tangentialRobinData_CnHolder_of_boundaryJets
    (n : ℕ) (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) (C CB : ℝ≥0)
    (hf : ContDiffOn ℝ (n+1) (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (n+1)
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hB : let B := fun x : ℝ => (deriv P.beta1 ((1/16:ℝ)*x),deriv P.beta2 ((1/16:ℝ)*x),
      P.boundaryDerivative ((1/16:ℝ)*x)); ContDiffOn ℝ n B costaGTBoundaryInterval)
    (hBH : let B := fun x : ℝ => (deriv P.beta1 ((1/16:ℝ)*x),deriv P.beta2 ((1/16:ℝ)*x),
      P.boundaryDerivative ((1/16:ℝ)*x)); HolderOnWith CB K.alpha
        (iteratedFDerivWithin ℝ n B costaGTBoundaryInterval) costaGTBoundaryInterval) :
    let I := costaGTBoundaryInterval
    let g := fun x : ℝ => costaGTTangentialRobinData K P ((1/16:ℝ)*x)
    ContDiffOn ℝ n g I ∧
    ∃ A : ℝ≥0, HolderOnWith A K.alpha (iteratedFDerivWithin ℝ n g I) I := by
  intro I g
  let J := fun q => (P.solution (costaGTSpatialDilation (1/4) q),
    P.solutionGradient (costaGTSpatialDilation (1/4) q))
  obtain ⟨hJ,CJ,hJH⟩ := costaGTQuarter_solutionGradient_joint_CnHolder n K P C hf hH
  obtain ⟨hT,CT,hTH⟩ := costaGTQuarter_boundaryTrace_CnHolder n K.alpha CJ J hJ hJH
  let T := fun x : ℝ => (P.solution (((1/16:ℝ)*x),0),P.solutionGradient (((1/16:ℝ)*x),0))
  have heq : (fun x : ℝ => J (((1/4:ℝ)*x),0)) = T := by
    funext x
    simp only [J,T]
    congr 2 <;> ext <;> simp [costaGTSpatialDilation,smul_eq_mul] <;> ring
  rw [heq] at hT hTH
  let B := fun x : ℝ => (deriv P.beta1 ((1/16:ℝ)*x),deriv P.beta2 ((1/16:ℝ)*x),
    P.boundaryDerivative ((1/16:ℝ)*x))
  obtain ⟨hP,CP,hPH⟩ := costaGTBoundary_pair_CnHolder n K.alpha CB CT B T hB hT hBH hTH
  let Φ : (ℝ × ℝ × ℝ) × (ℝ × (CostaGTPlane →L[ℝ] ℝ)) → ℝ := fun p =>
    p.1.2.2 - p.1.1 * p.2.2 (1,0) - p.1.2.1 * p.2.2 (0,1)
  have hΦ : ContDiff ℝ ∞ Φ := by
    have h1 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × (CostaGTPlane →L[ℝ] ℝ)) => p.2.2 (1,0)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1,0):CostaGTPlane)).contDiff.comp contDiff_snd.snd
    have h2 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × (ℝ × (CostaGTPlane →L[ℝ] ℝ)) => p.2.2 (0,1)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0,1):CostaGTPlane)).contDiff.comp contDiff_snd.snd
    exact (contDiff_fst.snd.snd.sub (contDiff_fst.fst.mul h1)).sub (contDiff_fst.snd.fst.mul h2)
  have hcomp := costaGTBoundary_localSmoothComposition_CnHolder n K.alpha CP K.alpha_pos K.alpha_lt_one.le
    (fun x => (B x,T x)) hP hPH Φ (fun x hx => hΦ.contDiffAt)
  simpa [g,Φ,B,T,costaGTTangentialRobinData,Function.comp_def] using hcomp

/-- Finite-order boundary derivative data suffice for the next exact
Robin datum; no smoothness of the boundary datum is assumed. -/
theorem costaGTBoundary_tangentialRobinData_CnHolder_of_finiteData
    (n : ℕ) (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) (C CD : ℝ≥0)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (hdata : ContDiffOn ℝ n P.boundaryDerivative costaGTBoundaryInterval)
    (hdataH : HolderOnWith CD K.alpha (iteratedFDerivWithin ℝ n P.boundaryDerivative costaGTBoundaryInterval)
      costaGTBoundaryInterval)
    (hf : ContDiffOn ℝ (n+1) (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (n+1)
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let I := costaGTBoundaryInterval
    let g := fun x : ℝ => costaGTTangentialRobinData K P ((1/16:ℝ)*x)
    ContDiffOn ℝ n g I ∧
    ∃ A : ℝ≥0, HolderOnWith A K.alpha (iteratedFDerivWithin ℝ n g I) I := by
  let I := costaGTBoundaryInterval
  let d := fun x : ℝ => (1/16:ℝ) * x
  let V := fun x : ℝ => (deriv P.beta1 (d x),deriv P.beta2 (d x))
  have hmap (x : ℝ) (hx : x ∈ I) : d x ∈ I := by
    change x ∈ Icc (-(1/32:ℝ)) (1/32) at hx
    change (1/16:ℝ)*x ∈ Icc (-(1/32:ℝ)) (1/32)
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hV (x : ℝ) (hx : x ∈ I) : ContDiffAt ℝ ∞ V x := by
    have hscale : ContDiffAt ℝ ∞ d x := by
      simpa [d,smul_eq_mul] using (contDiffAt_id : ContDiffAt ℝ ∞ (fun x : ℝ => x) x).const_smul (1/16:ℝ)
    have h1 := ((hβ _ (hmap x hx)).1.derivWithin (m := ∞) (by simp)).comp x hscale
    have h2 := ((hβ _ (hmap x hx)).2.derivWithin (m := ∞) (by simp)).comp x hscale
    exact h1.prodMk h2
  have hVn : ContDiffOn ℝ n V I := by intro x hx; exact ((hV x hx).of_le (by simp)).contDiffWithinAt
  have hder : ContDiffOn ℝ 1 (iteratedFDeriv ℝ n V) I := by
    intro x hx
    exact ((hV x hx).iteratedFDeriv_right (i := n) (m := 1) (by simp)).contDiffWithinAt
  have hc : IsCompact I := isCompact_Icc
  have hv : Convex ℝ I := convex_Icc _ _
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  obtain ⟨A,hA⟩ := hder.exists_lipschitzOnWith one_ne_zero hv hc
  obtain ⟨A',hA'⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨A,hA.holderOnWith⟩ K.alpha_lt_one.le hc.isBounded
  have hVH : HolderOnWith A' K.alpha (iteratedFDerivWithin ℝ n V I) I := by
    intro x hx y hy
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu ((hV x hx).of_le (by simp)) hx,
      iteratedFDerivWithin_eq_iteratedFDeriv hu ((hV y hy).of_le (by simp)) hy]
    exact hA' x hx y hy
  obtain ⟨hD,CE,hDH⟩ := costaGTBoundary_sixteenth_CnHolder n K.alpha CD P.boundaryDerivative hdata hdataH
  obtain ⟨hpair,CP,hpairH⟩ := costaGTBoundary_pair_CnHolder n K.alpha A' CE V
    (P.boundaryDerivative ∘ d) hVn hD hVH hDH
  let Ψ : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun p => (p.1.1,p.1.2,p.2)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
  obtain ⟨hB,CB,hBH⟩ := costaGTBoundary_localSmoothComposition_CnHolder n K.alpha CP
    K.alpha_pos K.alpha_lt_one.le (fun x => (V x,(P.boundaryDerivative ∘ d) x)) hpair hpairH Ψ
    (fun x hx => hΨ.contDiffAt)
  apply costaGTBoundary_tangentialRobinData_CnHolder_of_boundaryJets n K P C CB hf hH
  · simpa [Ψ,V,d,Function.comp_def] using hB
  · simpa [Ψ,V,d,Function.comp_def] using hBH

/-- The actual scaled tangential Robin datum inherits the full Cⁿ,α jet
from the Cⁿ⁺¹,α height, without losing the top Hölder derivative. -/
theorem costaGTBoundary_tangentialRobinData_sharp_CnHolder
    (n : ℕ) (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) (C : ℝ≥0)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (hd : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.boundaryDerivative x)
    (hf : ContDiffOn ℝ (n+1) (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (n+1)
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let I := costaGTBoundaryInterval
    let g := fun x : ℝ => costaGTTangentialRobinData K P ((1/16:ℝ)*x)
    ContDiffOn ℝ n g I ∧
    ∃ A : ℝ≥0, HolderOnWith A K.alpha (iteratedFDerivWithin ℝ n g I) I := by
  let I := costaGTBoundaryInterval
  have hdreg : ContDiffOn ℝ n P.boundaryDerivative I := by
    intro x hx
    exact ((hd x hx).of_le (by simp)).contDiffWithinAt
  have hder : ContDiffOn ℝ 1 (iteratedFDeriv ℝ n P.boundaryDerivative) I := by
    intro x hx
    exact ((hd x hx).iteratedFDeriv_right (i := n) (m := 1) (by simp)).contDiffWithinAt
  have hc : IsCompact I := isCompact_Icc
  have hv : Convex ℝ I := convex_Icc _ _
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  obtain ⟨A,hA⟩ := hder.exists_lipschitzOnWith one_ne_zero hv hc
  obtain ⟨A',hA'⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨A,hA.holderOnWith⟩ K.alpha_lt_one.le hc.isBounded
  have hdH : HolderOnWith A' K.alpha (iteratedFDerivWithin ℝ n P.boundaryDerivative I) I := by
    intro x hx y hy
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu ((hd x hx).of_le (by simp)) hx,
      iteratedFDerivWithin_eq_iteratedFDeriv hu ((hd y hy).of_le (by simp)) hy]
    exact hA' x hx y hy
  exact costaGTBoundary_tangentialRobinData_CnHolder_of_finiteData n K P C A' hβ hdreg hdH hf hH


/-- The next differentiated boundary datum inherits Cⁿ,α from finite-order
input boundary data, the height jet, and the exact derivative identity. -/
theorem costaGTBoundary_scaledRobinDerivative_CnHolder_of_finiteData
    (n : ℕ) (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) (C CD : ℝ≥0)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (hdata : ContDiffOn ℝ (n+1) P.boundaryDerivative costaGTBoundaryInterval)
    (hdataH : HolderOnWith CD K.alpha (iteratedFDerivWithin ℝ (n+1) P.boundaryDerivative costaGTBoundaryInterval)
      costaGTBoundaryInterval)
    (hf : ContDiffOn ℝ (n+2) (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (n+2)
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
 :
    let I := costaGTBoundaryInterval
    let d := fun x : ℝ => (1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x)
    ContDiffOn ℝ n d I ∧
    ∃ A : ℝ≥0, HolderOnWith A K.alpha (iteratedFDerivWithin ℝ n d I) I := by
  intro I d
  let g := fun x : ℝ => costaGTTangentialRobinData K P ((1/16:ℝ)*x)
  have hbd (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (fun t => (1/4:ℝ) * costaGTTangentialRobinData K P ((1/16:ℝ)*t))
        ((1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x)) x := by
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
      ((hdata y hyI).contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset)).differentiableAt (by push_cast; simp)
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
    · rfl
  obtain ⟨hreg,CG,hGH⟩ := costaGTBoundary_tangentialRobinData_CnHolder_of_finiteData (n+1) K P C CD hβ hdata hdataH
    (by convert hf using 1 <;> push_cast <;> norm_num [add_assoc])
    (by convert hH using 1 <;> congr 1 <;> omega)
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  let D := fderivWithin ℝ g I
  have hD : ContDiffOn ℝ n D I := by
    intro x hx
    exact (hreg x hx).fderivWithin_right hu (by push_cast; simp) hx
  obtain ⟨CD,hDH⟩ := costaGTBoundary_gradientWithinHolder_of_next n K.alpha CG g hGH
  let E : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := (1/4:ℝ) • ContinuousLinearMap.apply ℝ ℝ (1:ℝ)
  have hE : ∀ x ∈ I, ContDiffAt ℝ ∞ E (D x) := by intro x hx; exact E.contDiff.contDiffAt
  obtain ⟨hcomp,CE,hcompH⟩ := costaGTBoundary_localSmoothComposition_CnHolder n K.alpha CD
    K.alpha_pos K.alpha_lt_one.le D hD hDH E hE
  have heq : Set.EqOn d (E ∘ D) I := by
    intro x hx
    have hgd : HasDerivAt g (4*d x) x := by
      have h := (hbd x hx).const_mul (4:ℝ)
      convert h using 1 <;> simp [g,d] <;> ring
    have hdw : derivWithin g I x = 4*d x := hgd.hasDerivWithinAt.derivWithin (hu x hx)
    change d x = (1/4:ℝ) * (fderivWithin ℝ g I x) 1
    rw [← derivWithin,hdw]
    ring
  refine ⟨hcomp.congr heq,CE,?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_congr heq hx n,iteratedFDerivWithin_congr heq hy n]
  exact hcompH x hx y hy


/-- Recover the assembled Robin value and derivative bounds from the sharp
boundary jet and the exact boundary derivative identity. -/
theorem costaGTBoundary_tangentialRobinData_bounds_from_sharp
    (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) (C : ℝ≥0)
    (hβ : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.beta1 x ∧ ContDiffAt ℝ ∞ P.beta2 x)
    (hd : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ P.boundaryDerivative x)
    (hf : ContDiffOn ℝ 3 (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith C K.alpha (iteratedFDerivWithin ℝ 3
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare)
    (hbd : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt (fun t => (1/4:ℝ) * costaGTTangentialRobinData K P ((1/16:ℝ)*t))
        ((1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x)) x) :
    ∃ A' M' L' : ℝ, 0 ≤ A' ∧ 0 ≤ M' ∧ 0 ≤ L' ∧
      (∀ x ∈ costaGTBoundaryInterval,
        ‖(1/4:ℝ) * costaGTTangentialRobinData K P ((1/16:ℝ)*x)‖ ≤ A' ∧
        HasDerivAt (fun t => (1/4:ℝ) * costaGTTangentialRobinData K P ((1/16:ℝ)*t))
          ((1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x)) x) ∧
      costaGTRealHolderBound costaGTBoundaryInterval K.alpha M' L'
        (fun x => (1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x)) := by
  let I := costaGTBoundaryInterval
  let g := fun x : ℝ => costaGTTangentialRobinData K P ((1/16:ℝ)*x)
  let d := fun x : ℝ => (1/64:ℝ) * deriv (costaGTTangentialRobinData K P) ((1/16:ℝ)*x)
  obtain ⟨hreg,_,_⟩ := costaGTBoundary_tangentialRobinData_sharp_CnHolder 2 K P C hβ hd hf hH
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  have hc : IsCompact I := isCompact_Icc
  have hv : Convex ℝ I := convex_Icc _ _
  have hgrad : ContDiffOn ℝ 1 (fderivWithin ℝ g I) I := by
    intro x hx
    exact (hreg x hx).fderivWithin_right hu (by norm_num) hx
  obtain ⟨N,hN⟩ := hgrad.exists_lipschitzOnWith one_ne_zero hv hc
  obtain ⟨N',hNH⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨N,hN.holderOnWith⟩ K.alpha_lt_one.le hc.isBounded
  let E : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := (1/4:ℝ) • ContinuousLinearMap.apply ℝ ℝ (1:ℝ)
  have hE : LipschitzOnWith ‖E‖₊ E Set.univ := E.lipschitzWith.lipschitzOnWith
  have hh := hE.holderOnWith.comp hNH (by intro x hx; trivial)
  have heq (x : ℝ) (hx : x ∈ I) : d x = E (fderivWithin ℝ g I x) := by
    have hgd : HasDerivAt g (4*d x) x := by
      have h := (hbd x hx).const_mul (4:ℝ)
      convert h using 1 <;> simp [g,d] <;> ring
    have hdw : derivWithin g I x = 4*d x := hgd.hasDerivWithinAt.derivWithin (hu x hx)
    change d x = (1/4:ℝ) * (fderivWithin ℝ g I x) 1
    rw [← derivWithin,hdw]
    ring
  have hdH : HolderOnWith (‖E‖₊*N') K.alpha d I := by
    intro x hx y hy
    rw [heq x hx,heq y hy]
    simpa [E,Function.comp_def] using hh x hx y hy
  obtain ⟨M,L,hM,hL,hbound⟩ := costaGTBoundaryFiniteHolder_of_holderOnWith K.alpha (‖E‖₊*N') K.alpha_pos d hdH
  have hvalue : ContinuousOn (fun x => (1/4:ℝ) * g x) I := continuousOn_const.mul hreg.continuousOn
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hvalue
  refine ⟨max A 0,M,L,le_max_right _ _,hM,hL,?_,hbound⟩
  intro x hx
  exact ⟨(hA x hx).trans (le_max_left _ _),hbd x hx⟩

end SteklovLean.Costa

module

public import SteklovLean.Costa.MeridianBoundaryCoefficientInputAllOrders

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- The original height and gradient at the iteratively scaled point are Cⁿ,α
when the actual rescaled problem has a Cⁿ⁺¹,α solution jet. -/
theorem costaGTIteratedQuarter_originalSolutionInput_CnHolder
    (j : ℕ) (r : ℝ) (hr : r ≠ 0) (n : ℕ) (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K)
    (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
    (hα : Kq.alpha = K.alpha)
    (hsol : let d := costaGTSpatialDilation (1/4); Q.solution = fun z => P.solution (d^[j] z))
    (hgrad : let d := costaGTSpatialDilation (1/4); ∀ z ∈ costaGTOuterHalfSquare,
      ∀ w : CostaGTPlane, Q.solutionGradient z w = r * P.solutionGradient (d^[j] z) w)
    (C : ℝ≥0)
    (hf : ContDiffOn ℝ (n+1) (fun q => Q.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith C Kq.alpha (iteratedFDerivWithin ℝ (n+1)
      (fun q => Q.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let J := fun q => (P.solution (d^[j] (d q)),P.solutionGradient (d^[j] (d q)))
    ContDiffOn ℝ n J costaGTQuarterHalfSquare ∧ ∃ A : ℝ≥0,
      HolderOnWith A K.alpha (iteratedFDerivWithin ℝ n J costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  intro d J
  let I := fun q => (Q.solution (d q),Q.solutionGradient (d q))
  let Φ : (ℝ × (CostaGTPlane →L[ℝ] ℝ)) → (ℝ × (CostaGTPlane →L[ℝ] ℝ)) :=
    fun x => (x.1,r⁻¹ • x.2)
  obtain ⟨hI,CI,hIH⟩ := costaGTQuarter_solutionGradient_joint_CnHolder n Kq Q C hf hH
  have hΦ : ∀ z ∈ costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ Φ (I z) := by
    intro z hz
    dsimp [Φ]
    fun_prop
  obtain ⟨hreg,A,hAH⟩ := costaGTQuarter_localSmoothComposition_CnHolder n Kq.alpha CI
    Kq.alpha_pos Kq.alpha_lt_one.le I hI hIH Φ hΦ
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have heq : Set.EqOn J (Φ ∘ I) costaGTQuarterHalfSquare := by
    intro z hz
    have hz' : d z ∈ costaGTOuterHalfSquare := hsub (costaGTQuarterDilation_outer_to_quarter (hsub hz))
    have hg : Q.solutionGradient (d z) = r • P.solutionGradient (d^[j] (d z)) := by
      apply ContinuousLinearMap.ext
      intro w
      simpa [d,smul_eq_mul] using hgrad (d z) hz' w
    change (P.solution (d^[j] (d z)),P.solutionGradient (d^[j] (d z))) =
      (Q.solution (d z),r⁻¹ • Q.solutionGradient (d z))
    rw [hsol,hg,smul_smul]
    simp [d,hr]
  refine ⟨hreg.congr heq,A,?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_congr heq hx n,iteratedFDerivWithin_congr heq hy n,← hα]
  exact hAH x hx y hy

/-- Add the true smooth physical article chart to the rescaled height input. -/
theorem costaActualGTChart_iterated_physicalSolutionInput_CnHolder
    (j : ℕ) (r : ℝ) (hr : r ≠ 0) (n : ℕ)
    (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
    (hα : Kq.alpha = K.alpha)
    (hsol : let d := costaGTSpatialDilation (1/4); Q.solution = fun z => W.problem.solution (d^[j] z))
    (hgrad : let d := costaGTSpatialDilation (1/4); ∀ z ∈ costaGTOuterHalfSquare,
      ∀ w : CostaGTPlane, Q.solutionGradient z w = r * W.problem.solutionGradient (d^[j] z) w)
    (C : ℝ≥0)
    (hf : ContDiffOn ℝ (n+1) (fun q => Q.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith C Kq.alpha (iteratedFDerivWithin ℝ (n+1)
      (fun q => Q.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let d := costaGTSpatialDilation (1/4)
    let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
    let J := fun q => (ψ (d^[j] (d q)),
      (W.problem.solution (d^[j] (d q)),W.problem.solutionGradient (d^[j] (d q))))
    ContDiffOn ℝ n J costaGTQuarterHalfSquare ∧ ∃ A : ℝ≥0,
      HolderOnWith A K.alpha (iteratedFDerivWithin ℝ n J costaGTQuarterHalfSquare) costaGTQuarterHalfSquare := by
  intro d ψ J
  let m := fun q => d^[j] (d q)
  let f := fun q => ψ (m q)
  let g := fun q => (W.problem.solution (m q),W.problem.solutionGradient (m q))
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz => (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap : MapsTo m costaGTQuarterHalfSquare costaGTOuterHalfSquare := by
    intro z hz
    have hd : MapsTo d costaGTQuarterHalfSquare costaGTQuarterHalfSquare :=
      fun _ hx => costaGTQuarterDilation_outer_to_quarter (hsub hx)
    exact hsub (hd.iterate j (hd hz))
  have hm (q : CostaGTPlane) : ContDiffAt ℝ ∞ m q := by
    have hd : ContDiff ℝ ∞ d := contDiff_id.const_smul (1/4:ℝ)
    have hi : ∀ i : ℕ, ContDiff ℝ ∞ (d^[i]) := by
      intro i
      induction i with
      | zero => exact contDiff_id
      | succ i ih => exact ih.comp hd
    exact ((hi j).comp hd).contDiffAt
  have hψ (q : CostaGTPlane) (hq : q ∈ costaGTQuarterHalfSquare) : ContDiffAt ℝ ∞ f q := by
    exact (costaGTPhysicalArticleMap_contDiffAt_smooth s W.rho W.rho_pos W.rho_le W.gamma t₀ W.chart
      (m q) (hmap hq)).comp q (hm q)
  obtain ⟨hf0,CF,hFH⟩ := costaGTQuarter_smooth_CnHolder n K.alpha K.alpha_lt_one.le f hψ
  obtain ⟨hg,CG,hGH⟩ := costaGTIteratedQuarter_originalSolutionInput_CnHolder j r hr n K W.problem Kq Q hα hsol hgrad C hf hH
  exact costaGTQuarter_pair_CnHolder n K.alpha CF CG f g hf0 hg hFH hGH

end SteklovLean.Costa

module

public import SteklovLean.Costa.MeridianBoundaryHolderAllOrders

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Set Metric Filter Manifold
open scoped NNReal ENNReal ContDiff Topology Manifold RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 50000
set_option maxSynthPendingDepth 8

/-- A smooth map has a Hölder within-jet of every finite order on the compact quarter chart. -/
theorem costaGTQuarter_smooth_CnHolder
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (α : ℝ≥0) (hα : α ≤ 1) (f : CostaGTPlane → Y)
    (hf : ∀ z ∈ costaGTQuarterHalfSquare, ContDiffAt ℝ ∞ f z) :
    ContDiffOn ℝ n f costaGTQuarterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A α (iteratedFDerivWithin ℝ n f costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  have hcompact : IsCompact costaGTQuarterHalfSquare := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ costaGTQuarterHalfSquare := (convex_Icc _ _).prod (convex_Icc _ _)
  have hfn : ContDiffOn ℝ n f costaGTQuarterHalfSquare := by
    intro z hz
    exact ((hf z hz).of_le (by simp)).contDiffWithinAt
  have hder : ContDiffOn ℝ 1 (iteratedFDeriv ℝ n f) costaGTQuarterHalfSquare := by
    intro z hz
    exact ((hf z hz).iteratedFDeriv_right (i := n) (m := 1) (by simp)).contDiffWithinAt
  obtain ⟨A,hA⟩ := hder.exists_lipschitzOnWith one_ne_zero hconv hcompact
  obtain ⟨A',hA'⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨A,hA.holderOnWith⟩ hα hcompact.isBounded
  refine ⟨hfn,A',?_⟩
  intro x hx y hy
  rw [iteratedFDerivWithin_eq_iteratedFDeriv costaGTQuarter_uniqueDiffOn
    ((hf x hx).of_le (by simp)) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv costaGTQuarter_uniqueDiffOn
      ((hf y hy).of_le (by simp)) hy]
  exact hA' x hx y hy

/-- The actual scaled value and original gradient have the expected joint finite-order Hölder jet. -/
theorem costaGTQuarter_solutionGradient_joint_CnHolder
    (n : ℕ) (K : CostaGTFlatObliqueControls) (P : CostaGTFlatObliqueProblem K) (C : ℝ≥0)
    (hf : ContDiffOn ℝ (n+1) (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hH : HolderOnWith C K.alpha (iteratedFDerivWithin ℝ (n+1)
      (fun q => P.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let J := fun q => (P.solution (costaGTSpatialDilation (1/4) q),
      P.solutionGradient (costaGTSpatialDilation (1/4) q))
    ContDiffOn ℝ n J costaGTQuarterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A K.alpha (iteratedFDerivWithin ℝ n J costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro J
  let S := costaGTQuarterHalfSquare
  let f := fun q => P.solution (costaGTSpatialDilation (1/4) q)
  let G := fun q => P.solutionGradient (costaGTSpatialDilation (1/4) q)
  let D := fderivWithin ℝ f S
  have hu : UniqueDiffOn ℝ S := costaGTQuarter_uniqueDiffOn
  have hD : ContDiffOn ℝ n D S := by
    intro z hz
    exact (hf z hz).fderivWithin_right hu (by push_cast; simp) hz
  obtain ⟨AD,hDH⟩ := costaGTQuarter_gradientWithinHolder_of_next n K.alpha C f hH
  have heq : Set.EqOn G (fun q => (4:ℝ) • D q) S := by
    intro q hq
    have hh := costaGTQuarter_compWithinDerivative P.solution P.solutionGradient
      (costaGTFlatObliqueProblem_solution_hasFDerivWithinAt K P) q hq
    have hDq := hh.fderivWithin (hu q hq)
    change D q = (1/4:ℝ) • G q at hDq
    change G q = (4:ℝ) • D q
    rw [hDq,smul_smul]
    norm_num
  have hG : ContDiffOn ℝ n G S := (hD.const_smul (4:ℝ)).congr heq
  have hGjet (q : CostaGTPlane) (hq : q ∈ S) :
      iteratedFDerivWithin ℝ n G S q = (4:ℝ) • iteratedFDerivWithin ℝ n D S q := by
    calc
      iteratedFDerivWithin ℝ n G S q = iteratedFDerivWithin ℝ n (fun z => (4:ℝ) • D z) S q :=
        iteratedFDerivWithin_congr heq hq n
      _ = (4:ℝ) • iteratedFDerivWithin ℝ n D S q :=
        iteratedFDerivWithin_const_smul_apply (𝕜 := ℝ) (i := n) (a := (4:ℝ))
          (f := D) (s := S) (x := q) (hD q hq) hu hq
  let L : (CostaGTPlane [×n]→L[ℝ] (CostaGTPlane →L[ℝ] ℝ)) →L[ℝ]
      (CostaGTPlane [×n]→L[ℝ] (CostaGTPlane →L[ℝ] ℝ)) := (4:ℝ) • ContinuousLinearMap.id ℝ _
  have hLip : LipschitzOnWith ‖L‖₊ L Set.univ := L.lipschitzWith.lipschitzOnWith
  have hLH := hLip.holderOnWith.comp hDH (by intro z hz; trivial)
  have hGH : HolderOnWith (‖L‖₊*AD) K.alpha (iteratedFDerivWithin ℝ n G S) S := by
    intro x hx y hy
    rw [hGjet x hx,hGjet y hy]
    simpa [L,Function.comp_def] using hLH x hx y hy
  have hlow : ContDiffOn ℝ 1 (iteratedFDerivWithin ℝ n f S) S := by
    intro z hz
    exact (hf z hz).iteratedFDerivWithin_right hu (by push_cast; simp [add_comm]) hz
  have hcompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨A,hA⟩ := hlow.exists_lipschitzOnWith one_ne_zero hconv hcompact
  obtain ⟨AF,hFH⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨A,hA.holderOnWith⟩ K.alpha_lt_one.le hcompact.isBounded
  have hfn : ContDiffOn ℝ n f S := hf.of_le (by exact_mod_cast Nat.le_succ n)
  exact costaGTQuarter_pair_CnHolder n K.alpha AF (‖L‖₊*AD) f G hfn hG hFH hGH

/-- The physical chart coordinate, actual solution and its full gradient
jointly form a Cⁿ,α input jet on the closed quarter square. -/
theorem costaActualGTChart_quarter_physicalSolutionInput_CnHolder
    (n : ℕ)
    (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (α : ℝ≥0) (K : CostaGTFlatObliqueControls)
    (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
    (W : CostaActualGTChartAssembly H s hs α u t₀ K)
    (Kq : CostaGTFlatObliqueControls) (Q : CostaGTFlatObliqueProblem Kq)
    (C : ℝ≥0)
    (hf : ContDiffOn ℝ (n+1) (fun q => Q.solution (costaGTSpatialDilation (1/4) q)) costaGTQuarterHalfSquare)
    (hthird : HolderOnWith C Kq.alpha
      (iteratedFDerivWithin ℝ (n+1) (fun q => Q.solution (costaGTSpatialDilation (1/4) q))
        costaGTQuarterHalfSquare) costaGTQuarterHalfSquare) :
    let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
    let J := fun q => (ψ (costaGTSpatialDilation (1/4) q),
      (Q.solution (costaGTSpatialDilation (1/4) q), Q.solutionGradient (costaGTSpatialDilation (1/4) q)))
    ContDiffOn ℝ n J costaGTQuarterHalfSquare ∧
    ∃ A : ℝ≥0, HolderOnWith A Kq.alpha (iteratedFDerivWithin ℝ n J costaGTQuarterHalfSquare)
      costaGTQuarterHalfSquare := by
  intro ψ J
  let d := costaGTSpatialDilation (1/4)
  let f := fun q => ψ (d q)
  let g := fun q => (Q.solution (d q),Q.solutionGradient (d q))
  have hsub : costaGTQuarterHalfSquare ⊆ costaGTOuterHalfSquare :=
    costaGTQuarterHalfSquare_subset_inner.trans (fun z hz =>
      (costaGTInnerHalfSquare_tangential_overlap 0 (by norm_num) hz).1)
  have hmap : MapsTo d costaGTQuarterHalfSquare costaGTOuterHalfSquare := by
    intro q hq
    exact hsub (costaGTQuarterDilation_outer_to_quarter (hsub hq))
  have hψ (q : CostaGTPlane) (hq : q ∈ costaGTQuarterHalfSquare) : ContDiffAt ℝ ∞ f q := by
    have hh := costaGTPhysicalArticleMap_contDiffAt_smooth s W.rho W.rho_pos W.rho_le W.gamma t₀ W.chart (d q) (hmap hq)
    exact hh.comp q ((contDiffAt_id : ContDiffAt ℝ ∞ (fun z : CostaGTPlane => z) q).const_smul (1/4:ℝ))
  have hsmooth0 := costaGTQuarter_smooth_CnHolder n Kq.alpha Kq.alpha_lt_one.le f hψ
  obtain ⟨hf2,AF,hF⟩ := hsmooth0
  have hjoint0 := costaGTQuarter_solutionGradient_joint_CnHolder n Kq Q C hf hthird
  obtain ⟨hg2,AG,hG⟩ := hjoint0
  exact costaGTQuarter_pair_CnHolder n Kq.alpha AF AG f g hf2 hg2 hF hG


end SteklovLean.Costa

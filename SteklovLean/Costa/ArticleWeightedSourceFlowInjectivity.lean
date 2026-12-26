module

public import SteklovLean.Costa.ArticleWeightedSourceEndFlow
public import SteklovLean.Costa.EndSourceInjectivity

@[expose] public section

/-! Injectivity at infinity of the actual variable-time perturbation, by
recovering the three source ends and separating their shifted graph images. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped Topology RealInnerProductSpace ContDiff NNReal

set_option maxHeartbeats 4000000

def costaArticleWeightedSourceActualFlowMap
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (q : CostaArticleExteriorDomain ε) : CostaAmbient :=
  costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
    (costaArticleWeightedSourceTime hHM ε hε hεscale α u
      ρ R normalExtension q)
    (costaEuclideanTorusMap q.val)


/-- One compact exceptional core and one horizontal threshold work for the
actual variable-time flow for every hole below `εbar` and every actual
weighted source with the `C ε` bound. Beyond that common threshold, source
recovery identifies points with one of the three actual ends, and the common
end-flow theorem separates and identifies their shifted graphs. -/
theorem exists_costaArticleWeightedSourceActualFlowMap_injective_at_infinity_uniform
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (C : ℝ) (hC : 0 < C)
    (εbar : ℝ) (hεbarSmall : εbar ≤ 1 / (8 * C))
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hspeed : ∀ q : costaRegularTorusOpen,
      (1 / 2 : ℝ) ≤ inner ℝ
        (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaEuclideanTorusMap q)) (costaUnitNormal q)) :
    ∃ K : Set costaRegularTorusOpen, IsCompact K ∧
      ∃ S : ℝ, 0 < S ∧
        ∀ (ε : ℝ) (hε : 0 < ε)
          (hεscale : ε < costaArticleScaleRadius hHM)
          (hεsmall : ε < εbar) (α : ℝ≥0)
          (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ‖u‖ ≤ C * ε →
          ∀ q r : CostaArticleExteriorDomain ε,
            q.val ∉ K → r.val ∉ K →
            S ≤ ‖costaTorusHorizontalPosition q.val.val‖ →
            S ≤ ‖costaTorusHorizontalPosition r.val.val‖ →
            costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
              ρ R hρ hgap normalExtension hF q =
            costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
              ρ R hρ hgap normalExtension hF r → q = r := by
  obtain ⟨Rcore, hRcore, _⟩ := exists_costaEndGraphs_ordered
  obtain ⟨K, hK, hrecover⟩ := exists_costa_compact_core_source_recovery Rcore
  obtain ⟨T, hT, D, hD, huniform⟩ :=
    exists_costaArticleWeightedSourceFlow_actual_end_graphs_uniform
      hHM C hC εbar hεbarSmall ρ R hρ hgap normalExtension hF hspeed
  obtain ⟨Treg, hTreg, hregularTail⟩ :=
    exists_costaArticleEndGraph_theta_gt_three_quarters
  let S := max (max Rcore T) (max D Treg)
  have hS : 0 < S := by dsimp [S]; positivity
  have hST : T ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have hSD : D ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hSreg : Treg ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, hK, S, hS, ?_⟩
  intro ε hε hεscale hεsmall α u hnorm
  obtain ⟨hflowTail, hdisjoint⟩ := huniform ε hε hεscale hεsmall α u hnorm
  obtain ⟨hdisjP, hdisjU, hdisjLU⟩ := hdisjoint

  let shiftedPlanar : CostaEndPlane → ℝ := fun x =>
    costaPlanarEndHeight x -
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaPlanarGraphParameter
        (costaEndPlaneCoordinate x) /
        costaArticlePlanarEndTheta (costaEndPlaneCoordinate x)
  let shiftedLower : CostaEndPlane → ℝ := fun x =>
    costaLowerEndHeight x +
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u
        (fun z => 1 / 2 + costaHalfGraphDisplacement z)
        (costaEndPlaneCoordinate x) /
        costaArticleLowerEndTheta (costaEndPlaneCoordinate x)
  let shiftedUpper : CostaEndPlane → ℝ := fun x =>
    costaUpperEndHeight x +
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter
        (costaEndPlaneCoordinate x) /
        costaArticleUpperEndTheta (costaEndPlaneCoordinate x)
  let shiftedHeight : Fin 3 → CostaEndPlane → ℝ := ![shiftedPlanar, shiftedLower, shiftedUpper]

  have disjoint_commute {A B : Set CostaAmbient} (hAB : Disjoint A B) :
      Disjoint B A :=
    Set.disjoint_left.mpr (fun x hxB hxA => (Set.disjoint_left.mp hAB) hxA hxB)

  have hshiftDisjoint (i j : Fin 3) (hij : i ≠ j) :
      Disjoint
        (costaEndGraphPoint (shiftedHeight i) '' {x : CostaEndPlane | D ≤ ‖x‖})
        (costaEndGraphPoint (shiftedHeight j) '' {x : CostaEndPlane | D ≤ ‖x‖}) := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [shiftedHeight, shiftedPlanar, shiftedLower, shiftedUpper] using hdisjP
    · simpa [shiftedHeight, shiftedPlanar, shiftedLower, shiftedUpper] using hdisjU
    · simpa [shiftedHeight, shiftedPlanar, shiftedLower, shiftedUpper] using
        disjoint_commute hdisjP
    · exact (hij rfl).elim
    · simpa [shiftedHeight, shiftedPlanar, shiftedLower, shiftedUpper] using hdisjLU
    · simpa [shiftedHeight, shiftedPlanar, shiftedLower, shiftedUpper] using
        disjoint_commute hdisjU
    · simpa [shiftedHeight, shiftedPlanar, shiftedLower, shiftedUpper] using
        disjoint_commute hdisjLU
    · exact (hij rfl).elim

  have represent (q : CostaArticleExteriorDomain ε) (hq : q.val ∉ K)
      (hlarge : S ≤ ‖costaTorusHorizontalPosition q.val.val‖) :
      ∃ i : Fin 3, ∃ w : ℂ,
        w = costaTorusHorizontalPosition q.val.val ∧
        q.val.val = ((costaEndParameterFamily i w : ℂ) : CostaParameterTorus) ∧
        costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
          ρ R hρ hgap normalExtension hF q =
          costaEndGraphPoint (shiftedHeight i) (costaEndPlaneCoordinate.symm w) := by
    obtain ⟨_, i, hparam, _⟩ := hrecover q.val hq
    let w := costaTorusHorizontalPosition q.val.val
    have hwT : T ≤ ‖w‖ := hST.trans hlarge
    have hwreg : Treg ≤ ‖w‖ := hSreg.trans hlarge
    obtain ⟨hregP, _, _, hregL, _, _, hregU, _, _⟩ := hregularTail w hwreg
    have hreg : costaEndParameterFamily i w ∈ costaRegularParameters := by
      fin_cases i
      · simpa [costaEndParameterFamily] using hregP
      · simpa [costaEndParameterFamily] using hregL
      · simpa [costaEndParameterFamily] using hregU
    obtain ⟨qP, qL, qU, hposP, hposL, hposU, hflowP, hflowL, hflowU⟩ :=
      hflowTail w hwT
    let qEnd : CostaArticleExteriorDomain ε := ![qP, qL, qU] i
    let qγ : costaRegularTorusOpen :=
      ⟨((costaEndParameterFamily i w : ℂ) : CostaParameterTorus),
        (mem_costaRegularTorusDomain (costaEndParameterFamily i w)).mpr hreg⟩
    have hqγ : q.val = qγ := by
      apply Subtype.ext
      exact hparam
    have hposActual : costaEuclideanTorusMap q.val =
        costaEuclideanCover (costaEndParameterFamily i w) := by
      rw [hqγ]
      exact costaEuclideanTorusMap_lift hreg
    have hposEnd : costaEuclideanTorusMap qEnd.val =
        costaEuclideanCover (costaEndParameterFamily i w) := by
      fin_cases i
      · simpa [qEnd, costaEndParameterFamily] using hposP
      · simpa [qEnd, costaEndParameterFamily] using hposL
      · simpa [qEnd, costaEndParameterFamily] using hposU
    have hval : q.val = qEnd.val := hHM (hposActual.trans hposEnd.symm)
    have hqEnd : q = qEnd := Subtype.ext hval
    have hflow : costaArticleWeightedSourceActualFlowMap hHM ε hε hεscale α u
        ρ R hρ hgap normalExtension hF q =
        costaEndGraphPoint (shiftedHeight i) (costaEndPlaneCoordinate.symm w) := by
      rw [hqEnd]
      fin_cases i
      · simpa [costaArticleWeightedSourceActualFlowMap, qEnd, shiftedHeight,
          shiftedPlanar] using hflowP
      · simpa [costaArticleWeightedSourceActualFlowMap, qEnd, shiftedHeight,
          shiftedLower] using hflowL
      · simpa [costaArticleWeightedSourceActualFlowMap, qEnd, shiftedHeight,
          shiftedUpper] using hflowU
    exact ⟨i, w, rfl, hparam, hflow⟩

  intro q r hqK hrK hqlarge hrlarge hflowEq
  obtain ⟨i, w, hwQ, hparamQ, hflowQ⟩ := represent q hqK hqlarge
  obtain ⟨j, z, hwR, hparamR, hflowR⟩ := represent r hrK hrlarge
  have hgraphs : costaEndGraphPoint (shiftedHeight i)
      (costaEndPlaneCoordinate.symm w) = costaEndGraphPoint (shiftedHeight j)
        (costaEndPlaneCoordinate.symm z) := hflowQ.symm.trans (hflowEq.trans hflowR)
  have hxy := costaEndGraphPoint_horizontal_eq hgraphs
  have hwz : w = z := by
    simpa using congrArg costaEndPlaneCoordinate hxy
  have hDq : D ≤ ‖costaEndPlaneCoordinate.symm w‖ := by
    rw [costaEndPlaneCoordinate.symm.norm_map]
    rw [hwQ]
    exact hSD.trans hqlarge
  have hDz : D ≤ ‖costaEndPlaneCoordinate.symm z‖ := by
    rw [costaEndPlaneCoordinate.symm.norm_map]
    rw [hwR]
    exact hSD.trans hrlarge
  have hmemQ : costaEndGraphPoint (shiftedHeight i)
      (costaEndPlaneCoordinate.symm w) ∈
        costaEndGraphPoint (shiftedHeight i) '' {x : CostaEndPlane | D ≤ ‖x‖} :=
    ⟨_, hDq, rfl⟩
  have hmemR : costaEndGraphPoint (shiftedHeight j)
      (costaEndPlaneCoordinate.symm z) ∈
        costaEndGraphPoint (shiftedHeight j) '' {x : CostaEndPlane | D ≤ ‖x‖} :=
    ⟨_, hDz, rfl⟩
  rw [← hwz] at hmemR
  rw [← hwz] at hgraphs
  rw [← hgraphs] at hmemR
  have hij : i = j := by
    by_contra hne
    exact (Set.disjoint_left.mp (hshiftDisjoint i j hne)) hmemQ hmemR
  apply Subtype.ext
  apply Subtype.ext
  calc
    q.val.val = ((costaEndParameterFamily i w : ℂ) : CostaParameterTorus) := hparamQ
    _ = ((costaEndParameterFamily j z : ℂ) : CostaParameterTorus) := by rw [hij, hwz]
    _ = r.val.val := hparamR.symm


end SteklovLean.Costa

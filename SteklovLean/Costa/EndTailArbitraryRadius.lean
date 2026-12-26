module

public import SteklovLean.Costa.EndCompactDisjointTails
public import SteklovLean.Costa.EndTailExhaustionAbove

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Set Topology Metric
open scoped Topology ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 2500000

/-- A compact core can be chosen so that its common graph cutoff exceeds any
specified real bound. -/
theorem costaArticleWeightedSourceFlow_disjoint_end_complement_above
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius H) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (C : ℝ) (hC : 0 < C) (hεsmall : ε < 1 / (8*C)) (hnorm : ‖u‖ ≤ C*ε)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3*ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient) (hF : ContDiff ℝ ∞ normalExtension)
    (hspeed : ∀ q : costaRegularTorusOpen, (1/2:ℝ) ≤ inner ℝ
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel (costaEuclideanTorusMap q))
      (costaUnitNormal q))
    (B : ℝ)
    (hp : ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ (costaSolvedPlanarEndProfile H ε hε α u) {x | r < ‖x‖})
    (hl : ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ (costaSolvedLowerEndProfile H ε hε α u) {x | r < ‖x‖})
    (hu : ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ (costaSolvedUpperEndProfile H ε hε α u) {x | r < ‖x‖}) :
    ∃ T : ℝ, 0 < T ∧ B < T ∧ ∃ K : Set CostaAmbient, IsCompact K ∧
      K ⊆ range (costaArticleWeightedSourceActualFlowMap H ε hε hεscale α u ρ R hρ hgap normalExtension hF) ∧
      range (costaArticleWeightedSourceActualFlowMap H ε hε hεscale α u ρ R hρ hgap normalExtension hF) \ K =
        (costaEndGraphPoint (costaSolvedPlanarEndProfile H ε hε α u) '' {x | T < ‖x‖}) ∪
        (costaEndGraphPoint (costaSolvedLowerEndProfile H ε hε α u) '' {x | T < ‖x‖}) ∪
        (costaEndGraphPoint (costaSolvedUpperEndProfile H ε hε α u) '' {x | T < ‖x‖}) ∧
      ContDiffOn ℝ ∞ (costaSolvedPlanarEndProfile H ε hε α u) {x | T < ‖x‖} ∧
      ContDiffOn ℝ ∞ (costaSolvedLowerEndProfile H ε hε α u) {x | T < ‖x‖} ∧
      ContDiffOn ℝ ∞ (costaSolvedUpperEndProfile H ε hε α u) {x | T < ‖x‖} ∧
      costaArticleWeightedSourceEndGraphsDisjointOn H ε hε α u T := by
  obtain ⟨rp,hrp,hp⟩ := hp
  obtain ⟨rl,hrl,hl⟩ := hl
  obtain ⟨ru,hru,hu⟩ := hu
  let Smin := max B (max rp (max rl ru)) + 1
  obtain ⟨S,hS,hSmin,K0,hK0,heq,hsep⟩ :=
    costaArticleWeightedSourceFlow_exact_end_exhaustion_above H ε hε hεscale α u C hC hεsmall hnorm Smin
      ρ R hρ hgap normalExtension hF hspeed
  let f : Fin 3 → CostaEndPlane → ℝ := ![costaSolvedPlanarEndProfile H ε hε α u,
    costaSolvedLowerEndProfile H ε hε α u,costaSolvedUpperEndProfile H ε hε α u]
  let g : Fin 3 → CostaEndPlane → CostaAmbient := fun i => costaEndGraphPoint (f i)
  let readout : CostaAmbient → CostaEndPlane := costaEndPlaneCoordinate.symm ∘ costaArticleAmbientHorizontalPosition
  have hread (i : Fin 3) (x : CostaEndPlane) : readout (g i x) = x :=
    costaEndGraphPoint_horizontal_readout (f i) x
  have hreadBound (y : CostaAmbient) : ‖readout y‖ ≤ ‖y‖ := by
    change ‖costaEndPlaneCoordinate.symm (costaArticleAmbientHorizontalPosition y)‖ ≤ ‖y‖
    rw [costaEndPlaneCoordinate.symm.norm_map]
    exact costaArticleAmbientHorizontalPosition_norm_le y
  have hcont (i : Fin 3) : ContinuousOn (g i) {x | S ≤ ‖x‖} := by
    apply costaEndGraphPoint_continuousOn
    fin_cases i
    · apply hp.continuousOn.mono
      intro x hx
      change S ≤ ‖x‖ at hx
      change rp < ‖x‖
      have h := (le_max_left rp (max rl ru)).trans (le_max_right B (max rp (max rl ru)))
      dsimp [Smin] at hSmin
      linarith
    · apply hl.continuousOn.mono
      intro x hx
      change S ≤ ‖x‖ at hx
      change rl < ‖x‖
      have h := ((le_max_left rl ru).trans (le_max_right rp (max rl ru))).trans (le_max_right B (max rp (max rl ru)))
      dsimp [Smin] at hSmin
      linarith
    · apply hu.continuousOn.mono
      intro x hx
      change S ≤ ‖x‖ at hx
      change ru < ‖x‖
      have h := ((le_max_right rl ru).trans (le_max_right rp (max rl ru))).trans (le_max_right B (max rp (max rl ru)))
      dsimp [Smin] at hSmin
      linarith
  have hdisj (i j : Fin 3) (hij : i ≠ j) :
      Disjoint (g i '' {x : CostaEndPlane | S ≤ ‖x‖}) (g j '' {x : CostaEndPlane | S ≤ ‖x‖}) := by
    rcases hsep with ⟨hPL,hPU,hLU⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hPL
    · exact hPU
    · exact hPL.symm
    · exact (hij rfl).elim
    · exact hLU
    · exact hPU.symm
    · exact hLU.symm
    · exact (hij rfl).elim
  let V := range (costaArticleWeightedSourceActualFlowMap H ε hε hεscale α u ρ R hρ hgap normalExtension hF)
  have hV : V = K0 ∪ ⋃ i, g i '' {x : CostaEndPlane | S ≤ ‖x‖} := by
    dsimp only [V]
    rw [heq]
    congr 1
    ext y
    constructor
    · rintro ((⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) | ⟨x,hx,rfl⟩)
      · exact mem_iUnion.mpr ⟨0,x,hx,rfl⟩
      · exact mem_iUnion.mpr ⟨1,x,hx,rfl⟩
      · exact mem_iUnion.mpr ⟨2,x,hx,rfl⟩
    · intro hy
      obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
      fin_cases i
      · exact Or.inl (Or.inl ⟨x,hx,rfl⟩)
      · exact Or.inl (Or.inr ⟨x,hx,rfl⟩)
      · exact Or.inr ⟨x,hx,rfl⟩
  obtain ⟨T,hST,K,hK,hKV,hcomp⟩ := costaFiniteGraphTails_compact_complement
    V K0 hK0 g readout S hS hread hreadBound hcont hdisj hV
  have hT : 0 < T := lt_of_lt_of_le hS hST
  have hsepT : costaArticleWeightedSourceEndGraphsDisjointOn H ε hε α u T := by
    rcases hsep with ⟨hPL,hPU,hLU⟩
    have hsub : {x : CostaEndPlane | T ≤ ‖x‖} ⊆ {x : CostaEndPlane | S ≤ ‖x‖} :=
      fun _ hx => hST.trans hx
    exact ⟨hPL.mono (image_mono hsub) (image_mono hsub),
      hPU.mono (image_mono hsub) (image_mono hsub),
      hLU.mono (image_mono hsub) (image_mono hsub)⟩
  have hTp : rp < T := by
    have h := (le_max_left rp (max rl ru)).trans (le_max_right B (max rp (max rl ru)))
    dsimp [Smin] at hSmin
    linarith
  have hTl : rl < T := by
    have h := ((le_max_left rl ru).trans (le_max_right rp (max rl ru))).trans (le_max_right B (max rp (max rl ru)))
    dsimp [Smin] at hSmin
    linarith
  have hTu : ru < T := by
    have h := ((le_max_right rl ru).trans (le_max_right rp (max rl ru))).trans (le_max_right B (max rp (max rl ru)))
    dsimp [Smin] at hSmin
    linarith
  have hBT : B < T := by
    have h := le_max_left B (max rp (max rl ru))
    dsimp [Smin] at hSmin
    linarith
  refine ⟨T,hT,hBT,K,hK,hKV,?_,hp.mono (fun x hx => lt_trans hTp hx),
    hl.mono (fun x hx => lt_trans hTl hx),hu.mono (fun x hx => lt_trans hTu hx),hsepT⟩
  rw [hcomp]
  ext y
  constructor
  · intro hy
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    fin_cases i
    · exact Or.inl (Or.inl ⟨x,hx,rfl⟩)
    · exact Or.inl (Or.inr ⟨x,hx,rfl⟩)
    · exact Or.inr ⟨x,hx,rfl⟩
  · rintro ((⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) | ⟨x,hx,rfl⟩)
    · exact mem_iUnion.mpr ⟨0,x,hx,rfl⟩
    · exact mem_iUnion.mpr ⟨1,x,hx,rfl⟩
    · exact mem_iUnion.mpr ⟨2,x,hx,rfl⟩


end SteklovLean.Costa

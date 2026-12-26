module

public import SteklovLean.Costa.ArticleEndLabel
public import SteklovLean.Costa.ArticleEndNormalLimits

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The actual article cutoff field has the required positive normal speed on
each of the three exterior Costa graph ends. -/
noncomputable section
namespace SteklovLean.Costa

open Filter
open scoped Topology RealInnerProductSpace

private lemma costaHorizontalPosition_eq_of_graph_position
    {z u : ℂ} {h : ℝ}
    (hposition : costaEuclideanCover z = WithLp.toLp 2 ![u.re, u.im, h]) :
    costaHorizontalPosition z = u := by
  have h0 := congrArg (fun p : CostaAmbient => p 0) hposition
  have h1 := congrArg (fun p : CostaAmbient => p 1) hposition
  have hz0 : costaGlobalParametrization z 0 = u.re := by
    simpa [costaEuclideanCover_apply] using h0
  have hz1 : costaGlobalParametrization z 1 = u.im := by
    simpa [costaEuclideanCover_apply] using h1
  apply Complex.ext <;> simp [costaHorizontalPosition, hz0, hz1]

private lemma costaEndPlaneCoordinate_pair (u : ℂ) :
    costaEndPlaneCoordinate (WithLp.toLp 2 ![u.re, u.im]) = u := by
  apply Complex.ext <;> simp [costaEndPlaneCoordinate]

lemma costaEndGraphPoint_planar_eq (u : ℂ) :
    costaEndGraphPoint costaPlanarEndHeight (WithLp.toLp 2 ![u.re, u.im]) =
      WithLp.toLp 2 ![u.re, u.im, costaPlanarGraphHeight u] := by
  ext j
  fin_cases j <;> simp [costaEndGraphPoint, costaPlanarEndHeight,
    costaEndPlaneCoordinate_pair]

lemma costaEndGraphPoint_lower_eq (u : ℂ) :
    costaEndGraphPoint costaLowerEndHeight (WithLp.toLp 2 ![u.re, u.im]) =
      WithLp.toLp 2 ![u.re, u.im, costaHalfGraphHeight u] := by
  ext j
  fin_cases j <;> simp [costaEndGraphPoint, costaLowerEndHeight,
    costaEndPlaneCoordinate_pair]

lemma costaEndGraphPoint_upper_eq (u : ℂ) :
    costaEndGraphPoint costaUpperEndHeight (WithLp.toLp 2 ![u.re, u.im]) =
      WithLp.toLp 2 ![u.re, u.im, costaUpperGraphHeight u] := by
  ext j
  fin_cases j <;> simp [costaEndGraphPoint, costaUpperEndHeight,
    costaEndPlaneCoordinate_pair]

lemma costaArticleCutoffField_eq_endVelocity_of_horizontal
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (z u : ℂ) (hhorizontal : costaHorizontalPosition z = u)
    (hlarge : 2 * R ≤ ‖u‖) :
    costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaEuclideanCover z) =
      costaArticleEndVelocity costaArticleEndLabel (costaEuclideanCover z) := by
  have hR : 0 < R := by linarith
  have hposition : 2 * R ≤ ‖costaEuclideanCover z‖ := by
    have hh : 2 * R ≤ ‖costaHorizontalPosition z‖ := by simpa [hhorizontal] using hlarge
    exact hh.trans (costaHorizontalPosition_norm_le z)
  exact costaArticleCutoffField_eq_endVelocity ρ R hρ hR hgap normalExtension
    costaArticleEndLabel (costaEuclideanCover z) hposition

/-- For every positive inner cutoff and every separated outer cutoff, the
actual article blend agrees with the signed vertical velocity on all three
actual Costa graph tails. Its normal pairing there is strictly greater than
`3/4`. The middle extension is arbitrary because the outer cutoff is already
on its exact plateau. -/
theorem exists_costaArticleCutoffField_theta_on_actual_end_graphs
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient) :
    ∃ T : ℝ, 0 < T ∧ 2 * R ≤ T ∧ ∀ u : ℂ, T ≤ ‖u‖ →
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaEuclideanCover (costaPlanarGraphParameter u)) =
        costaArticleEndVelocity costaArticleEndLabel
          (costaEuclideanCover (costaPlanarGraphParameter u)) ∧
      costaPlanarGraphParameter u ∈ costaRegularParameters ∧
      costaEuclideanCover (costaPlanarGraphParameter u) =
        WithLp.toLp 2 ![u.re, u.im, costaPlanarGraphHeight u] ∧
      3 / 4 < inner ℝ
          (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
            (costaEuclideanCover (costaPlanarGraphParameter u)))
          (costaGaussNormal (costaPlanarGraphParameter u)) ∧
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) =
        costaArticleEndVelocity costaArticleEndLabel
          (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) ∧
      1 / 2 + costaHalfGraphDisplacement u ∈ costaRegularParameters ∧
      costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u) =
        WithLp.toLp 2 ![u.re, u.im, costaHalfGraphHeight u] ∧
      3 / 4 < inner ℝ
          (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
            (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)))
          (costaGaussNormal (1 / 2 + costaHalfGraphDisplacement u)) ∧
      costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaEuclideanCover (costaUpperGraphParameter u)) =
        costaArticleEndVelocity costaArticleEndLabel
          (costaEuclideanCover (costaUpperGraphParameter u)) ∧
      costaUpperGraphParameter u ∈ costaRegularParameters ∧
      costaEuclideanCover (costaUpperGraphParameter u) =
        WithLp.toLp 2 ![u.re, u.im, costaUpperGraphHeight u] ∧
      3 / 4 < inner ℝ
          (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
            (costaEuclideanCover (costaUpperGraphParameter u)))
          (costaGaussNormal (costaUpperGraphParameter u)) := by
  obtain ⟨Rlabel, hRlabel, hlabel⟩ := exists_costaArticleEndLabel_actual_tails
  obtain ⟨Rtheta, hRtheta, htheta⟩ :=
    exists_costaArticleEndGraph_theta_gt_three_quarters
  let T := max (max Rlabel Rtheta) (2 * R)
  have hT : 0 < T := by
    dsimp [T]
    positivity
  refine ⟨T, hT, le_max_right _ _, ?_⟩
  intro u hu
  have huLabel : Rlabel ≤ ‖u‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have huTheta : Rtheta ≤ ‖u‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have huCutoff : 2 * R ≤ ‖u‖ := (le_max_right _ _).trans hu
  obtain ⟨hpReg, hpPos, hpTheta, hlReg, hlPos, hlTheta,
    huReg, huPos, huTheta⟩ := htheta u huTheta

  let x : CostaEndPlane := WithLp.toLp 2 ![u.re, u.im]
  have hxcoord : costaEndPlaneCoordinate x = u := by
    simpa [x] using costaEndPlaneCoordinate_pair u
  have hxnorm : ‖x‖ = ‖u‖ := by
    have h := costaEndPlaneCoordinate.norm_map x
    rw [hxcoord] at h
    exact h.symm
  have hxLabel : Rlabel ≤ ‖x‖ := by rw [hxnorm]; exact huLabel

  have hplanarGraph : costaEndGraphPoint costaPlanarEndHeight x =
      costaEuclideanCover (costaPlanarGraphParameter u) := by
    rw [hpPos, costaEndGraphPoint_planar_eq]
  have hlowerGraph : costaEndGraphPoint costaLowerEndHeight x =
      costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u) := by
    rw [hlPos, costaEndGraphPoint_lower_eq]
  have hupperGraph : costaEndGraphPoint costaUpperEndHeight x =
      costaEuclideanCover (costaUpperGraphParameter u) := by
    rw [huPos, costaEndGraphPoint_upper_eq]

  have hlabelPlanar : costaArticleEndLabel
      (costaEuclideanCover (costaPlanarGraphParameter u)) = -1 := by
    rw [← hplanarGraph]
    exact (hlabel x hxLabel).2.1
  have hlabelLower : costaArticleEndLabel
      (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)) = 1 := by
    rw [← hlowerGraph]
    exact (hlabel x hxLabel).2.2.2.1
  have hlabelUpper : costaArticleEndLabel
      (costaEuclideanCover (costaUpperGraphParameter u)) = 1 := by
    rw [← hupperGraph]
    exact (hlabel x hxLabel).2.2.2.2.2

  have hhorizontalPlanar := costaHorizontalPosition_eq_of_graph_position hpPos
  have hhorizontalLower := costaHorizontalPosition_eq_of_graph_position hlPos
  have hhorizontalUpper := costaHorizontalPosition_eq_of_graph_position huPos
  have hfieldPlanar := costaArticleCutoffField_eq_endVelocity_of_horizontal
    ρ R hρ hgap normalExtension (costaPlanarGraphParameter u) u hhorizontalPlanar huCutoff
  have hfieldLower := costaArticleCutoffField_eq_endVelocity_of_horizontal
    ρ R hρ hgap normalExtension (1 / 2 + costaHalfGraphDisplacement u) u
    hhorizontalLower huCutoff
  have hfieldUpper := costaArticleCutoffField_eq_endVelocity_of_horizontal
    ρ R hρ hgap normalExtension (costaUpperGraphParameter u) u
    hhorizontalUpper huCutoff

  have hpPair : inner ℝ
      (costaArticleEndVelocity costaArticleEndLabel
        (costaEuclideanCover (costaPlanarGraphParameter u)))
      (costaGaussNormal (costaPlanarGraphParameter u)) =
        costaArticlePlanarEndTheta u := by
    change inner ℝ
      (costaArticleEndLabel (costaEuclideanCover (costaPlanarGraphParameter u)) •
        costaVerticalUnitDirection)
      (costaGaussNormal (costaPlanarGraphParameter u)) = _
    rw [hlabelPlanar]
    simp [costaArticlePlanarEndTheta]
  have hlPair : inner ℝ
      (costaArticleEndVelocity costaArticleEndLabel
        (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u)))
      (costaGaussNormal (1 / 2 + costaHalfGraphDisplacement u)) =
        costaArticleLowerEndTheta u := by
    change inner ℝ
      (costaArticleEndLabel (costaEuclideanCover
        (1 / 2 + costaHalfGraphDisplacement u)) • costaVerticalUnitDirection)
      (costaGaussNormal (1 / 2 + costaHalfGraphDisplacement u)) = _
    rw [hlabelLower]
    simp [costaArticleLowerEndTheta]
  have huPair : inner ℝ
      (costaArticleEndVelocity costaArticleEndLabel
        (costaEuclideanCover (costaUpperGraphParameter u)))
      (costaGaussNormal (costaUpperGraphParameter u)) =
        costaArticleUpperEndTheta u := by
    change inner ℝ
      (costaArticleEndLabel (costaEuclideanCover (costaUpperGraphParameter u)) •
        costaVerticalUnitDirection)
      (costaGaussNormal (costaUpperGraphParameter u)) = _
    rw [hlabelUpper]
    simp [costaArticleUpperEndTheta]
  rw [hfieldPlanar, hpPair]
  rw [hfieldLower, hlPair]
  rw [hfieldUpper, huPair]
  exact ⟨rfl, hpReg, hpPos, hpTheta, rfl, hlReg, hlPos, hlTheta,
    rfl, huReg, huPos, huTheta⟩

lemma costaEndPlaneCoordinate_canonical_eq (x : CostaEndPlane) :
    WithLp.toLp 2 ![(costaEndPlaneCoordinate x).re,
      (costaEndPlaneCoordinate x).im] = x := by
  apply costaEndPlaneCoordinate.injective
  rw [costaEndPlaneCoordinate_pair]

/-- The outer-plateau speed estimate covers every actual Costa immersion point
outside a compact ambient set, not only independently selected graph tails.
The result returns an actual regular Weierstrass lift of that point. -/
theorem exists_costaArticleCutoffField_theta_on_actual_exterior
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : CostaAmbient,
      p ∈ Set.range costaEuclideanTorusMap → B ≤ ‖p‖ →
        ∃ z : ℂ, z ∈ costaRegularParameters ∧ costaEuclideanCover z = p ∧
          costaArticleCutoffField ρ R normalExtension costaArticleEndLabel p =
            costaArticleEndVelocity costaArticleEndLabel p ∧
          3 / 4 < inner ℝ
            (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel p)
            (costaGaussNormal z) := by
  obtain ⟨T, hT, _, htails⟩ :=
    exists_costaArticleCutoffField_theta_on_actual_end_graphs
      ρ R hρ hgap normalExtension
  obtain ⟨K, hK, hcover⟩ := exists_costa_compact_image_end_cover T
  obtain ⟨B₀, hB₀⟩ := hK.isBounded.exists_norm_le
  let B := max B₀ 1 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hB₀B : B₀ < B := by
    dsimp [B]
    have hmax : B₀ ≤ max B₀ 1 := le_max_left _ _
    linarith
  refine ⟨B, hB, ?_⟩
  intro p hp hnorm
  have hpnot : p ∉ K := by
    intro hpK
    have hbound := hB₀ p hpK
    dsimp [B] at hnorm
    linarith
  have hpends := hcover hp
  rcases hpends with hpK | hpends
  · exact (hpnot hpK).elim
  · rcases hpends with ((hplanar | hlower) | hupper)
    · obtain ⟨x, hx, hpeq⟩ := hplanar
      let u := costaEndPlaneCoordinate x
      have hu : T ≤ ‖u‖ := by simpa [u] using hx
      obtain ⟨hfield, hzreg, hzpos, htheta, _, _, _, _, _, _, _, _⟩ := htails u hu
      have hcanonical := costaEndPlaneCoordinate_canonical_eq x
      have hgraphpos : costaEndGraphPoint costaPlanarEndHeight x =
          WithLp.toLp 2 ![u.re, u.im, costaPlanarGraphHeight u] := by
        rw [← hcanonical]
        exact costaEndGraphPoint_planar_eq u
      have hcoverz : costaEuclideanCover (costaPlanarGraphParameter u) = p := by
        calc
          costaEuclideanCover (costaPlanarGraphParameter u) =
              WithLp.toLp 2 ![u.re, u.im, costaPlanarGraphHeight u] := hzpos
          _ = costaEndGraphPoint costaPlanarEndHeight x := hgraphpos.symm
          _ = p := hpeq
      refine ⟨costaPlanarGraphParameter u, hzreg, hcoverz, ?_, ?_⟩
      · rw [← hcoverz]; exact hfield
      · rw [← hcoverz]; exact htheta
    · obtain ⟨x, hx, hpeq⟩ := hlower
      let u := costaEndPlaneCoordinate x
      have hu : T ≤ ‖u‖ := by simpa [u] using hx
      obtain ⟨_, _, _, _, hfield, hzreg, hzpos, htheta, _, _, _, _⟩ := htails u hu
      have hcanonical := costaEndPlaneCoordinate_canonical_eq x
      have hgraphpos : costaEndGraphPoint costaLowerEndHeight x =
          WithLp.toLp 2 ![u.re, u.im, costaHalfGraphHeight u] := by
        rw [← hcanonical]
        exact costaEndGraphPoint_lower_eq u
      have hcoverz : costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u) = p := by
        calc
          costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement u) =
              WithLp.toLp 2 ![u.re, u.im, costaHalfGraphHeight u] := hzpos
          _ = costaEndGraphPoint costaLowerEndHeight x := hgraphpos.symm
          _ = p := hpeq
      refine ⟨1 / 2 + costaHalfGraphDisplacement u, hzreg, hcoverz, ?_, ?_⟩
      · rw [← hcoverz]; exact hfield
      · rw [← hcoverz]; exact htheta
    · obtain ⟨x, hx, hpeq⟩ := hupper
      let u := costaEndPlaneCoordinate x
      have hu : T ≤ ‖u‖ := by simpa [u] using hx
      obtain ⟨_, _, _, _, _, _, _, _, hfield, hzreg, hzpos, htheta⟩ := htails u hu
      have hcanonical := costaEndPlaneCoordinate_canonical_eq x
      have hgraphpos : costaEndGraphPoint costaUpperEndHeight x =
          WithLp.toLp 2 ![u.re, u.im, costaUpperGraphHeight u] := by
        rw [← hcanonical]
        exact costaEndGraphPoint_upper_eq u
      have hcoverz : costaEuclideanCover (costaUpperGraphParameter u) = p := by
        calc
          costaEuclideanCover (costaUpperGraphParameter u) =
              WithLp.toLp 2 ![u.re, u.im, costaUpperGraphHeight u] := hzpos
          _ = costaEndGraphPoint costaUpperEndHeight x := hgraphpos.symm
          _ = p := hpeq
      refine ⟨costaUpperGraphParameter u, hzreg, hcoverz, ?_, ?_⟩
      · rw [← hcoverz]; exact hfield
      · rw [← hcoverz]; exact htheta

end SteklovLean.Costa

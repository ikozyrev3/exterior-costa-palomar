module

public import SteklovLean.Costa.ArticleCutoffFlowEndSpeed
public import SteklovLean.Costa.WeightedOpenLiftSource

@[expose] public section

set_option maxHeartbeats 5000000

/-! The weighted nonlinear source has a continuous value component on the
actual physical-hole carrier. Its norm therefore controls the values at the
three actual Costa end parametrizations once those parameters lie in the
physical exterior domain. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped Topology NNReal

/-- Total source traces along the three actual end parameters. The zero branch
is only a totalization away from the tail where the parameters are in the
physical-hole carrier. -/
def costaArticlePhysicalHoleSourceTrace
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℂ → ℂ) : ℂ → ℝ := by
  classical
  exact fun z => if hz : costaTorusProjection (γ z) ∈ costaPhysicalHoleDomain ε then
    costaPhysicalHoleWeightedSourceValue hHM ε hε α u
      ⟨costaTorusProjection (γ z), hz⟩ else 0

@[simp] theorem costaArticlePhysicalHoleSourceTrace_of_mem
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℂ → ℂ) (z : ℂ)
    (hz : costaTorusProjection (γ z) ∈ costaPhysicalHoleDomain ε) :
    costaArticlePhysicalHoleSourceTrace hHM ε hε α u γ z =
      costaPhysicalHoleWeightedSourceValue hHM ε hε α u
        ⟨costaTorusProjection (γ z), hz⟩ := by
  simp [costaArticlePhysicalHoleSourceTrace, hz]

lemma costaPhysicalHoleDomain_mem_of_regular_position_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (z : ℂ)
    (hpos : ε ≤ costaTorusPositionNorm (costaTorusProjection z)) :
    costaTorusProjection z ∈ costaPhysicalHoleDomain ε := by
  rw [costaPhysicalHoleDomain_eq_physical hHM ε hεscale]
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  intro hbad
  exact (not_lt_of_ge hpos) hbad.2


lemma costaPhysicalHoleWeightedSource_value_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) :
    |costaPhysicalHoleWeightedSourceValue hHM ε hε α u q| ≤
      ‖u‖ := by
  have hw : costaPhysicalHoleWeight hHM ε q ≤ 1 :=
    costaArticleSaddleWeight_le_one hHM q.val
  have hval := costaPhysicalHoleWeightedSourceValue_norm_le hHM ε hε α u q
  have hsource : ‖costaPhysicalHoleWeightedSourceValue hHM ε hε α u q‖ ≤ ‖u‖ := by
    calc
      _ ≤ costaPhysicalHoleWeight hHM ε q * ‖u‖ := hval
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg u)
      _ = ‖u‖ := by ring
  rw [← Real.norm_eq_abs]
  exact hsource


/-- The `C ε` trace bound on the three actual Costa ends has one common tail
radius for all holes `ε ≤ εbar` and all actual weighted sources satisfying
the stated norm estimate. This keeps the physical-hole carrier and its exact
end parametrizations in the uniform statement. -/
theorem exists_costaArticlePhysicalHoleSourceEndTraceBounds_uniform
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (C εbar : ℝ) :
    ∃ R : ℝ, 0 < R ∧
      ∀ (ε : ℝ) (hε : 0 < ε)
        (_hεscale : ε < costaArticleScaleRadius hHM) (_hεbarε : ε ≤ εbar)
        (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        ‖u‖ ≤ C * ε →
        ∀ w : ℂ, R ≤ ‖w‖ →
          (costaTorusProjection (costaPlanarGraphParameter w) ∈
              costaPhysicalHoleDomain ε ∧
            costaTorusProjection (1 / 2 + costaHalfGraphDisplacement w) ∈
              costaPhysicalHoleDomain ε ∧
            costaTorusProjection (costaUpperGraphParameter w) ∈
              costaPhysicalHoleDomain ε) ∧
          (|costaArticlePhysicalHoleSourceTrace hHM ε hε α u
              costaPlanarGraphParameter w| ≤ C * ε ∧
          |costaArticlePhysicalHoleSourceTrace hHM ε hε α u
              (fun z => 1 / 2 + costaHalfGraphDisplacement z) w| ≤ C * ε ∧
          |costaArticlePhysicalHoleSourceTrace hHM ε hε α u
              costaUpperGraphParameter w| ≤ C * ε) := by
  obtain ⟨Rθ, hRθ, hθ⟩ := exists_costaArticleEndGraph_theta_gt_three_quarters
  let R := max Rθ εbar
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R, hR, ?_⟩
  intro ε hε hεscale hεbarε α u hnorm w hw
  have hwθ : Rθ ≤ ‖w‖ := (le_max_left _ _).trans (by simpa [R] using hw)
  have hwε : ε ≤ ‖w‖ := by
    exact hεbarε.trans ((le_max_right _ _).trans (by simpa [R] using hw))
  obtain ⟨hpreg, hppos, _, hlreg, hlpos, _, hureg, huPos, _⟩ := hθ w hwθ
  have hphoriz : costaArticleAmbientHorizontalPosition
      (costaEuclideanCover (costaPlanarGraphParameter w)) = w := by
    rw [hppos]
    apply Complex.ext <;>
      simp [costaArticleAmbientHorizontalPosition]
  have hlhoriz : costaArticleAmbientHorizontalPosition
      (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement w)) = w := by
    rw [hlpos]
    apply Complex.ext <;>
      simp [costaArticleAmbientHorizontalPosition]
  have huhoriz : costaArticleAmbientHorizontalPosition
      (costaEuclideanCover (costaUpperGraphParameter w)) = w := by
    rw [huPos]
    apply Complex.ext <;>
      simp [costaArticleAmbientHorizontalPosition]
  have hpnorm : ε ≤ ‖costaEuclideanCover (costaPlanarGraphParameter w)‖ := by
    calc
      ε ≤ ‖w‖ := hwε
      _ = ‖costaArticleAmbientHorizontalPosition
          (costaEuclideanCover (costaPlanarGraphParameter w))‖ := by rw [hphoriz]
      _ ≤ ‖costaEuclideanCover (costaPlanarGraphParameter w)‖ :=
        costaArticleAmbientHorizontalPosition_norm_le _
  have hlnorm : ε ≤ ‖costaEuclideanCover
      (1 / 2 + costaHalfGraphDisplacement w)‖ := by
    calc
      ε ≤ ‖w‖ := hwε
      _ = ‖costaArticleAmbientHorizontalPosition
          (costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement w))‖ := by rw [hlhoriz]
      _ ≤ ‖costaEuclideanCover (1 / 2 + costaHalfGraphDisplacement w)‖ :=
        costaArticleAmbientHorizontalPosition_norm_le _
  have hunorm : ε ≤ ‖costaEuclideanCover (costaUpperGraphParameter w)‖ := by
    calc
      ε ≤ ‖w‖ := hwε
      _ = ‖costaArticleAmbientHorizontalPosition
          (costaEuclideanCover (costaUpperGraphParameter w))‖ := by rw [huhoriz]
      _ ≤ ‖costaEuclideanCover (costaUpperGraphParameter w)‖ :=
        costaArticleAmbientHorizontalPosition_norm_le _
  have hpPosition : ε ≤ costaTorusPositionNorm
      (costaTorusProjection (costaPlanarGraphParameter w)) := by
    rw [costaTorusPositionNorm_coe hpreg]
    exact hpnorm
  have hlPosition : ε ≤ costaTorusPositionNorm
      (costaTorusProjection (1 / 2 + costaHalfGraphDisplacement w)) := by
    rw [costaTorusPositionNorm_coe hlreg]
    exact hlnorm
  have huPosition : ε ≤ costaTorusPositionNorm
      (costaTorusProjection (costaUpperGraphParameter w)) := by
    rw [costaTorusPositionNorm_coe hureg]
    exact hunorm
  have hp := costaPhysicalHoleDomain_mem_of_regular_position_bound
    hHM ε hεscale _ hpPosition
  have hl := costaPhysicalHoleDomain_mem_of_regular_position_bound
    hHM ε hεscale _ hlPosition
  have hu := costaPhysicalHoleDomain_mem_of_regular_position_bound
    hHM ε hεscale _ huPosition
  have hvalue (q : CostaPhysicalHoleCarrier ε) :
      |costaPhysicalHoleWeightedSourceValue hHM ε hε α u q| ≤ C * ε := by
    exact (costaPhysicalHoleWeightedSource_value_norm_le hHM ε hε α u q).trans hnorm
  refine ⟨⟨hp, hl, hu⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [costaArticlePhysicalHoleSourceTrace_of_mem hHM ε hε α u
      costaPlanarGraphParameter w hp]
    exact hvalue ⟨costaTorusProjection (costaPlanarGraphParameter w), hp⟩
  · rw [costaArticlePhysicalHoleSourceTrace_of_mem hHM ε hε α u
      (fun z => 1 / 2 + costaHalfGraphDisplacement z) w hl]
    exact hvalue ⟨costaTorusProjection (1 / 2 + costaHalfGraphDisplacement w), hl⟩
  · rw [costaArticlePhysicalHoleSourceTrace_of_mem hHM ε hε α u
      costaUpperGraphParameter w hu]
    exact hvalue ⟨costaTorusProjection (costaUpperGraphParameter w), hu⟩

/-- The three actual source-shifted Costa end graphs are pairwise disjoint
outside the given end-plane radius. -/
def costaArticleWeightedSourceEndGraphsDisjointOn
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (D : ℝ) : Prop :=
  Disjoint
    (costaEndGraphPoint (fun x => costaPlanarEndHeight x -
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaPlanarGraphParameter
        (costaEndPlaneCoordinate x) /
      costaArticlePlanarEndTheta (costaEndPlaneCoordinate x)) ''
        {x : CostaEndPlane | D ≤ ‖x‖})
    (costaEndGraphPoint (fun x => costaLowerEndHeight x +
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u
        (fun z => 1 / 2 + costaHalfGraphDisplacement z)
        (costaEndPlaneCoordinate x) /
      costaArticleLowerEndTheta (costaEndPlaneCoordinate x)) ''
        {x : CostaEndPlane | D ≤ ‖x‖}) ∧
  Disjoint
    (costaEndGraphPoint (fun x => costaPlanarEndHeight x -
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaPlanarGraphParameter
        (costaEndPlaneCoordinate x) /
      costaArticlePlanarEndTheta (costaEndPlaneCoordinate x)) ''
        {x : CostaEndPlane | D ≤ ‖x‖})
    (costaEndGraphPoint (fun x => costaUpperEndHeight x +
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter
        (costaEndPlaneCoordinate x) /
      costaArticleUpperEndTheta (costaEndPlaneCoordinate x)) ''
        {x : CostaEndPlane | D ≤ ‖x‖}) ∧
  Disjoint
    (costaEndGraphPoint (fun x => costaLowerEndHeight x +
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u
        (fun z => 1 / 2 + costaHalfGraphDisplacement z)
        (costaEndPlaneCoordinate x) /
      costaArticleLowerEndTheta (costaEndPlaneCoordinate x)) ''
        {x : CostaEndPlane | D ≤ ‖x‖})
    (costaEndGraphPoint (fun x => costaUpperEndHeight x +
      costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter
        (costaEndPlaneCoordinate x) /
      costaArticleUpperEndTheta (costaEndPlaneCoordinate x)) ''
        {x : CostaEndPlane | D ≤ ‖x‖})

/-- A single end-plane radius separates the actual source-shifted Costa end
graphs for every sufficiently small hole, every article weight, and every
actual weighted source satisfying the `C ε` estimate. The radius is chosen
from the geometric slabs and the uniform tail bound on the source traces. -/
theorem exists_costaArticleWeightedSourceEndGraphs_pairwise_disjoint_uniform
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (C : ℝ) (hC : 0 < C)
    (εbar : ℝ) (hεbarSmall : εbar ≤ 3 / (8 * C)) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (ε : ℝ) (hε : 0 < ε)
        (_hεscale : ε < costaArticleScaleRadius hHM)
        (_hεsmall : ε < εbar) (α : ℝ≥0)
        (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        ‖u‖ ≤ C * ε →
        costaArticleWeightedSourceEndGraphsDisjointOn hHM ε hε α u D := by
  obtain ⟨Rt, hRt, htrace⟩ :=
    exists_costaArticlePhysicalHoleSourceEndTraceBounds_uniform hHM C εbar
  obtain ⟨Rθ, hRθ, hθ⟩ := exists_costaArticleEndGraph_theta_gt_three_quarters
  obtain ⟨Rs, hRs, hslabP, hslabU, hslabLU⟩ :=
    exists_costaArticleEndVerticalSlabs_pairwise_disjoint
  let Rv := max Rt Rθ
  let D := max Rs Rv
  have hD : 0 < D := by dsimp [D, Rv]; positivity
  refine ⟨D, hD, ?_⟩
  intro ε hε hεscale hεsmall α u hnorm
  have hεthree : ε < 3 / (8 * C) := lt_of_lt_of_le hεsmall hεbarSmall
  have hCε : C * ε < 3 / 8 := by
    calc
      C * ε < C * (3 / (8 * C)) := mul_lt_mul_of_pos_left hεthree hC
      _ = 3 / 8 := by field_simp
  let vPlanar : CostaEndPlane → ℝ := fun x =>
    -(costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaPlanarGraphParameter
      (costaEndPlaneCoordinate x) /
        costaArticlePlanarEndTheta (costaEndPlaneCoordinate x))
  let vLower : CostaEndPlane → ℝ := fun x =>
    costaArticlePhysicalHoleSourceTrace hHM ε hε α u
      (fun z => 1 / 2 + costaHalfGraphDisplacement z)
      (costaEndPlaneCoordinate x) /
        costaArticleLowerEndTheta (costaEndPlaneCoordinate x)
  let vUpper : CostaEndPlane → ℝ := fun x =>
    costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter
      (costaEndPlaneCoordinate x) /
        costaArticleUpperEndTheta (costaEndPlaneCoordinate x)
  have hratio (a θ : ℝ) (ha : |a| ≤ C * ε) (hθ : 3 / 4 < θ) :
      |a / θ| < 1 / 2 := by
    have hθpos : 0 < θ := by linarith
    have hhalf : |a| < θ / 2 := by nlinarith
    rw [abs_div, abs_of_pos hθpos]
    exact (div_lt_iff₀ hθpos).2 (by nlinarith)
  have hsmall : ∀ x : CostaEndPlane, Rv ≤ ‖x‖ →
      |vPlanar x| < 1 / 2 ∧ |vLower x| < 1 / 2 ∧ |vUpper x| < 1 / 2 := by
    intro x hx
    have hxcoord : Rv ≤ ‖costaEndPlaneCoordinate x‖ := by
      rw [costaEndPlaneCoordinate.norm_map]
      exact hx
    have hRtcoord : Rt ≤ ‖costaEndPlaneCoordinate x‖ :=
      (le_max_left _ _).trans hxcoord
    have hRθcoord : Rθ ≤ ‖costaEndPlaneCoordinate x‖ :=
      (le_max_right _ _).trans hxcoord
    obtain ⟨_, ⟨hp, hl, hu⟩⟩ := htrace ε hε hεscale hεsmall.le α u hnorm
      (costaEndPlaneCoordinate x) hRtcoord
    obtain ⟨_, _, hθp, _, _, hθl, _, _, hθu⟩ :=
      hθ (costaEndPlaneCoordinate x) hRθcoord
    refine ⟨?_, ?_, ?_⟩
    · change |-(costaArticlePhysicalHoleSourceTrace hHM ε hε α u
        costaPlanarGraphParameter (costaEndPlaneCoordinate x) /
          costaArticlePlanarEndTheta (costaEndPlaneCoordinate x))| < 1 / 2
      rw [abs_neg]
      exact hratio _ _ hp hθp
    · exact hratio _ _ hl hθl
    · exact hratio _ _ hu hθu
  have hsep := costaArticlePerturbedEndGraphs_pairwise_disjoint_of_common_tail
    vPlanar vLower vUpper Rs Rv hRs hslabP hslabU hslabLU hsmall
  change
    (Disjoint
      (costaEndGraphPoint (fun x => costaPlanarEndHeight x -
        costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaPlanarGraphParameter
          (costaEndPlaneCoordinate x) /
        costaArticlePlanarEndTheta (costaEndPlaneCoordinate x)) ''
          {x : CostaEndPlane | D ≤ ‖x‖})
      (costaEndGraphPoint (fun x => costaLowerEndHeight x +
        costaArticlePhysicalHoleSourceTrace hHM ε hε α u
          (fun z => 1 / 2 + costaHalfGraphDisplacement z)
          (costaEndPlaneCoordinate x) /
        costaArticleLowerEndTheta (costaEndPlaneCoordinate x)) ''
          {x : CostaEndPlane | D ≤ ‖x‖}) ∧
    Disjoint
      (costaEndGraphPoint (fun x => costaPlanarEndHeight x -
        costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaPlanarGraphParameter
          (costaEndPlaneCoordinate x) /
        costaArticlePlanarEndTheta (costaEndPlaneCoordinate x)) ''
          {x : CostaEndPlane | D ≤ ‖x‖})
      (costaEndGraphPoint (fun x => costaUpperEndHeight x +
        costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter
          (costaEndPlaneCoordinate x) /
        costaArticleUpperEndTheta (costaEndPlaneCoordinate x)) ''
          {x : CostaEndPlane | D ≤ ‖x‖}) ∧
    Disjoint
      (costaEndGraphPoint (fun x => costaLowerEndHeight x +
        costaArticlePhysicalHoleSourceTrace hHM ε hε α u
          (fun z => 1 / 2 + costaHalfGraphDisplacement z)
          (costaEndPlaneCoordinate x) /
        costaArticleLowerEndTheta (costaEndPlaneCoordinate x)) ''
          {x : CostaEndPlane | D ≤ ‖x‖})
      (costaEndGraphPoint (fun x => costaUpperEndHeight x +
        costaArticlePhysicalHoleSourceTrace hHM ε hε α u costaUpperGraphParameter
          (costaEndPlaneCoordinate x) /
        costaArticleUpperEndTheta (costaEndPlaneCoordinate x)) ''
          {x : CostaEndPlane | D ≤ ‖x‖}))
  simpa [D, vPlanar, vLower, vUpper, sub_eq_add_neg] using hsep.2

end SteklovLean.Costa

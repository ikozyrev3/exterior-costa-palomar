module

public import SteklovLean.Costa.CompactJacobiAveraging
public import SteklovLean.Costa.TorusSaddleScale

@[expose] public section

/-! Unsigned article averaging of the actual cutoff scale. The resulting
positive smooth punctured-torus weight retains the genuine position germ. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold
open scoped Topology ContDiff Manifold Classical BigOperators

lemma costaArticleFullTorusAction_projection_saddle (e : costaArticleSymmetryGroup) :
    costaArticleFullTorusAction e (costaTorusProjection omega) = costaTorusProjection omega :=
  costaArticleFullTorusAction_saddle e

def costaTorusPositionNorm (q : CostaParameterTorus) : ℝ :=
  ‖costaAmbientCoordinates (costaTorusParametrization q)‖

lemma costaTorusPositionNorm_coe {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaTorusPositionNorm (costaTorusProjection z) = ‖costaEuclideanCover z‖ := by
  unfold costaTorusPositionNorm costaEuclideanCover
  change ‖costaAmbientCoordinates (costaTorusParametrization (z : CostaParameterTorus))‖ = _
  rw [costaTorusParametrization_coe hz]

lemma costaTorusPositionNorm_action (e : costaArticleSymmetryGroup) (q : costaRegularTorusOpen) :
    costaTorusPositionNorm (costaArticleFullTorusAction e q) = costaTorusPositionNorm q := by
  unfold costaTorusPositionNorm
  rw [costaArticleFullTorusAction_position]
  exact e.val.norm_map _

lemma costaTorusSaddleScale_eq_position_germ :
    costaTorusSaddleScale =ᶠ[𝓝 (costaTorusProjection omega)] costaTorusPositionNorm := by
  have hm := isCoveringMap_costaTorusProjection.isOpenMap.map_nhds_eq
    (x := omega) isCoveringMap_costaTorusProjection.continuous.continuousAt
  rw [← hm]
  change ∀ᶠ z in 𝓝 omega, costaTorusSaddleScale (costaTorusProjection z) =
    costaTorusPositionNorm (costaTorusProjection z)
  filter_upwards [costaTorusSaddleScale_lift_eq_position_germ,
    isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters] with z hz hreg
  exact hz.trans (costaTorusPositionNorm_coe hreg).symm

def costaInvariantTorusSaddleScale (q : CostaParameterTorus) : ℝ :=
  (8 : ℝ)⁻¹ * ∑ e : costaArticleSymmetryGroup, costaTorusSaddleScale (costaArticleFullTorusAction e q)

lemma costaInvariantTorusSaddleScale_invariant (a : costaArticleSymmetryGroup) (q : CostaParameterTorus) :
    costaInvariantTorusSaddleScale (costaArticleFullTorusAction a q) = costaInvariantTorusSaddleScale q := by
  unfold costaInvariantTorusSaddleScale
  congr 1
  have he (e : costaArticleSymmetryGroup) :
      costaArticleFullTorusAction e (costaArticleFullTorusAction a q) = costaArticleFullTorusAction (e*a) q := by
    rw [map_mul]
    rfl
  simp_rw [he]
  exact Function.Bijective.sum_comp (Group.mulRight_bijective a)
    (fun e : costaArticleSymmetryGroup ↦ costaTorusSaddleScale (costaArticleFullTorusAction e q))

lemma costaInvariantTorusSaddleScale_continuous : Continuous costaInvariantTorusSaddleScale :=
  continuous_const.mul (continuous_finsetSum Finset.univ (fun e _ ↦
    costaTorusSaddleScale_continuous.comp (costaArticleFullTorusAction e).continuous))

lemma costaInvariantTorusSaddleScale_bounds (q : CostaParameterTorus) :
    0 ≤ costaInvariantTorusSaddleScale q ∧ costaInvariantTorusSaddleScale q ≤ 3*costaSaddleScaleRho := by
  have h₀ : 0 ≤ ∑ e : costaArticleSymmetryGroup, costaTorusSaddleScale (costaArticleFullTorusAction e q) :=
    Finset.sum_nonneg (fun e _ ↦ (costaTorusSaddleScale_bounds _).1)
  have h₁ : (∑ e : costaArticleSymmetryGroup, costaTorusSaddleScale (costaArticleFullTorusAction e q)) ≤
      8*(3*costaSaddleScaleRho) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun e _ ↦ (costaTorusSaddleScale_bounds (costaArticleFullTorusAction e q)).2)
    simpa only [Finset.sum_const, Finset.card_univ, fintype_card_costaArticleSymmetryGroup, nsmul_eq_mul, Nat.cast_ofNat] using h
  unfold costaInvariantTorusSaddleScale
  constructor <;> nlinarith

lemma costaInvariantTorusSaddleScale_saddle :
    costaInvariantTorusSaddleScale (costaTorusProjection omega) = 0 := by
  have h₀ : costaTorusSaddleScale (costaTorusProjection omega) = 0 :=
    (costaTorusSaddleScale_zero_iff _).mpr rfl
  unfold costaInvariantTorusSaddleScale
  simp only [costaArticleFullTorusAction_projection_saddle, h₀, Finset.sum_const_zero, mul_zero]

lemma costaInvariantTorusSaddleScale_pos (q : CostaParameterTorus) (hq : q ≠ costaTorusProjection omega) :
    0 < costaInvariantTorusSaddleScale q := by
  have hs : 0 < ∑ e : costaArticleSymmetryGroup, costaTorusSaddleScale (costaArticleFullTorusAction e q) := by
    apply Finset.sum_pos'
    · exact fun e _ ↦ (costaTorusSaddleScale_bounds _).1
    · refine ⟨1, Finset.mem_univ _, ?_⟩
      simpa using costaTorusSaddleScale_pos q hq
  exact mul_pos (by norm_num) hs

lemma costaInvariantTorusSaddleScale_zero_iff (q : CostaParameterTorus) :
    costaInvariantTorusSaddleScale q = 0 ↔ q = costaTorusProjection omega := by
  constructor
  · intro h
    by_contra hn
    have hp := costaInvariantTorusSaddleScale_pos q hn
    linarith
  · rintro rfl
    exact costaInvariantTorusSaddleScale_saddle

lemma costaInvariantTorusSaddleScale_contMDiffAt (q : CostaParameterTorus) (hq : q ≠ costaTorusProjection omega) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ costaInvariantTorusSaddleScale q := by
  have he (e : costaArticleSymmetryGroup) : costaArticleFullTorusAction e q ≠ costaTorusProjection omega := by
    intro h
    exact hq ((costaArticleFullTorusAction e).injective (h.trans (costaArticleFullTorusAction_projection_saddle e).symm))
  have hs := contMDiffAt_finsetSum (t := Finset.univ) (fun e _ ↦
    (costaTorusSaddleScale_contMDiffAt _ (he e)).comp q (contMDiff_costaArticleFullTorusAction_real e).contMDiffAt)
  exact contMDiffAt_const.mul hs

lemma costaInvariantTorusSaddleScale_eq_position_germ :
    costaInvariantTorusSaddleScale =ᶠ[𝓝 (costaTorusProjection omega)] costaTorusPositionNorm := by
  have he (e : costaArticleSymmetryGroup) : ∀ᶠ q in 𝓝 (costaTorusProjection omega),
      costaTorusSaddleScale (costaArticleFullTorusAction e q) = costaTorusPositionNorm q := by
    have ht : Tendsto (costaArticleFullTorusAction e)
        (𝓝 (costaTorusProjection omega)) (𝓝 (costaTorusProjection omega)) := by
      simpa only [costaArticleFullTorusAction_projection_saddle] using
        (costaArticleFullTorusAction e).continuous.tendsto (costaTorusProjection omega)
    have hreg : ∀ᶠ q in 𝓝 (costaTorusProjection omega), q ∈ costaRegularTorusDomain :=
      isOpen_costaRegularTorusDomain.mem_nhds ((mem_costaRegularTorusDomain omega).mpr omega_mem_costaRegularParameters)
    filter_upwards [costaTorusSaddleScale_eq_position_germ.comp_tendsto ht, hreg] with q hq hqr
    exact hq.trans (costaTorusPositionNorm_action e ⟨q,hqr⟩)
  have hall : ∀ᶠ q in 𝓝 (costaTorusProjection omega), ∀ e : costaArticleSymmetryGroup,
      costaTorusSaddleScale (costaArticleFullTorusAction e q) = costaTorusPositionNorm q :=
    (eventually_all).mpr he
  filter_upwards [hall] with q hq
  unfold costaInvariantTorusSaddleScale
  simp only [hq, Finset.sum_const, Finset.card_univ, fintype_card_costaArticleSymmetryGroup, nsmul_eq_mul, Nat.cast_ofNat]
  ring

def costaInvariantTorusSaddleScaleCMap : C(CostaParameterTorus, ℝ) :=
  ⟨costaInvariantTorusSaddleScale, costaInvariantTorusSaddleScale_continuous⟩

lemma costaInvariantTorusSaddleScale_lift_eq_position_germ :
    (costaInvariantTorusSaddleScale ∘ costaTorusProjection) =ᶠ[𝓝 omega]
      (fun z ↦ ‖costaEuclideanCover z‖) := by
  have he := costaInvariantTorusSaddleScale_eq_position_germ.comp_tendsto
    (isCoveringMap_costaTorusProjection.continuous.tendsto omega)
  filter_upwards [he, isOpen_costaRegularParameters.mem_nhds omega_mem_costaRegularParameters] with z hz hreg
  exact hz.trans (costaTorusPositionNorm_coe hreg)

def costaInvariantSaddleScaleRegion : Set CostaParameterTorus :=
  ⋃ e : costaArticleSymmetryGroup, (costaArticleFullTorusAction e) ⁻¹'
    (costaTorusProjection '' ball omega (costaSaddleScaleRadius/4))

lemma costaInvariantSaddleScaleRegion_mem (q : CostaParameterTorus) :
    q ∈ costaInvariantSaddleScaleRegion ↔ ∃ e : costaArticleSymmetryGroup,
      costaArticleFullTorusAction e q ∈ costaTorusProjection '' ball omega (costaSaddleScaleRadius/4) := by
  simp only [costaInvariantSaddleScaleRegion, Set.mem_iUnion, Set.mem_preimage]

lemma costaInvariantSaddleScaleRegion_isOpen : IsOpen costaInvariantSaddleScaleRegion := by
  apply isOpen_iUnion
  intro e
  exact (isCoveringMap_costaTorusProjection.isOpenMap _ isOpen_ball).preimage
    (costaArticleFullTorusAction e).continuous

lemma costaInvariantSaddleScaleRegion_saddle : costaTorusProjection omega ∈ costaInvariantSaddleScaleRegion := by
  apply (costaInvariantSaddleScaleRegion_mem _).mpr
  refine ⟨1, ?_⟩
  rw [costaArticleFullTorusAction_projection_saddle]
  exact ⟨omega, Metric.mem_ball_self (by positivity [costaSaddleScaleRadius_pos]), rfl⟩


lemma costaInvariantTorusSaddleScale_eq_const_outside (q : CostaParameterTorus)
    (hq : q ∉ costaInvariantSaddleScaleRegion) :
    costaInvariantTorusSaddleScale q = 3*costaSaddleScaleRho := by
  have he (e : costaArticleSymmetryGroup) :
      costaTorusSaddleScale (costaArticleFullTorusAction e q) = 3*costaSaddleScaleRho := by
    apply costaTorusSaddleScale_eq_const_outside
    intro h
    exact hq ((costaInvariantSaddleScaleRegion_mem q).mpr ⟨e,h⟩)
  unfold costaInvariantTorusSaddleScale
  simp only [he, Finset.sum_const, Finset.card_univ, fintype_card_costaArticleSymmetryGroup, nsmul_eq_mul, Nat.cast_ofNat]
  ring


end SteklovLean.Costa

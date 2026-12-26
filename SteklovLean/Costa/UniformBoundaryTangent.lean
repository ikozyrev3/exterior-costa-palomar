module

public import SteklovLean.Costa.IndexArticleSmoothLimit
public import SteklovLean.Costa.UniformBoundaryGradientHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped ContDiff NNReal Manifold
set_option maxHeartbeats 1600000

lemma unit_speed_difference (v : ℝ → ℂ)
    (hv : LipschitzWith 2 v) (hs : ∀ t, 1 / 2 ≤ ‖v t‖) (a b : ℝ) :
    ‖NormedSpace.normalize (v a) - NormedSpace.normalize (v b)‖ ≤ 8 * |a-b| := by
  have hp (t : ℝ) : 0 < ‖v t‖ := lt_of_lt_of_le (by norm_num) (hs t)
  have hd : ‖v a - v b‖ ≤ 2 * |a-b| := by
    simpa only [NNReal.coe_ofNat,Real.norm_eq_abs] using hv.norm_sub_le a b
  refine (costaIndex_normalize_sub_norm_le _ _ (hp b) (hp a)).trans ?_
  rw [div_le_iff₀ (hp b)]
  nlinarith [mul_le_mul_of_nonneg_left (hs b) (abs_nonneg (a-b))]

/-- Scaled variation of the oriented flat tangent in the inherited quotient distance. -/
theorem costaBoundaryTangent_scaled_lipschitz (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ → ∀ p r : CostaPhysicalHoleBoundary ε,
      ε * ‖complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε p) -
        complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε r)‖ ≤
        (8 * Real.pi ^ 2) * dist p r := by
  obtain ⟨a,ha,hu⟩ := saddleRescaledSphereLevel_global_article_boundary_tangent_lipschitz
  obtain ⟨b,hb,hd⟩ := costaPhysicalHoleBoundary_article_curve_quotient_distance_lower_bound H
  obtain ⟨c,hc,hr⟩ := saddleRescaledSphereLevel_existsUnique_radial_root
  obtain ⟨d,hd',hn⟩ := costaPhysicalHoleBoundary_article_level_derivative_negative H
  refine ⟨min (min a b) (min c d), by positivity, ?_⟩
  intro ε hε h p r
  simp only [lt_min_iff] at h
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h
  obtain ⟨R,_,_,_,_,hR,hlip⟩ := hu ε hε h₁ 1 (by simp)
  obtain ⟨S,_,_,hS,_,hper,hfront,hcover,hshort⟩ := hd ε hε h₂
  obtain ⟨U,_,_,hU,_,hspeed,hboundary⟩ := hn ε hε h₄ 1 (by simp)
  have he : R = S ∧ U = S := by
    suffices ∀ t, R t = S t ∧ U t = S t from
      ⟨funext fun t => (this t).1, funext fun t => (this t).2⟩
    intro t
    obtain ⟨_,_,huniq⟩ := hr ε hε h₃ (saddleUnitCircleDirection 1 t)
      (saddleUnitCircleDirection_norm (by norm_num) t)
    exact ⟨(huniq _ ⟨(hR t).1,(hR t).2.1,(hR t).2.2.1⟩).trans (huniq _ (hS t)).symm,
      (huniq _ (hU t)).trans (huniq _ (hS t)).symm⟩
  obtain ⟨rfl,rfl⟩ := he
  let γ := saddleRescaledBoundaryArticleCoordinate ε U 1
  let z := fun t => omega + ((ε / Real.pi : ℝ) : ℂ) * γ t
  let q := costaPhysicalHoleFrontierCurve ε z hfront
  have hunit (t : ℝ) : complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε (q t)) =
      NormedSpace.normalize (deriv γ t) := by
    obtain ⟨w,hw,hnormal,_⟩ := hboundary t
    have hw' : w = q t := Subtype.ext hw
    rw [hw'] at hnormal
    change (‖deriv γ t‖⁻¹ : ℝ) • (Complex.I * deriv γ t) =
      Complex.I * complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε (q t)) at hnormal
    have hrotate := congrArg (fun w : ℂ => -Complex.I * w) hnormal
    simpa [NormedSpace.normalize,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using hrotate.symm
  have hprev (t : ℝ) : q (t - 2 * Real.pi) = q t := by
    apply Subtype.ext
    change costaTorusProjection (z _) = costaTorusProjection (z t)
    have hp : Function.Periodic γ (2 * Real.pi) := hper
    unfold z
    rw [hp.sub_eq]
  obtain ⟨s,hs,hps⟩ := hcover p.val p.property
  obtain ⟨t,ht,hrt⟩ := hcover r.val r.property
  have hp : q s = p := Subtype.ext hps.symm
  have hq : q t = r := Subtype.ext hrt.symm
  have hrep : ∃ x y, q x = p ∧ q y = r ∧ |x-y| ≤ Real.pi := by
    by_cases hst : |s-t| ≤ Real.pi
    · exact ⟨s,t,hp,hq,hst⟩
    rw [abs_le] at hst
    replace hst := not_and_or.mp hst
    by_cases hle : s ≤ t
    · refine ⟨s,t-2*Real.pi,hp,(hprev t).trans hq,abs_le.mpr ?_⟩
      rcases hst with hst | hst <;> constructor <;> linarith [hs.1,ht.2,Real.pi_pos]
    · refine ⟨s-2*Real.pi,t,(hprev s).trans hp,hq,abs_le.mpr ?_⟩
      rcases hst with hst | hst <;> constructor <;> linarith [ht.1,hs.2,Real.pi_pos]
  obtain ⟨x,y,rfl,rfl,hxy⟩ := hrep
  rw [hunit,hunit]
  have hc' : ε / Real.pi ^ 2 * |x-y| ≤ dist (q x) (q y) := hshort x y hxy
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hc'
  refine (mul_le_mul_of_nonneg_left (unit_speed_difference (deriv γ) hlip hspeed x y) hε.le).trans ?_
  linarith only [hc']

theorem costaBoundaryTangent_scaled_holder (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ hn : ε < costaBoundaryNormalRadius H,
      let := costaPhysicalBoundaryChartedSpace H ε hε (hn.trans_le (costaBoundaryNormalRadius_le H))
      ∀ α : ℝ≥0, α ≤ 1 →
        let T : C(CostaPhysicalHoleBoundary ε,ℂ) :=
          ⟨fun q => complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q),
            (contMDiff_costaBoundaryCanonicalFlatTangent H ε hε hn).continuous⟩
        MemHolder α T ∧ costaScaledHolderSize ε α T ≤ 1 + 8 * Real.pi ^ 2 := by
  obtain ⟨δ,hδ,h⟩ := costaBoundaryTangent_scaled_lipschitz H
  refine ⟨δ,hδ,?_⟩
  intro ε hε he hn _ α hα T
  refine costaScaledHolderSize_of_scaled_lipschitz ε hε α hα T 1 _ ?_
    (by nlinarith [Real.pi_gt_three]) (h ε hε he)
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro q
  exact (complexCovectorUnitTangent_norm _ (costaBoundaryFlatLevelCovector_ne_zero H ε hε hn q)).le

theorem costaBoundaryFlatOutwardNormal_scaled_holder (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ hn : ε < costaBoundaryNormalRadius H,
      let := costaPhysicalBoundaryChartedSpace H ε hε (hn.trans_le (costaBoundaryNormalRadius_le H))
      ∀ α : ℝ≥0, α ≤ 1 →
        let N : C(CostaPhysicalHoleBoundary ε,ℂ) :=
          ⟨costaBoundaryFlatOutwardNormal ε,
            (contMDiff_costaBoundaryFlatOutwardNormal H ε hε hn).continuous⟩
        MemHolder α N ∧ costaScaledHolderSize ε α N ≤ 1 + 8 * Real.pi ^ 2 := by
  obtain ⟨δ,hδ,h⟩ := costaBoundaryTangent_scaled_lipschitz H
  refine ⟨δ,hδ,?_⟩
  intro ε hε he hn _ α hα N
  refine costaScaledHolderSize_of_scaled_lipschitz ε hε α hα N 1 _ ?_
    (by nlinarith [Real.pi_gt_three]) ?_
  · apply (ContinuousMap.norm_le _ zero_le_one).mpr
    exact fun q => (costaBoundaryFlatOutwardNormal_norm H ε hε hn q).le
  · intro p r
    let T := fun q => complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q)
    change ε * ‖Complex.I * T p - Complex.I * T r‖ ≤ _
    rw [← mul_sub,norm_mul,Complex.norm_I,one_mul]
    exact h ε hε he p r

open Manifold
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
theorem costaBoundary_gradient_correction_uniform
    (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ r > 0, ∀ s (hs : 0 < s), s < r → ∀ (hn : s < costaBoundaryNormalRadius H),
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      let := costaPhysicalBoundaryChartedSpace H s hs hat
      ∀ (α : ℝ≥0), α ≤ 1 → ∀ (u : CostaPhysicalHoleWeightedSource H s hs α)
        (P Q : C(CostaPhysicalHoleBoundary s,ℂ)),
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 P → MemHolder α P → MemHolder α Q →
        (∀ q, mvfderiv 𝓘(ℝ, ℝ) P q (costaBoundaryCanonicalTangent H s hs hn q) = Q q) →
        let G := costaWeightedSourceBoundaryGradient H s hs α u
        let V : C(CostaPhysicalHoleBoundary s,ℝ) :=
          ⟨fun q => G q (P q), G.continuous.clm_apply P.continuous⟩
        ∃ J : C(CostaPhysicalHoleBoundary s,ℝ),
          (∀ q, J q = costaBoundaryArclengthDerivative H s hs hn V q) ∧
          MemHolder α V ∧ MemHolder α J ∧
          costaScaledHolderSize s α V + s * costaScaledHolderSize s α J ≤
            (1 + Real.pi ^ 2) * ‖u‖ * costaScaledHolderSize s α P +
            ((2 + 2 * (8 * Real.pi) ^ (α : ℝ)) * ‖u‖ *
              (1 + 8 * Real.pi ^ 2) * costaScaledHolderSize s α P +
            s * ((1 + Real.pi ^ 2) * ‖u‖ * costaScaledHolderSize s α Q)) := by
  obtain ⟨a,ha,ht⟩ := costaBoundaryTangent_scaled_holder H
  obtain ⟨b,hb,hj⟩ := costaBoundary_gradient_correction_scaled H
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro s hs hr hn hat inst α hα u P Q hp hP hQ hPQ G V
  obtain ⟨hsa,hsb⟩ := lt_min_iff.mp hr
  obtain ⟨J,hJ,hV,hmem,hsize⟩ := hj s hs hsb hn α hα u P Q hp hP hQ hPQ
  refine ⟨J,hJ,hV,hmem,hsize.trans (add_le_add le_rfl (add_le_add ?_ le_rfl))⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ht s hs hsa hn α hα).2 (by positivity))
    (by unfold costaScaledHolderSize; positivity)

end SteklovLean.Costa

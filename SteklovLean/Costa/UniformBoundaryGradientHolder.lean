module

public import SteklovLean.Costa.BoundaryGradientCorrection
public import SteklovLean.Costa.UniformBoundaryGradientTrace

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Manifold
open scoped NNReal Manifold ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace

/-- Use the derivative bound below scale s and the uniform bound above it. -/
theorem costaScaledHolderSize_of_scaled_lipschitz
    {X F : Type*} [MetricSpace X] [CompactSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℝ) (hs : 0 < s) (α : ℝ≥0) (hα : α ≤ 1) (f : C(X,F))
    (M K : ℝ) (hf : ‖f‖ ≤ M) (hk : 2 * M ≤ K)
    (hl : ∀ p q, s * ‖f p - f q‖ ≤ K * dist p q) :
    MemHolder α f ∧ costaScaledHolderSize s α f ≤ M + K := by
  have hK : 0 ≤ K := by linarith [norm_nonneg f]
  have hC : 0 ≤ K / s ^ (α : ℝ) := by positivity
  have h : HolderWith (Real.toNNReal (K / s ^ (α : ℝ))) α f := by
    apply compactHolderWith_of_dist_bound
    intro p q
    rw [Real.coe_toNNReal _ hC, dist_eq_norm, div_mul_eq_mul_div, mul_div_assoc,
      ← Real.div_rpow dist_nonneg hs.le]
    rcases le_total (dist p q) s with hd | hd
    · have he := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg dist_nonneg hs.le)
        ((div_le_one hs).mpr hd) α.coe_nonneg (show (α : ℝ) ≤ 1 by exact_mod_cast hα)
      rw [Real.rpow_one] at he
      refine le_trans ?_ (mul_le_mul_of_nonneg_left he hK)
      rw [← mul_div_assoc, le_div_iff₀ hs, mul_comm]
      exact hl p q
    · have hsum := add_le_add ((f.norm_coe_le_norm p).trans hf)
        ((f.norm_coe_le_norm q).trans hf)
      refine (norm_sub_le _ _).trans (hsum.trans ?_)
      rw [← two_mul]
      exact hk.trans (le_mul_of_one_le_right hK
        (Real.one_le_rpow ((one_le_div hs).mpr hd) α.coe_nonneg))
  have hn : (nnHolderNorm α f : ℝ) ≤ K / s ^ (α : ℝ) := by
    exact (show (nnHolderNorm α f : ℝ) ≤ (Real.toNNReal (K / s ^ (α : ℝ)) : ℝ) by
      exact_mod_cast h.nnholderNorm_le).trans_eq (Real.coe_toNNReal _ hC)
  refine ⟨⟨_, h⟩, add_le_add hf ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hn

theorem costaBoundaryGradient_scaled_holder (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ r > 0, ∀ s (hs : 0 < s), s < r → ∀ (α : ℝ≥0), α ≤ 1 →
      ∀ u : CostaPhysicalHoleWeightedSource H s hs α,
        let G := costaWeightedSourceBoundaryGradient H s hs α u
        MemHolder α G ∧ costaScaledHolderSize s α G ≤ (1 + Real.pi ^ 2) * ‖u‖ := by
  obtain ⟨r,hr,h⟩ := costaBoundaryGradient_scaled_lipschitz H
  refine ⟨r,hr,?_⟩
  intro s hs hsr α hα u G
  have hf : ‖G‖ ≤ ‖u‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg u)).mpr
    intro q
    exact (u.val.2.1.norm_coe_le_norm (costaPhysicalBoundaryToHole s q)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  rw [add_mul,one_mul]
  exact costaScaledHolderSize_of_scaled_lipschitz s hs α hα G ‖u‖ _ hf
    (mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_three]) (norm_nonneg u))
    (h s hs hsr α u)

theorem costaBoundary_gradient_correction_scaled
    (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ r > 0, ∀ s (hs : 0 < s), s < r → ∀ (hn : s < costaBoundaryNormalRadius H),
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      let := costaPhysicalBoundaryChartedSpace H s hs hat
      ∀ (α : ℝ≥0), α ≤ 1 → ∀ (u : CostaPhysicalHoleWeightedSource H s hs α)
        (P Q : C(CostaPhysicalHoleBoundary s,ℂ)),
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 P → MemHolder α P → MemHolder α Q →
        (∀ q, mvfderiv 𝓘(ℝ, ℝ) P q (costaBoundaryCanonicalTangent H s hs hn q) = Q q) →
        let G := costaWeightedSourceBoundaryGradient H s hs α u
        let T : C(CostaPhysicalHoleBoundary s,ℂ) :=
          ⟨fun q => complexCovectorUnitTangent (costaBoundaryFlatLevelCovector s q),
            (contMDiff_costaBoundaryCanonicalFlatTangent H s hs hn).continuous⟩
        let V : C(CostaPhysicalHoleBoundary s,ℝ) :=
          ⟨fun q => G q (P q), G.continuous.clm_apply P.continuous⟩
        ∃ J : C(CostaPhysicalHoleBoundary s,ℝ),
          (∀ q, J q = costaBoundaryArclengthDerivative H s hs hn V q) ∧
          MemHolder α V ∧ MemHolder α J ∧
          costaScaledHolderSize s α V + s * costaScaledHolderSize s α J ≤
            (1 + Real.pi ^ 2) * ‖u‖ * costaScaledHolderSize s α P +
            ((2 + 2 * (8 * Real.pi) ^ (α : ℝ)) * ‖u‖ *
              costaScaledHolderSize s α T * costaScaledHolderSize s α P +
            s * ((1 + Real.pi ^ 2) * ‖u‖ * costaScaledHolderSize s α Q)) := by
  obtain ⟨a,ha,hg⟩ := costaBoundaryGradient_scaled_holder H
  obtain ⟨b,hb,hj⟩ := costaBoundary_gradient_correction_estimate H
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro s hs hr hn hat inst α hα u P Q hp hP hQ hPQ G T V
  obtain ⟨hsa,hsb⟩ := lt_min_iff.mp hr
  obtain ⟨hG,hbound⟩ := hg s hs hsa α hα u
  obtain ⟨J,hJ,hmem,hsize⟩ := hj s hs hsb hn α hα u P Q hp hP hQ hPQ
  refine ⟨J,hJ,compactHolder_clm_apply_memHolder α G P hG hP,hmem,add_le_add ?_ ?_⟩
  · exact (costaScaledHolderSize_apply s hs α G P hG hP).trans
      (mul_le_mul_of_nonneg_right hbound (by unfold costaScaledHolderSize; positivity))
  · exact hsize.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hbound (by unfold costaScaledHolderSize; positivity)) hs.le))

end SteklovLean.Costa

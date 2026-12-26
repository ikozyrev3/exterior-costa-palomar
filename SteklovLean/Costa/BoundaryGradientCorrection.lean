module

public import SteklovLean.Costa.BoundaryCovectorPairingDerivative
public import SteklovLean.Costa.UniformBoundaryHessianTrace
public import SteklovLean.Costa.WeightedBoundaryGradientDifferential

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Manifold
open scoped NNReal Manifold ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace

theorem costaScaledHolderSize_add {X : Type*} [MetricSpace X] [CompactSpace X]
    (s : ℝ) (hs : 0 < s) (α : ℝ≥0) (f g : C(X,ℝ))
    (hf : MemHolder α f) (hg : MemHolder α g) :
    costaScaledHolderSize s α (f+g) ≤ costaScaledHolderSize s α f + costaScaledHolderSize s α g := by
  have h : (nnHolderNorm α (f+g) : ℝ) ≤ (nnHolderNorm α f : ℝ) + (nnHolderNorm α g : ℝ) := by
    exact_mod_cast hf.nnHolderNorm_add_le hg
  unfold costaScaledHolderSize
  linarith [norm_add_le f g,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ s ^ (α : ℝ))]

theorem costaBoundary_gradient_correction_estimate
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
        ∃ J : C(CostaPhysicalHoleBoundary s,ℝ),
          (∀ q, J q = costaBoundaryArclengthDerivative H s hs hn (fun p => G p (P p)) q) ∧
          MemHolder α J ∧
          s * costaScaledHolderSize s α J ≤
            (2 + 2 * (8 * Real.pi) ^ (α : ℝ)) * ‖u‖ *
              costaScaledHolderSize s α T * costaScaledHolderSize s α P +
            s * (costaScaledHolderSize s α G * costaScaledHolderSize s α Q) := by
  obtain ⟨a,ha,_,hg⟩ := costa_exists_weighted_boundary_gradient_C1_radius H
  obtain ⟨b,hb,_,hd⟩ := costa_exists_weighted_boundary_gradient_differential_radius H
  obtain ⟨c,hc,hgh⟩ := costa_exists_weighted_boundary_gradient_Holder_radius H
  refine ⟨min (min a b) (min c (costaArticleScaleRadius H)),
    lt_min (lt_min ha hb) (lt_min hc (costaArticleScaleRadius_pos H)),?_⟩
  intro s hs hsr hn
  simp only [lt_min_iff] at hsr
  obtain ⟨⟨hsa,hsb⟩,hsc,hscale⟩ := hsr
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  let := costaPhysicalBoundaryChartedSpace H s hs hat
  let := costaPhysicalBoundary_isManifold H s hs hat
  intro _ _ α hα u P Q hp hP hQ hPQ G T
  let B := costaWeightedSourceBoundaryHessian H s hs α u
  let J₁ : C(CostaPhysicalHoleBoundary s,ℝ) :=
    ⟨fun q => B q (T q) (P q), (B.continuous.clm_apply T.continuous).clm_apply P.continuous⟩
  let J₂ : C(CostaPhysicalHoleBoundary s,ℝ) :=
    ⟨fun q => G q (Q q), G.continuous.clm_apply Q.continuous⟩
  have hT : MemHolder α T := (costaBoundary_geometric_fields_memHolder H s hs hn α hα).2.1
  have hG : MemHolder α G := hgh s hs hsc α α hα u
  obtain ⟨h₁,hbound⟩ := costaBoundaryHessian_scaled_contraction H s hs hscale α u T P hT hP
  have h₂ : MemHolder α J₂ := compactHolder_clm_apply_memHolder α G Q hG hQ
  refine ⟨J₁+J₂,?_,h₁.add h₂,?_⟩
  · intro q
    have h := mvfderiv_boundary_covector_pairing
      ((hg s hs hsa α u q).mdifferentiableAt (by norm_num))
      ((hp q).mdifferentiableAt (by norm_num)) (costaBoundaryCanonicalTangent H s hs hn q)
    rw [(hd s hs hsb α u q).2,hPQ] at h
    exact h.symm
  · refine (mul_le_mul_of_nonneg_left (costaScaledHolderSize_add s hs α J₁ J₂ h₁ h₂) hs.le).trans ?_
    rw [mul_add]
    exact add_le_add hbound (mul_le_mul_of_nonneg_left
      (costaScaledHolderSize_apply s hs α G Q hG hQ) hs.le)

end SteklovLean.Costa

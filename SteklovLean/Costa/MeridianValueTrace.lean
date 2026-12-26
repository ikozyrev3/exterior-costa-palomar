module

public import SteklovLean.Costa.MeridianSupportRemainder
public import SteklovLean.Costa.UniformConormalScale

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Manifold
open scoped NNReal Manifold ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace

/-- The weighted source restricted to the moving frontier, with the
derivative taken in the canonical flat arclength direction. -/
theorem costaBoundaryValue_scaled_first_order (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ K > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ → ∀ hn : s < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      let := costaPhysicalBoundaryChartedSpace H s hs hat
      ∀ α : ℝ≥0, α ≤ 1 → ∀ u : CostaPhysicalHoleWeightedSource H s hs α,
        let U := costaWeightedSourceBoundaryValue H s hs α u
        ∃ J : C(CostaPhysicalHoleBoundary s,ℝ),
          (∀ p, J p = costaBoundaryArclengthDerivative H s hs hn U p) ∧
          ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 U ∧ MemHolder α U ∧ MemHolder α J ∧
          costaScaledHolderSize s α U + s * costaScaledHolderSize s α J ≤ K * s * ‖u‖ := by
  obtain ⟨a,ha,_,hu⟩ := costa_exists_weighted_boundary_value_C2_radius H
  obtain ⟨b,hb,_,hd⟩ := costa_exists_weighted_boundary_differential_radius H
  obtain ⟨c,hc,hg⟩ := costaBoundaryGradient_scaled_holder H
  obtain ⟨d,hD,ht⟩ := costaBoundaryTangent_scaled_holder H
  obtain ⟨e,he,hl⟩ := costaBoundary_arclength_to_lipschitz H
  refine ⟨(1 + Real.pi ^ 2) + (1 + Real.pi ^ 2) * (1 + 8 * Real.pi ^ 2),by positivity,
    min (min a b) (min (min c d) (min e (costaArticleScaleRadius H))),
    lt_min (lt_min ha hb) (lt_min (lt_min hc hD) (lt_min he (costaArticleScaleRadius_pos H))),?_⟩
  intro s hs h hn hat inst α hα u U
  simp only [lt_min_iff] at h
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ := h
  let G := costaWeightedSourceBoundaryGradient H s hs α u
  let T : C(CostaPhysicalHoleBoundary s,ℂ) :=
    ⟨fun q => complexCovectorUnitTangent (costaBoundaryFlatLevelCovector s q),
      (contMDiff_costaBoundaryCanonicalFlatTangent H s hs hn).continuous⟩
  let J : C(CostaPhysicalHoleBoundary s,ℝ) :=
    ⟨fun p => G p (T p),G.continuous.clm_apply T.continuous⟩
  have hj (p) : J p = costaBoundaryArclengthDerivative H s hs hn U p :=
    (hd s hs h₂ α u p).2.1.symm
  have hjb (p) : s * |costaBoundaryArclengthDerivative H s hs hn U p| ≤ s * ‖u‖ := by
    exact mul_le_mul_of_nonneg_left (hd s hs h₂ α u p).2.2 hs.le
  have hU := hu s hs h₁ α u
  have hp := hl s hs h₅ hn U (s * ‖u‖) (by positivity) (hU.of_le (by norm_num)) hjb
  obtain ⟨hm,hbound⟩ := costaScaledHolderSize_of_scaled_lipschitz s hs α hα U _ _
    (costaWeightedSourceBoundaryValue_scaled_norm_bound H s hs h₆ α u)
    (mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_three]) (by positivity)) hp
  obtain ⟨hG,hgb⟩ := hg s hs h₃ α hα u
  obtain ⟨hT,htb⟩ := ht s hs h₄ hn α hα
  have hjs := (costaScaledHolderSize_apply s hs α G T hG hT).trans
    (mul_le_mul hgb htb (by unfold costaScaledHolderSize; positivity) (by positivity))
  refine ⟨J,hj,hU,hm,compactHolder_clm_apply_memHolder α G T hG hT,?_⟩
  refine (add_le_add hbound (mul_le_mul_of_nonneg_left hjs hs.le)).trans_eq ?_
  exact (show ∀ w : ℝ, s*w + Real.pi^2*(s*w)+s*((1+Real.pi^2)*w*(1+8*Real.pi^2)) =
    ((1+Real.pi^2)+(1+Real.pi^2)*(1+8*Real.pi^2))*s*w by intro w; ring) ‖u‖

theorem costaBoundary_scaled_first_order_mul (H : HoffmanMeeks1985CostaEmbeddedness)
    (s : ℝ) (hs : 0 < s) (hn : s < costaBoundaryNormalRadius H) (α : ℝ≥0)
    (f g F G : C(CostaPhysicalHoleBoundary s,ℝ)) :
    let := costaPhysicalBoundaryChartedSpace H s hs (hn.trans_le (costaBoundaryNormalRadius_le H))
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 f → ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g →
    (∀ p, F p = costaBoundaryArclengthDerivative H s hs hn f p) →
    (∀ p, G p = costaBoundaryArclengthDerivative H s hs hn g p) →
    MemHolder α f → MemHolder α g → MemHolder α F → MemHolder α G →
    let J := F*g + f*G
    let N := costaScaledHolderSize (X := CostaPhysicalHoleBoundary s) (F := ℝ) s α
    (∀ p, J p = costaBoundaryArclengthDerivative H s hs hn (f*g) p) ∧
    MemHolder α (f*g) ∧ MemHolder α J ∧
    N (f*g) + s*N J ≤ (N f+s*N F)*(N g+s*N G) := by
  intro inst hf hg hF hG mf mg mF mG J N
  have prod (a b : C(CostaPhysicalHoleBoundary s,ℝ)) (ha : MemHolder α a) (hb : MemHolder α b) :
      MemHolder α (a*b) ∧ N (a*b) ≤ N a * N b :=
    costaScaledHolderSize_smul s hs α a b ha hb
  obtain ⟨m₁,h₁⟩ := prod F g mF mg
  obtain ⟨m₂,h₂⟩ := prod f G mf mG
  refine ⟨?_,(prod f g mf mg).1,m₁.add m₂,?_⟩
  · intro p
    change F p * g p + f p * G p = _
    rw [hF,hG]
    exact (scalarFieldDerivative_mul_rule (costaBoundaryCanonicalTangent H s hs hn)
      f g p ((hf p).mdifferentiableAt (by norm_num)) ((hg p).mdifferentiableAt (by norm_num))).symm
  · have hj := (costaScaledHolderSize_add s hs α _ _ m₁ m₂).trans (add_le_add h₁ h₂)
    refine (add_le_add (prod f g mf mg).2 (mul_le_mul_of_nonneg_left hj hs.le)).trans ?_
    have aux (a b c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
        a*b+s*(c*b+a*d) ≤ (a+s*c)*(b+s*d) := by
      nlinarith only [show 0 ≤ s^2*c*d by positivity]
    apply aux <;> unfold N costaScaledHolderSize <;> positivity

/-- Multiplication of the moving trace by a scalar boundary coefficient.
The coefficient and its tangential derivative retain their own scaled sizes. -/
theorem costaBoundaryValue_scaled_first_order_mul (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ K > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ → ∀ hn : s < costaBoundaryNormalRadius H,
      let := costaPhysicalBoundaryChartedSpace H s hs (hn.trans_le (costaBoundaryNormalRadius_le H))
      ∀ α : ℝ≥0, α ≤ 1 → ∀ (u : CostaPhysicalHoleWeightedSource H s hs α)
        (g G : C(CostaPhysicalHoleBoundary s,ℝ)),
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 g →
        (∀ p, G p = costaBoundaryArclengthDerivative H s hs hn g p) →
        MemHolder α g → MemHolder α G →
        let U := costaWeightedSourceBoundaryValue H s hs α u
        let N := costaScaledHolderSize (X := CostaPhysicalHoleBoundary s) (F := ℝ) s α
        ∃ J : C(CostaPhysicalHoleBoundary s,ℝ),
          (∀ p, J p = costaBoundaryArclengthDerivative H s hs hn (U*g) p) ∧
          MemHolder α (U*g) ∧ MemHolder α J ∧
          N (U*g) + s*N J ≤ K*s*‖u‖*(N g+s*N G) := by
  obtain ⟨K,hK,δ,hδ,h⟩ := costaBoundaryValue_scaled_first_order H
  refine ⟨K,hK,δ,hδ,?_⟩
  intro s hs hδs hn inst α hα u g G hg hG mg mG U N
  obtain ⟨F,hF,hu,mu,mF,hb⟩ := h s hs hδs hn α hα u
  obtain ⟨hj,hm,hJ,he⟩ := costaBoundary_scaled_first_order_mul H s hs hn α U g F G
    (hu.of_le (by norm_num)) hg hF hG mu mg mF mG
  exact ⟨_,hj,hm,hJ,he.trans (mul_le_mul_of_nonneg_right hb
    (by unfold costaScaledHolderSize; positivity))⟩

end SteklovLean.Costa

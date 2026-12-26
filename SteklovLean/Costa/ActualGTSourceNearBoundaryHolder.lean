module

public import SteklovLean.Costa.ActualGTSourceHolder

@[expose] public section

/-! Recenter the uniform GT estimate from a boundary chart center to nearby
physical points, using the actual global Lipschitz bound for the article
weight. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Metric Set
open scoped NNReal Topology

/-- Under the actual closed-collar equivalence, the center of a Costa GT
boundary chart lies on the article level set, and therefore its truncated
article weight is exactly `epsilon`. The upper level bound follows by
continuity from points on the graph's exterior side. -/
theorem costaGTPhysicalArticleCarrierMap_center_weight_eq
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε ρ δ : ℝ)
    (hε : 0 < ε) (hεscale : ε < costaArticleScaleRadius hHM)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16 * δ)
    (hδsmall : δ ≤ 1 / 128)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hclosed : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε ≤ (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r ≤ c.graphFunction x)) :
    costaPhysicalHoleWeight hHM ε
      (costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall
        γ t₀ c hclosed 0) = ε := by
  let A := costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega
  let carrier := costaGTPhysicalArticleCarrierMap ε ρ δ hρ hδ hρeq hδsmall
    γ t₀ c hclosed
  let F : ℝ → ℝ := fun r =>
    costaInvariantTorusSaddleScale (costaTorusProjection (A (0, r)))
  have hzero : (0 : CostaGTPlane) ∈ costaGTOuterHalfSquare := by
    change (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) ∧
      (0 : ℝ) ∈ Icc (-(1 / 32 : ℝ)) 0
    norm_num
  have hcenterVal : (carrier 0).val = costaTorusProjection (A (0, 0)) := by
    simp only [carrier, costaGTPhysicalArticleCarrierMap, dif_pos hzero]
    change costaTorusProjection (costaGTPhysicalArticleMap γ t₀ ε ρ c 0) = _
    rw [costaGTPhysicalArticleMap]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
    rw [CostaBoundaryProjectionFlatteningChart.graph_value_center γ t₀ c]
  have hAcontinuous : Continuous A := by
    dsimp [A, costaArticleGraphAffineMap]
    fun_prop
  have hFcontinuous : Continuous F := by
    dsimp [F]
    exact costaInvariantTorusSaddleScale_continuous.comp
      (isCoveringMap_costaTorusProjection.continuous.comp
        (hAcontinuous.comp (continuous_const.prodMk continuous_id)))
  have hgraph0 : c.graphFunction 0 = 0 :=
    CostaBoundaryProjectionFlatteningChart.graph_value_center γ t₀ c
  have hFzeroLower : ε ≤ F 0 := by
    have hstrip : |(0 : ℝ) - c.graphFunction 0| ≤ δ := by
      rw [hgraph0]
      simp [hδ.le]
    have hlevel := hclosed 0 (by norm_num) 0 hstrip
    have hbelow : (0 : ℝ) ≤ c.graphFunction 0 := by rw [hgraph0]
    simpa [F, A] using hlevel.mpr hbelow
  have hFzeroUpper : F 0 ≤ ε := by
    by_contra hnot
    have hgt : ε < F 0 := lt_of_not_ge hnot
    have hnhds : {r : ℝ | ε < F r} ∈ 𝓝 (0 : ℝ) :=
      hFcontinuous.continuousAt.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds hgt)
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let s : ℝ := min (δ / 2) (r₀ / 2)
    have hs : 0 < s := lt_min (by linarith [hδ]) (by linarith [hr₀])
    have hsδ : s ≤ δ := (min_le_left _ _).trans (by linarith [hδ])
    have hsr₀ : s < r₀ := (min_le_right _ _).trans_lt (by linarith [hr₀])
    have hsball : s ∈ ball 0 r₀ := by
      rw [Metric.mem_ball, Real.dist_eq]
      simpa [abs_of_pos hs] using hsr₀
    have hslevel : ε < F s := hball hsball
    have hstrip : |s - c.graphFunction 0| ≤ δ := by
      rw [hgraph0, sub_zero, abs_of_pos hs]
      exact hsδ
    have hlevel := hclosed 0 (by norm_num) s hstrip
    have hnotlevel : ¬ ε ≤ F s := by
      intro h
      have hbelow := hlevel.mp h
      rw [hgraph0] at hbelow
      exact (not_le_of_gt hs) hbelow
    exact hnotlevel (le_of_lt hslevel)
  have hFzero : F 0 = ε := le_antisymm hFzeroUpper hFzeroLower
  have hcenterScale :
      costaInvariantTorusSaddleScale (carrier 0).val = ε := by
    rw [hcenterVal]
    simpa only [F, A] using hFzero
  change costaArticleSaddleWeight hHM (carrier 0).val = ε
  rw [costaArticleSaddleWeight, hcenterScale]
  exact costaScaleProfile_eq_self (costaArticleScaleRadius hHM)
    (costaArticleScaleRadius_pos hHM) ε hε.le (by
      linarith [hεscale, costaArticleScaleRadius_pos hHM])


end SteklovLean.Costa

module

public import SteklovLean.Costa.BoundaryIntrinsicSuprema
public import SteklovLean.Costa.CanonicalArclengthDerivative

@[expose] public section

/-! Constant canonical orientation on closed coordinate cores and exact
Holder compatibility of the genuine global signed derivative. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
universe u
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology NNReal ContDiff Manifold Bundle

lemma memHolder_and_norm_eq_of_pair_dist_eq
    {X : Type*} [MetricSpace X] (α : ℝ≥0) (f g : X → ℝ)
    (h : ∀ x y, dist (f x) (f y) = dist (g x) (g y)) (hg : MemHolder α g) :
    MemHolder α f ∧ nnHolderNorm α f = nnHolderNorm α g := by
  have hf : HolderWith (nnHolderNorm α g) α f :=
    compactHolderWith_of_dist_bound α (nnHolderNorm α g) f
      (fun x y => (h x y).trans_le (hg.holderWith.dist_le x y))
  have hg' : HolderWith (nnHolderNorm α f) α g :=
    compactHolderWith_of_dist_bound α (nnHolderNorm α f) g
      (fun x y => (h x y).symm.trans_le (hf.memHolder.holderWith.dist_le x y))
  exact ⟨hf.memHolder, le_antisymm hf.nnholderNorm_le hg'.nnholderNorm_le⟩

lemma costaBoundaryArclength_chart_coefficient_constant_Icc
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let := costaBoundaryFlatRiemannianBundle hHM ε hε (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ (c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) →
      (∀ t ∈ c.target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c.symm t 1‖ = 1) →
      ∀ (a b : ℝ), Icc a b ⊆ c.target → ∀ x y : Icc a b,
        costaBoundaryArclengthDerivative hHM ε hε hερ c (c.symm x) =
          costaBoundaryArclengthDerivative hHM ε hε hερ c (c.symm y) := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ c, _ → _ → ∀ a b, _ → ∀ x y, _
  intro c hc hu a b hsub x y
  let g := fun t : Icc a b => costaBoundaryArclengthDerivative hHM ε hε hερ c (c.symm t)
  have hmap : Continuous (fun t : Icc a b => c.symm (t : ℝ)) :=
    (c.symm.continuousOn.mono hsub).domRestrict
  have hloc : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq g).mpr
    intro t
    have ht := costaBoundaryArclength_chart_coefficient_locally_constant hHM ε hε hερ
      c hc hu (c.symm t) (c.symm.map_source (hsub t.property))
    exact hmap.continuousAt.tendsto.eventually ht
  let : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact hloc.apply_eq_of_preconnectedSpace x y

lemma costaBoundaryArclength_increment_eq_coordinate_Icc
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let := costaBoundaryFlatRiemannianBundle hHM ε hε (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ (c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) →
      (∀ t ∈ c.target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c.symm t 1‖ = 1) →
      ∀ (a b : ℝ), Icc a b ⊆ c.target → ∀ (f : CostaPhysicalHoleBoundary ε → ℝ) (x y : Icc a b),
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (c.symm x) →
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (c.symm y) →
        |costaBoundaryArclengthDerivative hHM ε hε hερ f (c.symm x) -
          costaBoundaryArclengthDerivative hHM ε hε hερ f (c.symm y)| =
          |deriv (f ∘ c.symm) x - deriv (f ∘ c.symm) y| := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ c, _ → _ → ∀ a b, _ → ∀ f x y, _ → _ → _
  intro c hc hu a b hsub f x y hx hy
  have hfx := costaBoundaryArclengthDerivative_chart_formula hHM ε hε hερ
    c hc f (c.symm x) (c.symm.map_source (hsub x.property)) hx
  have hfy := costaBoundaryArclengthDerivative_chart_formula hHM ε hε hερ
    c hc f (c.symm y) (c.symm.map_source (hsub y.property)) hy
  rw [c.right_inv (hsub x.property)] at hfx
  rw [c.right_inv (hsub y.property)] at hfy
  have he := costaBoundaryArclength_chart_coefficient_constant_Icc hHM ε hε hερ c hc hu a b hsub x y
  have hs := costaBoundaryArclength_chart_coefficient_abs_one hHM ε hε hερ c hc hu
    (c.symm y) (c.symm.map_source (hsub y.property))
  rw [hfx, hfy, he, ← sub_mul, abs_mul, hs, mul_one]

set_option maxHeartbeats 1600000 in
lemma costaBoundaryArclength_Holder_on_closed_core
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let := costaBoundaryFlatRiemannianBundle hHM ε hε (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ {ι : Type u} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) (α : ℝ≥0)
      (c : ι → OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ)
      (_hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε))
      (_hsub : ∀ i, Icc (-r i) (r i) ⊆ (c i).target)
      (_hcover : ∀ p, ∃ i, p ∈ boundaryChartOpenCore (c i) (r i))
      (_hunit : ∀ i, ∀ t ∈ (c i).target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (c i).symm t 1‖ = 1)
      (u : chartHolderBoundaryGraph r hr α c) (i : ι),
      let f := chartHolderBoundaryToContinuous r hr α c u
      let H := fun t : Icc (-r i) (r i) =>
        costaBoundaryArclengthDerivative hHM ε hε hερ f ((c i).symm t)
      let D := compactHolderToContinuous α
        (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))
      MemHolder α H ∧ nnHolderNorm α H = nnHolderNorm α D := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ {ι : Type u} [Fintype ι] r hr α c hc hsub hcover hunit u i, _
  intro ι _ r hr α c hc hsub hcover hunit u i
  let f := chartHolderBoundaryToContinuous r hr α c u
  let H := fun t : Icc (-r i) (r i) =>
    costaBoundaryArclengthDerivative hHM ε hε hερ f ((c i).symm t)
  let D := compactHolderToContinuous α
    (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i))
  have hf : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f :=
    chartHolderBoundary_mdifferentiable r hr α c hc hcover u
  have hpair : ∀ x y, dist (H x) (H y) = dist (D x) (D y) := by
    intro x y
    have he := costaBoundaryArclength_increment_eq_coordinate_Icc hHM ε hε hερ
      (c i) (hc i) (hunit i) (-r i) (r i) (hsub i) f x y (hf _) (hf _)
    rw [chartHolderBoundary_derivative_closed_coordinate r hr α c hc hsub hcover u i x,
      chartHolderBoundary_derivative_closed_coordinate r hr α c hc hsub hcover u i y] at he
    simpa only [Real.dist_eq] using he
  exact memHolder_and_norm_eq_of_pair_dist_eq α H D hpair
    (compactHolderSpace_memHolder α (intervalHolderC1Derivative (-r i) (r i) (by linarith [hr i]) α (u.val.2 i)))

lemma costaBoundaryArclength_memHolder_iff_coordinate_Icc
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryNormalRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε
      (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    let := costaBoundaryFlatRiemannianBundle hHM ε hε (hερ.trans_le (costaBoundaryNormalRadius_le hHM))
    ∀ (c : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) →
      (∀ t ∈ c.target, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c.symm t 1‖ = 1) →
      ∀ (a b : ℝ), Icc a b ⊆ c.target → ∀ (α : ℝ≥0) (f : CostaPhysicalHoleBoundary ε → ℝ),
        (∀ t : Icc a b, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f (c.symm t)) →
        (MemHolder α (fun t : Icc a b => costaBoundaryArclengthDerivative hHM ε hε hερ f (c.symm t)) ↔
          MemHolder α (fun t : Icc a b => deriv (f ∘ c.symm) t)) := by
  let hεatlas := hερ.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hεatlas
  change ∀ c, _ → _ → ∀ a b, _ → ∀ α f, _ → _
  intro c hc hu a b hsub α f hf
  let H := fun t : Icc a b => costaBoundaryArclengthDerivative hHM ε hε hερ f (c.symm t)
  let D := fun t : Icc a b => deriv (f ∘ c.symm) t
  have hpair : ∀ x y, dist (H x) (H y) = dist (D x) (D y) := by
    intro x y
    simpa only [Real.dist_eq] using
      costaBoundaryArclength_increment_eq_coordinate_Icc hHM ε hε hερ c hc hu a b hsub f x y (hf x) (hf y)
  constructor
  · intro hH
    exact (memHolder_and_norm_eq_of_pair_dist_eq α D H (fun x y => (hpair x y).symm) hH).1
  · intro hD
    exact (memHolder_and_norm_eq_of_pair_dist_eq α H D hpair hD).1

end SteklovLean.Costa

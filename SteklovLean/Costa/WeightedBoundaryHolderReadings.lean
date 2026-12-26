module

public import SteklovLean.Costa.BoundaryC1HolderRegularity
public import SteklovLean.Costa.SmoothConormalScale
public import SteklovLean.Costa.WeightedBoundaryGradientRegularity

@[expose] public section

/-! Actual boundary Holder readings of the full weighted Hessian and of smooth
geometric fields, for the inherited quotient metric. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
namespace SteklovLean.Costa
open Manifold
open scoped Topology ContDiff Manifold NNReal

local instance boundaryHessianCovectorNormedAddCommGroup : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := inferInstance
local instance boundaryHessianCovectorNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := inferInstance
local instance boundaryHessianTensorNormedAddCommGroup : NormedAddCommGroup (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := inferInstance
local instance boundaryHessianTensorNormedSpace : NormedSpace ℝ (ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := inferInstance

lemma costaPhysicalBoundaryToHole_isometry (ε : ℝ) : Isometry (costaPhysicalBoundaryToHole ε) := by
  intro p q
  rfl

def costaWeightedSourceBoundaryHessian
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    C(CostaPhysicalHoleBoundary ε, ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) :=
  ⟨fun q => scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 (costaPhysicalBoundaryToHole ε q),
    (scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2).continuous.comp
      (costaPhysicalBoundaryToHole_continuous ε)⟩

set_option backward.isDefEq.respectTransparency false in
lemma costaWeightedSourceBoundaryHessian_memHolder
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    MemHolder α (costaWeightedSourceBoundaryHessian hHM ε hε α u) := by
  have hH := compactHolderSpace_memHolder α
    (scaledLocalHolderIso α (costaPhysicalHoleWeight hHM ε)
      (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2)
  rw [scaledLocalHolderIso_reading] at hH
  have hi := (costaPhysicalBoundaryToHole_isometry ε).lipschitzWith.holderWith.memHolder
  have he := hi.comp hH
  rw [mul_one] at he
  exact he

lemma costaBoundary_geometric_fields_memHolder
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (β : ℝ≥0) (hβ : β ≤ 1) :
    let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
    MemHolder β (costaBoundaryFlatOutwardNormal ε) ∧
      MemHolder β (fun q => complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q)) ∧
      MemHolder β (costaBoundaryConormalScale hHM ε hεatlas) := by
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  have hN := contMDiff_costaBoundaryFlatOutwardNormal hHM ε hε hεnormal
  have hT := contMDiff_costaBoundaryCanonicalFlatTangent hHM ε hε hεnormal
  have hm := contMDiff_costaBoundaryConormalScale hHM ε hε hεatlas
  refine ⟨?_, ?_, ?_⟩
  · exact costaBoundary_C1_memHolder hHM ε hε hεatlas
      ⟨_, hN.continuous⟩ β hβ (hN.of_le (by simp))
  · exact costaBoundary_C1_memHolder hHM ε hε hεatlas
      ⟨_, hT.continuous⟩ β hβ (hT.of_le (by simp))
  · exact costaBoundary_C1_memHolder hHM ε hε hεatlas
      ⟨_, hm.continuous⟩ β hβ (hm.of_le (by simp))

lemma costa_exists_weighted_boundary_gradient_Holder_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε < ρ →
      ∀ (α β : ℝ≥0), β ≤ 1 → ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
        MemHolder β (costaWeightedSourceBoundaryGradient hHM ε hε α u) := by
  obtain ⟨ρ, hρ, hρle, hgrad⟩ := costa_exists_weighted_boundary_gradient_C1_radius hHM
  refine ⟨ρ, hρ, ?_⟩
  intro ε hε hερ α β hβ u
  let hεatlas := hερ.trans_le hρle
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  exact costaBoundary_C1_memHolder hHM ε hε hεatlas
    (costaWeightedSourceBoundaryGradient hHM ε hε α u) β hβ (hgrad ε hε hερ α u)


end SteklovLean.Costa

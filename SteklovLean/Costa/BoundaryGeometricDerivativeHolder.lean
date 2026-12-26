module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Costa.BoundaryC1HolderRegularity
public import SteklovLean.Costa.CanonicalArclengthDerivative
public import SteklovLean.Costa.SmoothConormalScale

@[expose] public section

/-! Holder regularity of the genuine canonical derivatives of the outward
normal and induced conormal scale, without assuming these derivatives smooth. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace SteklovLean.Costa
open Filter Set Manifold Bundle
open scoped Topology ContDiff Manifold Bundle NNReal

section Generic
variable {M F : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]
  [IsManifold 𝓘(ℝ, ℝ) ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma vectorDifferential_apply_trivialization
    (f : M → F) (p₀ p : M) (v : TangentSpace 𝓘(ℝ, ℝ) p)
    (hp : p ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀).baseSet) :
    inTangentCoordinates 𝓘(ℝ, ℝ) 𝓘(ℝ, F) id f
      (fun p => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) f p) p₀ p
        ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀) ⟨p, v⟩).2 = mvfderiv 𝓘(ℝ, ℝ) f p v := by
  change (trivializationAt F (TangentSpace 𝓘(ℝ, F)) (f p₀)).continuousLinearMapAt ℝ (f p)
    ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) f p)
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀).symmL ℝ p
        ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀) ⟨p, v⟩).2)) = _
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp v,
    Bundle.Trivialization.symmL_continuousLinearMapAt _ hp v]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (by exact mem_univ _) _]
  rw [trivializationAt_model_space_apply]
  rfl

lemma contMDiffAt_vectorFieldDerivative
    (V : (p : M) → TangentSpace 𝓘(ℝ, ℝ) p) (f : M → F) (q : M)
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p => TotalSpace.mk' ℝ p (V p)) q)
    (hf : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 2 f q) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 (fun p => mvfderiv 𝓘(ℝ, ℝ) f p (V p)) q := by
  have hD : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ →L[ℝ] F) 1
      (inTangentCoordinates 𝓘(ℝ, ℝ) 𝓘(ℝ, F) id f
        (fun p => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) f p) q) q := hf.mfderiv_const (by norm_num)
  have hcoord := (Bundle.contMDiffAt_section q).mp hV
  have heval := hD.clm_apply (hcoord.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp))
  apply heval.congr_of_eventuallyEq
  filter_upwards [(trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) q).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' q)] with p hp
  exact (vectorDifferential_apply_trivialization f q p (V p) hp).symm

lemma contMDiff_vectorFieldDerivative
    (V : (p : M) → TangentSpace 𝓘(ℝ, ℝ) p) (f : M → F)
    (hV : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p => TotalSpace.mk' ℝ p (V p)))
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 2 f) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 (fun p => mvfderiv 𝓘(ℝ, ℝ) f p (V p)) :=
  fun q => contMDiffAt_vectorFieldDerivative V f q (hV q) (hf q)

end Generic

def costaBoundaryNormalArclengthVariation
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) : CostaPhysicalHoleBoundary ε → ℂ := by
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  exact fun q => mvfderiv 𝓘(ℝ, ℝ) (costaBoundaryFlatOutwardNormal ε) q
    (costaBoundaryCanonicalTangent hHM ε hε hεnormal q)

def costaBoundaryScaleArclengthVariation
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) : CostaPhysicalHoleBoundary ε → ℝ := by
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  exact costaBoundaryArclengthDerivative hHM ε hε hεnormal (costaBoundaryConormalScale hHM ε hεatlas)

lemma contMDiff_costaBoundary_geometric_arclength_variations
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) :
    let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (costaBoundaryNormalArclengthVariation hHM ε hε hεnormal) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (costaBoundaryScaleArclengthVariation hHM ε hε hεnormal) := by
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  have hT := contMDiff_costaBoundaryCanonicalTangent hHM ε hε hεnormal
  have hN := contMDiff_costaBoundaryFlatOutwardNormal hHM ε hε hεnormal
  have hm := contMDiff_costaBoundaryConormalScale hHM ε hε hεatlas
  exact ⟨contMDiff_vectorFieldDerivative _ _ hT (hN.of_le (by simp)),
    contMDiff_vectorFieldDerivative _ _ hT (hm.of_le (by simp))⟩

lemma costaBoundary_geometric_arclength_variations_memHolder
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0) (hα : α ≤ 1) :
    MemHolder α (costaBoundaryNormalArclengthVariation hHM ε hε hεnormal) ∧
      MemHolder α (costaBoundaryScaleArclengthVariation hHM ε hε hεnormal) := by
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  have hreg := contMDiff_costaBoundary_geometric_arclength_variations hHM ε hε hεnormal
  exact ⟨costaBoundary_C1_memHolder hHM ε hε hεatlas ⟨_, hreg.1.continuous⟩ α hα hreg.1,
    costaBoundary_C1_memHolder hHM ε hε hεatlas ⟨_, hreg.2.continuous⟩ α hα hreg.2⟩

end SteklovLean.Costa

module

public import SteklovLean.Costa.CompactHolderLaplacian
public import SteklovLean.Costa.PrincipalHessianHolder

@[expose] public section

/-! The actual Holder Poisson solution in the full derivative-graph C2alpha source. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology Classical NNReal

set_option backward.isDefEq.respectTransparency false

local instance costaPoissonHolderSourceNormedGroup (α : ℝ≥0) : NormedAddCommGroup (CostaCompactHolderSource α) := by
  exact AddSubgroupClass.normedAddCommGroup (CostaCompactHolderSource α)

local instance costaPoissonHolderTargetNormedGroup (α : ℝ≥0) : NormedAddCommGroup (CostaCompactHolderTarget α) := by
  exact AddSubgroupClass.normedAddCommGroup (CostaCompactHolderTarget α)

local instance costaPoissonHolderSourceNormedSpace (α : ℝ≥0) : NormedSpace ℝ (CostaCompactHolderSource α) := by
  exact Submodule.normedSpace (𝕜 := ℝ) (R := ℝ)
    (E := CompactHolderTwoJet (X := CostaParameterTorus) (E := ℂ) (F := ℝ) α)
    (compactHolderC2Graph (F := ℝ) α costaTorusProjection)

def costaCompactHolderSourceOfCover (α : ℝ≥0) (g : C(CostaParameterTorus, ℝ))
    (hg : ContDiff ℝ 2 (g ∘ costaTorusProjection))
    (hH : MemHolder α (costaTorusCoverSecondDerivative g hg)) : CostaCompactHolderSource α :=
  compactHolderC2OfDerivatives α costaTorusProjection g
    (costaTorusCoverDerivative g (hg.of_le (by norm_num))) (costaTorusCoverSecondDerivative g hg) hH
    (fun z ↦ by
      change HasFDerivAt (g ∘ costaTorusProjection) _ z
      rw [costaTorusCoverDerivative_lift]
      exact (hg.differentiable (by norm_num) z).hasFDerivAt)
    (fun z ↦ by
      change HasFDerivAt (costaTorusCoverDerivative g (hg.of_le (by norm_num)) ∘ costaTorusProjection) _ z
      rw [costaTorusCoverSecondDerivative, costaTorusCoverDerivative_lift]
      exact ((costaTorusCoverDerivative_cover_C1 g hg).differentiable one_ne_zero z).hasFDerivAt)


def costaHolderPoissonSource (f : C(CostaParameterTorus, ℝ)) (α C : ℝ≥0)
    (hα : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) : CostaCompactHolderSource α :=
  costaCompactHolderSourceOfCover α (costaRealGreenConvolution f)
    (costaRealGreenConvolution_cover_C2 f α C hα hf)
    (costaRealGreenConvolution_intrinsic_hessian_holderWith f α C hα hα1 hf).memHolder


lemma costaHolderPoissonSource_toHaarL2 (f : C(CostaParameterTorus, ℝ)) (α C : ℝ≥0)
    (hα : 0 < α) (hα1 : α < 1) (hf : HolderWith C α f) :
    costaHolderSourceToHaarL2 α (costaHolderPoissonSource f α C hα hα1 hf) =
      costaMeanZeroPoissonInverse (costaContinuousToHaarL2 f) :=
  costaRealGreenConvolution_toHaarL2 f

def costaHolderPoissonSourceForTarget (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (f : CostaCompactHolderTarget α) : CostaCompactHolderSource α :=
  costaHolderPoissonSource (costaHolderTargetToContinuous α f) α ‖f.val.2‖₊ hα hα1
    (compactHolderSpace_holderWith α f)

lemma costaHolderPoissonSourceForTarget_toHaarL2 (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (f : CostaCompactHolderTarget α) :
    costaHolderSourceToHaarL2 α (costaHolderPoissonSourceForTarget α hα hα1 f) =
      costaMeanZeroPoissonInverse (costaHolderTargetToHaarL2 α f) :=
  costaHolderPoissonSource_toHaarL2 _ _ _ _ _ _

def costaHolderPoissonSourceLinear (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) :
    CostaCompactHolderTarget α →ₗ[ℝ] CostaCompactHolderSource α where
  toFun := costaHolderPoissonSourceForTarget α hα hα1
  map_add' f g := by
    apply costaHolderSourceToHaarL2_injective α
    simp only [map_add, costaHolderPoissonSourceForTarget_toHaarL2]
  map_smul' c f := by
    apply costaHolderSourceToHaarL2_injective α
    simp only [map_smul, costaHolderPoissonSourceForTarget_toHaarL2, RingHom.id_apply]

lemma costaHolderPoissonSourceLinear_toHaarL2 (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (f : CostaCompactHolderTarget α) :
    costaHolderSourceToHaarL2 α (costaHolderPoissonSourceLinear α hα hα1 f) =
      costaMeanZeroPoissonInverse (costaHolderTargetToHaarL2 α f) :=
  costaHolderPoissonSourceForTarget_toHaarL2 α hα hα1 f

lemma costaHolderPoissonSourceLinear_graph_closed (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) :
    IsClosed ((costaHolderPoissonSourceLinear α hα hα1).graph :
      Set (CostaCompactHolderTarget α × CostaCompactHolderSource α)) := by
  have he : ((costaHolderPoissonSourceLinear α hα hα1).graph :
      Set (CostaCompactHolderTarget α × CostaCompactHolderSource α)) =
      {p | costaHolderSourceToHaarL2 α p.2 = costaMeanZeroPoissonInverse (costaHolderTargetToHaarL2 α p.1)} := by
    ext p
    change p.2 = costaHolderPoissonSourceLinear α hα hα1 p.1 ↔
      costaHolderSourceToHaarL2 α p.2 = costaMeanZeroPoissonInverse (costaHolderTargetToHaarL2 α p.1)
    constructor
    · intro h
      simpa only [costaHolderPoissonSourceLinear_toHaarL2] using congrArg (costaHolderSourceToHaarL2 α) h
    · intro h
      apply costaHolderSourceToHaarL2_injective α
      exact h.trans (costaHolderPoissonSourceLinear_toHaarL2 α hα hα1 p.1).symm
  rw [he]
  exact isClosed_eq ((costaHolderSourceToHaarL2 α).continuous.comp continuous_snd)
    ((costaMeanZeroPoissonInverse.comp (costaHolderTargetToHaarL2 α)).continuous.comp continuous_fst)

def costaHolderPoissonInverse (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) :
    CostaCompactHolderTarget α →L[ℝ] CostaCompactHolderSource α where
  toLinearMap := costaHolderPoissonSourceLinear α hα hα1
  cont := by
    exact LinearMap.continuous_of_isClosed_graph (𝕜 := ℝ)
      (E := CostaCompactHolderTarget α) (F := CostaCompactHolderSource α)
      (costaHolderPoissonSourceLinear α hα hα1)
      (costaHolderPoissonSourceLinear_graph_closed α hα hα1)

lemma costaHolderPoissonInverse_toHaarL2 (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (f : CostaCompactHolderTarget α) :
    costaHolderSourceToHaarL2 α (costaHolderPoissonInverse α hα hα1 f) =
      costaMeanZeroPoissonInverse (costaHolderTargetToHaarL2 α f) :=
  costaHolderPoissonSourceLinear_toHaarL2 α hα hα1 f

lemma costaHolderPoissonInverse_toContinuous (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (f : CostaCompactHolderTarget α) :
    costaHolderSourceToContinuous α (costaHolderPoissonInverse α hα hα1 f) =
      costaRealGreenConvolution (costaHolderTargetToContinuous α f) := rfl


lemma costaHolderPoissonInverse_mean_zero (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (f : CostaCompactHolderTarget α) :
    ∫ q, costaHolderSourceToContinuous α (costaHolderPoissonInverse α hα hα1 f) q
      ∂costaTorusHaarProbability = 0 := by
  rw [costaHolderPoissonInverse_toContinuous]
  exact costaRealGreenConvolution_mean_zero _

lemma costaHolderPoissonInverse_laplacian_HaarL2 (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (f : CostaCompactHolderTarget α) :
    costaHolderTargetToHaarL2 α (costaHolderLaplacian α (costaHolderPoissonInverse α hα hα1 f)) =
      costaHaarMeanZeroProjection (costaHolderTargetToHaarL2 α f) :=
  costaHaarLaplacianClosedRealization.mem_graph_snd_inj
    (costaHolderLaplacian_closed_graph α (costaHolderPoissonInverse α hα hα1 f))
    (costaMeanZeroPoissonInverse_closed_graph (costaHolderTargetToHaarL2 α f))
    (costaHolderPoissonInverse_toHaarL2 α hα hα1 f)

lemma costaHolderPoissonInverse_solves (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (f : CostaCompactHolderTarget α)
    (hf : ∫ q, costaHolderTargetToContinuous α f q ∂costaTorusHaarProbability = 0) :
    costaHolderLaplacian α (costaHolderPoissonInverse α hα hα1 f) = f := by
  apply costaHolderTargetToHaarL2_injective α
  rw [costaHolderPoissonInverse_laplacian_HaarL2]
  apply costaHaarMeanZeroProjection_fixed
  exact (costaHaarMean_continuous_integral (costaHolderTargetToContinuous α f)).trans hf

end SteklovLean.Costa

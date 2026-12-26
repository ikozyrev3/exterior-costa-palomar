module

public import SteklovLean.Costa.RealBoundaryNormalForm

@[expose] public section

/-! Smoothness of the actual boundary inclusion in the existing Costa torus
and its genuine Euclidean readout. Immersion is a separate property. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold Topology
open scoped Topology ContDiff Manifold

lemma contMDiff_costaPhysicalBoundary_inclusion
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus)
  intro q
  let e := costaPhysicalBoundaryChart hHM ε hε hερ q
  have hqsource : q ∈ e.source := (costaBoundaryFrame_properties hHM ε hε hερ q).1
  have hinvOn : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      (fun t => (e.symm t).val) e.target :=
    costaBoundaryLineChart_inverse_contMDiffOn ε (costaBoundaryAmbientFrame hHM ε hε hερ q) q
      (costaBoundaryFrameSide hHM ε hε hερ q)
      (costaBoundaryFrame_properties hHM ε hε hερ q).2.2.2
  have hinv := hinvOn.contMDiffAt (e.open_target.mem_nhds (e.map_source hqsource))
  have heC : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ e q :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hqsource
  have hc := hinv.comp q heC
  apply hc.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hqsource] with p hp
  exact (congrArg Subtype.val (e.left_inv hp)).symm

lemma costaPhysicalBoundary_mem_regular
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    q.val ∈ costaRegularTorusDomain :=
  costaPhysicalHoleDomain_frontier_subset_regular hHM ε
    ((hερ.trans_le (costaBoundaryAtlasRadius_le hHM)).trans_le
      (costaPhysicalHoleFrontierRadius_le hHM)) q.property

def costaPhysicalBoundaryToRegular
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    costaRegularTorusOpen := ⟨q.val, costaPhysicalBoundary_mem_regular hHM ε hερ q⟩

lemma contMDiff_costaPhysicalBoundaryToRegular
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (costaPhysicalBoundaryToRegular hHM ε hερ) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  apply (ContMDiff.subtypeVal_comp_iff costaRegularTorusOpen _).mp
  exact contMDiff_costaPhysicalBoundary_inclusion hHM ε hε hερ


lemma costaPhysicalBoundary_inclusion_mfderiv_injective
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∀ q : CostaPhysicalHoleBoundary ε, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
        (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) q) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  change ∀ q : CostaPhysicalHoleBoundary ε, Function.Injective
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) q)
  intro q
  let e := costaPhysicalBoundaryChart hHM ε hε hερ q
  let d := costaBoundaryAmbientFrame hHM ε hε hερ q
  let g : CostaParameterTorus → ℝ := fun p => (d p).2
  have hsource : q ∈ e.source := (costaBoundaryFrame_properties hHM ε hε hερ q).1
  have hdC : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d q.val :=
    (costaBoundaryFrame_properties hHM ε hε hερ q).2.2.1.contMDiffAt
      (d.open_source.mem_nhds hsource)
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contDiff_snd.contMDiff
  have hg := (hsnd.contMDiffAt.comp q.val hdC).mdifferentiableAt (by simp)
  have hi := (contMDiff_costaPhysicalBoundary_inclusion hHM ε hε hερ q).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e q =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g q.val).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) q) :=
    mfderiv_comp q hg hi
  have heinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e q) :=
    (mdifferentiable_chart (I := 𝓘(ℝ, ℝ)) q).mfderiv_injective hsource
  intro v w hvw
  apply heinj
  rw [hcomp]
  exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g q.val) hvw


end SteklovLean.Costa

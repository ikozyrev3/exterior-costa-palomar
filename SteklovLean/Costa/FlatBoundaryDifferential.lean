module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.BoundaryInclusion

@[expose] public section

/-! Canonical flat tangent readings on the actual Costa boundary. The
covering projection has identity differential in the verified torus atlas. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold Bornology
open scoped Topology ContDiff Manifold

lemma hasMFDerivAt_costaTorusProjection_id (z : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) costaTorusProjection z
      (ContinuousLinearMap.id ℝ ℂ) := by
  obtain ⟨l, hl⟩ := costa_torus_inverse_local_translation
    (Quotient.out (costaTorusProjection z)) z (mem_costaTorusChart_source (costaTorusProjection z))
  have hd : HasFDerivAt (fun w : ℂ => w + (l : ℂ)) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).add_const _
  have hread := hd.congr_of_eventuallyEq hl
  refine ⟨isCoveringMap_costaTorusProjection.continuous.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, mfld_simps, chartAt_self_eq]
  exact hread.hasFDerivWithinAt

lemma mfderiv_costaTorusProjection_id (z : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) costaTorusProjection z = ContinuousLinearMap.id ℝ ℂ :=
  (hasMFDerivAt_costaTorusProjection_id z).mfderiv


def costaBoundaryFlatDifferential
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    (q : CostaPhysicalHoleBoundary ε) → TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] ℂ := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  change (q : CostaPhysicalHoleBoundary ε) → TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] ℂ
  intro q
  exact (SteklovLean.ImmersionPullbackMetric.tangentModelEquiv (I := 𝓘(ℝ, ℂ)) q.val).toContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) q)

lemma costaBoundaryFlatDifferential_injective
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    Function.Injective (costaBoundaryFlatDifferential hHM ε hε hερ q) := by
  exact (SteklovLean.ImmersionPullbackMetric.tangentModelEquiv (I := 𝓘(ℝ, ℂ)) q.val).injective.comp
    (costaPhysicalBoundary_inclusion_mfderiv_injective hHM ε hε hερ q)

lemma costaBoundaryFlatDifferential_eq_lift
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∀ (q : CostaPhysicalHoleBoundary ε) (L : CostaPhysicalHoleBoundary ε → ℂ),
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L q →
      (∀ᶠ p in 𝓝 q, costaTorusProjection (L p) = p.val) →
      costaBoundaryFlatDifferential hHM ε hε hερ q = mvfderiv 𝓘(ℝ, ℝ) L q := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  change ∀ q L, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L q → _ → _
  intro q L hL hproj
  have he : (costaTorusProjection ∘ L) =ᶠ[𝓝 q]
      (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) := hproj
  have hd := he.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ))
  rw [mfderiv_comp q ((contMDiff_costaTorusProjection _).mdifferentiableAt (by simp))
    (hL.mdifferentiableAt (by simp)), mfderiv_costaTorusProjection_id] at hd
  apply ContinuousLinearMap.ext
  intro v
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
    (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) q v = _
  have hdv := congrArg (fun A => A v) hd
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) L q v =
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (Subtype.val : CostaPhysicalHoleBoundary ε → CostaParameterTorus) q v at hdv
  exact hdv.symm

def costaBoundaryFlatInner
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    (q : CostaPhysicalHoleBoundary ε) →
      TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] ℝ := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  change (q : CostaPhysicalHoleBoundary ε) →
    TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] ℝ
  intro q
  let T := SteklovLean.ImmersionPullbackMetric.tangentModelEquiv (I := 𝓘(ℝ, ℝ)) q
  let D : ℝ →L[ℝ] ℂ := (costaBoundaryFlatDifferential hHM ε hε hερ q).comp T.symm.toContinuousLinearMap
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    ContinuousLinearMap.bilinearComp (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) D D
  let innerArrow := T.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  exact (T.arrowCongr innerArrow).symm B

lemma costaBoundaryFlatInner_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∀ v w : TangentSpace 𝓘(ℝ, ℝ) q,
      costaBoundaryFlatInner hHM ε hε hερ q v w = inner ℝ
        (costaBoundaryFlatDifferential hHM ε hε hερ q v)
        (costaBoundaryFlatDifferential hHM ε hε hερ q w) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  change ∀ v w : TangentSpace 𝓘(ℝ, ℝ) q, _
  intro v w
  simp [costaBoundaryFlatInner]

lemma costaBoundaryFlatInner_symm
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∀ v w : TangentSpace 𝓘(ℝ, ℝ) q,
      costaBoundaryFlatInner hHM ε hε hερ q v w = costaBoundaryFlatInner hHM ε hε hερ q w v := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  change ∀ v w : TangentSpace 𝓘(ℝ, ℝ) q, _
  intro v w
  simp only [costaBoundaryFlatInner_apply, real_inner_comm]

lemma costaBoundaryFlatInner_pos
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∀ v : TangentSpace 𝓘(ℝ, ℝ) q, v ≠ 0 →
      0 < costaBoundaryFlatInner hHM ε hε hερ q v v := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  change ∀ v : TangentSpace 𝓘(ℝ, ℝ) q, v ≠ 0 → _
  intro v hv
  rw [costaBoundaryFlatInner_apply, real_inner_self_pos]
  intro hzero
  apply hv
  apply costaBoundaryFlatDifferential_injective hHM ε hε hερ q
  simpa only [map_zero] using hzero


lemma costaBoundaryFlatInner_eq_lift
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    ∀ L : CostaPhysicalHoleBoundary ε → ℂ,
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L q →
      (∀ᶠ p in 𝓝 q, costaTorusProjection (L p) = p.val) →
      ∀ v w : TangentSpace 𝓘(ℝ, ℝ) q,
        costaBoundaryFlatInner hHM ε hε hερ q v w =
          inner ℝ (mvfderiv 𝓘(ℝ, ℝ) L q v) (mvfderiv 𝓘(ℝ, ℝ) L q w) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  change ∀ L, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L q → _ → ∀ v w, _
  intro L hL hproj v w
  rw [costaBoundaryFlatInner_apply, costaBoundaryFlatDifferential_eq_lift hHM ε hε hερ q L hL hproj]

/-- Topology compatibility of the pointwise flat tangent norm, following
ImmersionPullbackMetric's finite-dimensional left-inverse argument. -/
lemma costaBoundaryFlatInner_isVonNBounded
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) (q : CostaPhysicalHoleBoundary ε) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    IsVonNBounded ℝ {v : TangentSpace 𝓘(ℝ, ℝ) q | costaBoundaryFlatInner hHM ε hε hερ q v v < 1} := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let D := costaBoundaryFlatDifferential hHM ε hε hερ q
  obtain ⟨Linv, hLinv⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (costaBoundaryFlatDifferential_injective hHM ε hε hερ q)
  let V : Set ℂ := {z | inner ℝ z z < 1}
  have hV : IsVonNBounded ℝ V := by
    rw [NormedSpace.isVonNBounded_iff']
    refine ⟨1, ?_⟩
    intro z hz
    change inner ℝ z z < 1 at hz
    rw [real_inner_self_eq_norm_sq] at hz
    nlinarith [norm_nonneg z]
  apply IsVonNBounded.subset _ (hV.image Linv)
  intro v hv
  refine ⟨D v, ?_, hLinv v⟩
  exact hv


end SteklovLean.Costa

module

public import SteklovLean.Costa.FlatBoundaryDifferential
public import SteklovLean.Costa.FlatTorusLocalMetric

@[expose] public section

/-! Smoothness of the actual flat boundary metric, proved locally using
complex lifts. The pullback tensor construction follows the verified
ImmersionPullbackMetric coordinate argument, without assuming immersion. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold Bundle
open scoped Topology ContDiff Manifold Bundle
open SteklovLean.ImmersionPullbackMetric

section PullbackTensor
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]
  [IsManifold 𝓘(ℝ, ℝ) ∞ M]

def curveComplexPullbackInner (L : M → ℂ) (p : M) :
    TangentSpace 𝓘(ℝ, ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) p →L[ℝ] ℝ :=
  let T := tangentModelEquiv (I := 𝓘(ℝ, ℝ)) p
  let D : ℝ →L[ℝ] ℂ := (mvfderiv 𝓘(ℝ, ℝ) L p).comp T.symm.toContinuousLinearMap
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.bilinearComp
    (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) D D
  let A := T.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  (T.arrowCongr A).symm B

omit [IsManifold 𝓘(ℝ, ℝ) ∞ M] in
lemma curveComplexPullbackInner_apply (L : M → ℂ) (p : M)
    (v w : TangentSpace 𝓘(ℝ, ℝ) p) :
    curveComplexPullbackInner L p v w = inner ℝ
      (mvfderiv 𝓘(ℝ, ℝ) L p v) (mvfderiv 𝓘(ℝ, ℝ) L p w) := by
  simp [curveComplexPullbackInner]

def curveComplexDifferentialInCoordinates (L : M → ℂ) (p₀ p : M) : ℝ →L[ℝ] ℂ :=
  inTangentCoordinates 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) id L
    (fun q => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) L q) p₀ p

def curveComplexInnerInCoordinates (L : M → ℂ) (p₀ p : M) : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (curveComplexDifferentialInCoordinates L p₀ p) (curveComplexDifferentialInCoordinates L p₀ p)

lemma curveComplexPullbackInner_trivialization (L : M → ℂ) (p₀ p : M)
    (hp : p ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀).baseSet) :
    (trivializationAt (ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      (fun q : M => TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] ℝ)
      p₀ ⟨p, curveComplexPullbackInner L p⟩).2 = curveComplexInnerInCoordinates L p₀ p := by
  have hpChart : p ∈ (chartAt ℝ p₀).source := by simpa [TangentSpace] using hp
  have hpInner : p ∈
      (trivializationAt (ℝ →L[ℝ] ℝ) (fun q : M => TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] ℝ) p₀).baseSet := by
    simp [hom_trivializationAt_baseSet, hpChart]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [hom_trivializationAt_apply]
  change ((ContinuousLinearMap.inCoordinates ℝ (TangentSpace 𝓘(ℝ, ℝ)) (ℝ →L[ℝ] ℝ)
    (fun q : M => TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] ℝ) p₀ p p₀ p (curveComplexPullbackInner L p)) v) w = _
  unfold ContinuousLinearMap.inCoordinates
  simp only [ContinuousLinearMap.comp_apply]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt (ℝ →L[ℝ] ℝ) (fun q : M => TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] ℝ) p₀) hpInner]
  rw [hom_trivializationAt_apply]
  simp [curveComplexInnerInCoordinates, curveComplexDifferentialInCoordinates,
    curveComplexPullbackInner, tangentModelEquiv, ContinuousLinearMap.inCoordinates,
    inTangentCoordinates, mvfderiv]
  rfl


omit [IsManifold 𝓘(ℝ, ℝ) ∞ M] in
lemma contDiff_complexPullbackOperator :
    ContDiff ℝ ∞ (fun D : ℝ →L[ℝ] ℂ =>
      ContinuousLinearMap.bilinearComp (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) D D) := by
  let normL : NormedAddCommGroup (ℝ →L[ℝ] ℂ) := ContinuousLinearMap.toNormedAddCommGroup
  let normB : NormedAddCommGroup (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (ℝ →L[ℝ] ℂ) := normL
  let : NormedAddCommGroup (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := normB
  let A := (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
  have hB : @IsBoundedBilinearMap ℝ
      (ℝ →L[ℝ] ℂ) (ℝ →L[ℝ] ℂ) (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) _
      normL.toSeminormedAddCommGroup
      (inferInstance : NormedSpace ℝ (ℝ →L[ℝ] ℂ)).toModule
      normL.toSeminormedAddCommGroup
      (inferInstance : NormedSpace ℝ (ℝ →L[ℝ] ℂ)).toModule
      normB.toSeminormedAddCommGroup
      (inferInstance : NormedSpace ℝ (ℝ →L[ℝ] ℝ →L[ℝ] ℝ)).toModule
      (fun P : (ℝ →L[ℝ] ℂ) × (ℝ →L[ℝ] ℂ) =>
        (ContinuousLinearMap.bilinearComp A P.1 P.2 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) := by
    refine { add_left := ?_, smul_left := ?_, add_right := ?_, smul_right := ?_, bound := ?_ }
    · intro L₁ L₂ K
      ext
      simp [A, ContinuousLinearMap.bilinearComp]
    · intro c L K
      ext
      simp [A, ContinuousLinearMap.bilinearComp]
    · intro L K₁ K₂
      ext
      simp [A, ContinuousLinearMap.bilinearComp]
    · intro c L K
      ext
      simp [A, ContinuousLinearMap.bilinearComp]
    · refine ⟨max ‖A‖ 1, by positivity, ?_⟩
      intro L K
      simp only [ContinuousLinearMap.bilinearComp, ContinuousLinearMap.opNorm_flip]
      calc
        ‖((A.comp L).flip).comp K‖ ≤ ‖(A.comp L).flip‖ * ‖K‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖A.comp L‖ * ‖K‖ := by rw [ContinuousLinearMap.opNorm_flip]
        _ ≤ (max ‖A‖ 1 * ‖L‖) * ‖K‖ := by
          gcongr
          exact (ContinuousLinearMap.opNorm_comp_le A L).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg L))
  exact hB.contDiff.comp₂ contDiff_id contDiff_id

lemma curveComplexPullbackInner_contMDiffAt (L : M → ℂ) (p₀ : M)
    (hL : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L p₀) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) ∞
      (fun p => TotalSpace.mk' (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) p (curveComplexPullbackInner L p)) p₀ := by
  rw [Bundle.contMDiffAt_section]
  have hD : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℂ) ∞
      (curveComplexDifferentialInCoordinates L p₀) p₀ :=
    hL.mfderiv_const (by simp)
  have hmetric : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ) ∞
      (curveComplexInnerInCoordinates L p₀) p₀ :=
    contDiff_complexPullbackOperator.comp_contMDiffAt hD
  apply hmetric.congr_of_eventuallyEq
  filter_upwards [(trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' p₀)] with p hp
  exact curveComplexPullbackInner_trivialization L p₀ p hp

end PullbackTensor


lemma contMDiff_costaBoundaryFlatInner
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) ∞
      (fun q => TotalSpace.mk' (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) q (costaBoundaryFlatInner hHM ε hε hερ q)) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  change ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) ∞ _
  intro q
  obtain ⟨U, hU, hq, L, hSmooth, hproj, _, _⟩ :=
    costaPhysicalBoundary_exists_smooth_isometric_lift hHM ε hε hερ q
  have hLC := hSmooth.contMDiffAt (hU.mem_nhds hq)
  have hTensor := curveComplexPullbackInner_contMDiffAt L q hLC
  apply hTensor.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hq] with p hp
  apply congrArg (fun B : TangentSpace 𝓘(ℝ, ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) p →L[ℝ] ℝ =>
    (TotalSpace.mk' (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) p B :
      TotalSpace (ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
        (fun r : CostaPhysicalHoleBoundary ε => TangentSpace 𝓘(ℝ, ℝ) r →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) r →L[ℝ] ℝ)))
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [curveComplexPullbackInner_apply]
  have hpgerm : ∀ᶠ r in 𝓝 p, costaTorusProjection (L r) = r.val := by
    filter_upwards [hU.mem_nhds hp] with r hr
    exact hproj r hr
  exact costaBoundaryFlatInner_eq_lift hHM ε hε hερ p L
    (hSmooth.contMDiffAt (hU.mem_nhds hp)) hpgerm v w

def costaBoundaryFlatSmoothRiemannianMetric
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ
      (fun q : CostaPhysicalHoleBoundary ε => TangentSpace 𝓘(ℝ, ℝ) q) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  exact { inner := costaBoundaryFlatInner hHM ε hε hερ
          symm := costaBoundaryFlatInner_symm hHM ε hε hερ
          pos := costaBoundaryFlatInner_pos hHM ε hε hερ
          isVonNBounded := costaBoundaryFlatInner_isVonNBounded hHM ε hε hερ
          contMDiff := contMDiff_costaBoundaryFlatInner hHM ε hε hερ }


@[instance_reducible]
def costaBoundaryFlatRiemannianBundle
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
    RiemannianBundle (fun q : CostaPhysicalHoleBoundary ε => TangentSpace 𝓘(ℝ, ℝ) q) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  exact ⟨(costaBoundaryFlatSmoothRiemannianMetric hHM ε hε hερ).toRiemannianMetric⟩

lemma costaBoundaryFlatContinuousRiemannianBundle
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
    let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
    IsContinuousRiemannianBundle ℝ (fun q : CostaPhysicalHoleBoundary ε => TangentSpace 𝓘(ℝ, ℝ) q) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hερ
  let := costaBoundaryFlatRiemannianBundle hHM ε hε hερ
  let g := costaBoundaryFlatSmoothRiemannianMetric hHM ε hε hερ
  exact ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩


end SteklovLean.Costa

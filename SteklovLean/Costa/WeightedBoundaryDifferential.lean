module

public import SteklovLean.Costa.CanonicalArclengthDerivative
public import SteklovLean.Costa.WeightedBoundaryGradientRegularity

@[expose] public section

/-! Exact intrinsic differential of the full weighted source's true boundary
value restriction, read by its flat covector and the actual inclusion tangent. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace SteklovLean.Costa
open Filter Set Manifold
open scoped Topology ContDiff Manifold NNReal

lemma costaBoundary_value_differential_of_closed_lift_coordinates
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (f : C(CostaPhysicalHoleCarrier ε, K)) (D : C(CostaPhysicalHoleCarrier ε, ℂ →L[ℝ] K))
    (hdiff : ∀ z : costaPhysicalHoleInteriorLift ε,
      HasFDerivAt (openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε) f) (D (costaPhysicalHoleInteriorReading ε z)) z.val)
    (q : CostaPhysicalHoleBoundary ε)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ)) (r : ℝ) (V : Set (ℝ × ℝ))
    (ψ : (ℝ × ℝ) → ℂ) (hr : 0 < r) (hqs : q.val ∈ d.source) (hcenter : d q.val = (ε, 0))
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source)
    (hside : ∀ p ∈ d.source, p ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d p).1 = ε)
    (hV : IsOpen V) (hSV : closure (costaBoundaryCoordinateBox ε r) ⊆ V)
    (hψ : ContDiffOn ℝ ∞ ψ V)
    (hproj : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hT : MapsTo ψ (closure (costaBoundaryCoordinateBox ε r)) (costaPhysicalHoleClosedLift ε))
    (hU : MapsTo ψ (costaBoundaryCoordinateBox ε r) (costaPhysicalHoleInteriorLift ε)) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    mvfderiv 𝓘(ℝ, ℝ) (fun p => f (costaPhysicalBoundaryToHole ε p)) q =
      (D (costaPhysicalBoundaryToHole ε q)).comp (costaBoundaryFlatDifferential hHM ε hε hεatlas q) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change mvfderiv 𝓘(ℝ, ℝ) (fun p => f (costaPhysicalBoundaryToHole ε p)) q = _
  let g : CostaPhysicalHoleBoundary ε → ℝ × ℝ := fun p => d p.val
  have hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g q :=
    (hd.contMDiffAt (d.open_source.mem_nhds hqs)).comp q
      (contMDiff_costaPhysicalBoundary_inclusion hHM ε hε hεatlas q)
  let W : Set (CostaPhysicalHoleBoundary ε) :=
    {p | p.val ∈ d.source ∧ (g p).2 ∈ Ioo (-r) r}
  have hsrc : ∀ᶠ p : CostaPhysicalHoleBoundary ε in 𝓝 q, p.val ∈ d.source :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hqs)
  have hsmall : ∀ᶠ p : CostaPhysicalHoleBoundary ε in 𝓝 q, (g p).2 ∈ Ioo (-r) r := by
    apply hg.continuousAt.snd.preimage_mem_nhds
    apply isOpen_Ioo.mem_nhds
    change (d q.val).2 ∈ Ioo (-r) r
    rw [hcenter]
    exact ⟨by simpa using hr, hr⟩
  have hW : W ∈ 𝓝 q := hsrc.and hsmall
  have hmaps : MapsTo g W (closure (costaBoundaryCoordinateBox ε r)) := by
    intro p hp
    rw [costaBoundaryCoordinateBox_closure ε r hr]
    have hfirst := (hside p.val hp.1).mp p.property
    exact ⟨⟨hfirst.ge, by rw [hfirst]; linarith⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have hqg : g q ∈ closure (costaBoundaryCoordinateBox ε r) := by
    change d q.val ∈ _
    rw [hcenter]
    exact costaBoundaryCoordinateBox_center_mem_closure ε r hr
  let L : CostaPhysicalHoleBoundary ε → ℂ := ψ ∘ g
  have hp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ ψ (g q) :=
    (hψ.contDiffAt (hV.mem_nhds (hSV hqg))).contMDiffAt
  have hL : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ L q := hp.comp q hg
  have hLp : ∀ᶠ p in 𝓝 q, costaTorusProjection (L p) = p.val := by
    filter_upwards [hW] with p hpw
    exact (hproj (g p) (hSV (hmaps hpw))).trans (d.left_inv hpw.1)
  have hflat := costaBoundaryFlatDifferential_eq_lift hHM ε hε hεatlas q L hL hLp
  have hz := hT hqg
  have hpoint : costaPhysicalHoleClosedReading ε ⟨ψ (g q), hz⟩ = costaPhysicalBoundaryToHole ε q := by
    apply Subtype.ext
    have hq : q ∈ {p | costaTorusProjection (L p) = p.val} := mem_of_mem_nhds hLp
    exact hq
  have hF := hasFDerivWithinAt_pullback_closure_of_lifted_derivative
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleInteriorLift_isOpen ε) (costaPhysicalHoleInteriorLift_subset_closed ε)
    (costaPhysicalHoleClosedReading ε) (costaPhysicalHoleClosedReading_continuous ε)
    f D hdiff _ V (costaBoundaryCoordinateBox_isOpen ε r) (costaBoundaryCoordinateBox_convex ε r)
    hV hSV ψ (hψ.of_le (by simp)) hT hU hqg
  have hcomp := (hF.hasMFDerivWithinAt.comp q
    ((hg.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt) hmaps).hasMFDerivAt hW
  have heq : (fun p => f (costaPhysicalBoundaryToHole ε p)) =ᶠ[𝓝 q]
      ((openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε) f ∘ ψ) ∘ g) := by
    filter_upwards [hW] with p hpw
    have hzp := hT (hmaps hpw)
    have hpointp : costaPhysicalHoleClosedReading ε ⟨ψ (g p), hzp⟩ = costaPhysicalBoundaryToHole ε p := by
      apply Subtype.ext
      exact (hproj (g p) (hSV (hmaps hpw))).trans (d.left_inv hpw.1)
    change f (costaPhysicalBoundaryToHole ε p) = openLiftReading _ _ f (ψ (g p))
    rw [show openLiftReading _ _ f (ψ (g p)) =
      f (costaPhysicalHoleClosedReading ε ⟨ψ (g p), hzp⟩) from openLiftReading_mem _ _ f ⟨ψ (g p), hzp⟩,
      hpointp]
  have hdf := (hcomp.congr_of_eventuallyEq heq).mfderiv
  have hDL := mfderiv_comp q (hp.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv (f := ψ) (x := g q)] at hDL
  rw [hflat]
  apply ContinuousLinearMap.ext
  intro v
  have hdfv := congrArg (fun A => (show K from A v)) hdf
  have hDLv := congrArg (fun A => (show ℂ from A v)) hDL
  change (mvfderiv 𝓘(ℝ, ℝ) (fun p => f (costaPhysicalBoundaryToHole ε p)) q) v = _
  change (mvfderiv 𝓘(ℝ, ℝ) (fun p => f (costaPhysicalBoundaryToHole ε p)) q) v =
    openLiftReading _ _ D (ψ (g q)) (fderiv ℝ ψ (g q) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) g q v)) at hdfv
  rw [show openLiftReading _ _ D (ψ (g q)) = D (costaPhysicalBoundaryToHole ε q) from
    (openLiftReading_mem _ _ D ⟨ψ (g q), hz⟩).trans (congrArg D hpoint)] at hdfv
  change (mvfderiv 𝓘(ℝ, ℝ) L q) v =
    fderiv ℝ ψ (g q) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) g q v) at hDLv
  exact hdfv.trans (congrArg (D (costaPhysicalBoundaryToHole ε q)) hDLv.symm)

lemma costa_exists_weighted_boundary_differential_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρle : ρ ≤ costaBoundaryNormalRadius hHM,
      ∀ (ε : ℝ) (hε : 0 < ε) (hερ : ε < ρ) (α : ℝ≥0)
        (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        let hεnormal := hερ.trans_le hρle
        let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
        let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
        ∀ q : CostaPhysicalHoleBoundary ε,
          mvfderiv 𝓘(ℝ, ℝ) (costaWeightedSourceBoundaryValue hHM ε hε α u) q =
            (costaWeightedSourceBoundaryGradient hHM ε hε α u q).comp
              (costaBoundaryFlatDifferential hHM ε hε hεatlas q) ∧
          costaBoundaryArclengthDerivative hHM ε hε hεnormal
            (costaWeightedSourceBoundaryValue hHM ε hε α u) q =
            costaWeightedSourceBoundaryGradient hHM ε hε α u q
              (complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q)) ∧
          |costaBoundaryArclengthDerivative hHM ε hε hεnormal
            (costaWeightedSourceBoundaryValue hHM ε hε α u) q| ≤ ‖u‖ := by
  obtain ⟨ρ₀, hρ₀, _, hcoords⟩ := costa_exists_weighted_source_closed_boundary_coordinates hHM
  let ρ := min (costaBoundaryNormalRadius hHM) ρ₀
  have hρ : 0 < ρ := lt_min (costaBoundaryNormalRadius_pos hHM) hρ₀
  have hρle : ρ ≤ costaBoundaryNormalRadius hHM := min_le_left _ _
  refine ⟨ρ, hρ, hρle, ?_⟩
  intro ε hε hερ α u
  let hεnormal := hερ.trans_le hρle
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ∀ q : CostaPhysicalHoleBoundary ε, _ ∧ _ ∧ _
  intro q
  obtain ⟨d, r, V, ψ, hr, hqs, hcenter, hd, hside, hV, hSV, hψ, hproj, hT, hU, _⟩ :=
    hcoords ε hε (hερ.trans_le (min_le_right _ _)) q.val q.property
  have hD : mvfderiv 𝓘(ℝ, ℝ) (costaWeightedSourceBoundaryValue hHM ε hε α u) q =
      (costaWeightedSourceBoundaryGradient hHM ε hε α u q).comp
        (costaBoundaryFlatDifferential hHM ε hε hεatlas q) := by
    apply costaBoundary_value_differential_of_closed_lift_coordinates hHM ε hε hεatlas
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
      u.val.2.1 _ q d r V ψ hr hqs hcenter hd hside hV hSV hψ hproj hT hU
    exact u.property.1
  have hcan : costaBoundaryArclengthDerivative hHM ε hε hεnormal
      (costaWeightedSourceBoundaryValue hHM ε hε α u) q =
      costaWeightedSourceBoundaryGradient hHM ε hε α u q
        (complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q)) := by
    change mvfderiv 𝓘(ℝ, ℝ) (costaWeightedSourceBoundaryValue hHM ε hε α u) q
      (costaBoundaryCanonicalTangent hHM ε hε hεnormal q) = _
    rw [hD]
    change costaWeightedSourceBoundaryGradient hHM ε hε α u q
      (costaBoundaryFlatDifferential hHM ε hε hεatlas q
        (costaBoundaryCanonicalTangent hHM ε hε hεnormal q)) = _
    rw [costaBoundaryCanonicalTangent_flat_image hHM ε hε hεnormal]
  refine ⟨hD, hcan, ?_⟩
  have hgrad : ‖u.val.2.1‖ ≤ ‖u‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hunit := complexCovectorUnitTangent_norm (costaBoundaryFlatLevelCovector ε q)
    (costaBoundaryFlatLevelCovector_ne_zero hHM ε hε hεnormal q)
  rw [hcan]
  change ‖u.val.2.1 (costaPhysicalBoundaryToHole ε q)
    (complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q))‖ ≤ ‖u‖
  calc
    _ ≤ ‖u.val.2.1 (costaPhysicalBoundaryToHole ε q)‖ *
        ‖complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q)‖ :=
      (u.val.2.1 (costaPhysicalBoundaryToHole ε q)).le_opNorm _
    _ = ‖u.val.2.1 (costaPhysicalBoundaryToHole ε q)‖ := by rw [hunit, mul_one]
    _ ≤ ‖u‖ := (u.val.2.1.norm_coe_le_norm _).trans hgrad

end SteklovLean.Costa

module

public import SteklovLean.Costa.ClosedCoordinateDerivativeReadings
public import SteklovLean.Costa.WeightedBoundaryValueRegularity

@[expose] public section

/-! Global intrinsic C1 regularity of the full weighted-source boundary covector. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
namespace SteklovLean.Costa
open Filter Set Manifold
open scoped Topology ContDiff Manifold NNReal

lemma contMDiffAt_boundary_of_closed_lift_coordinates
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM) (n : ℕ)
    (f : C(CostaPhysicalHoleCarrier ε, K)) (q : CostaPhysicalHoleBoundary ε)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ)) (r : ℝ) (V : Set (ℝ × ℝ))
    (ψ : (ℝ × ℝ) → ℂ) (hr : 0 < r) (hqs : q.val ∈ d.source) (hcenter : d q.val = (ε, 0))
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source)
    (hside : ∀ p ∈ d.source, p ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d p).1 = ε)
    (hSV : closure (costaBoundaryCoordinateBox ε r) ⊆ V)
    (hproj : ∀ y ∈ V, costaTorusProjection (ψ y) = d.symm y)
    (hT : MapsTo ψ (closure (costaBoundaryCoordinateBox ε r)) (costaPhysicalHoleClosedLift ε))
    (hFc : ContDiffOn ℝ n (openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) f ∘ ψ) (closure (costaBoundaryCoordinateBox ε r))) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, K) n (fun p => f (costaPhysicalBoundaryToHole ε p)) q := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, K) n (fun p => f (costaPhysicalBoundaryToHole ε p)) q
  let g : CostaPhysicalHoleBoundary ε → ℝ × ℝ := fun p => d p.val
  have hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) n g q :=
    ((hd.contMDiffAt (d.open_source.mem_nhds hqs)).of_le (by simp)).comp q
      ((contMDiff_costaPhysicalBoundary_inclusion hHM ε hε hεatlas).of_le (by simp) q)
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
  let J : (ℝ × ℝ) → K := openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε) f ∘ ψ
  have hqg : g q ∈ closure (costaBoundaryCoordinateBox ε r) := by
    change d q.val ∈ _
    rw [hcenter]
    exact costaBoundaryCoordinateBox_center_mem_closure ε r hr
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, K) n (J ∘ g) q :=
    (((hFc (g q) hqg).contMDiffWithinAt).comp q hg.contMDiffWithinAt hmaps).contMDiffAt hW
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hW] with p hp
  have hgp := hmaps hp
  have hψp := hT hgp
  change f (costaPhysicalBoundaryToHole ε p) =
    openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε) f (ψ (g p))
  rw [show openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε) f
      (ψ (g p)) = f (costaPhysicalHoleClosedReading ε ⟨ψ (g p), hψp⟩) from
    openLiftReading_mem _ _ _ ⟨ψ (g p), hψp⟩]
  congr 1
  apply Subtype.ext
  exact ((hproj (g p) (hSV hgp)).trans (d.left_inv hp.1)).symm

lemma costaPhysicalHoleWeightedSource_gradient_contDiffOn_coordinate_closure
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (S V : Set (ℝ × ℝ)) (hS : IsOpen S) (hconv : Convex ℝ S) (hne : S.Nonempty)
    (hV : IsOpen V) (hSV : closure S ⊆ V)
    (ψ : (ℝ × ℝ) → ℂ) (hψ : ContDiffOn ℝ 1 ψ V)
    (hψT : MapsTo ψ (closure S) (costaPhysicalHoleClosedLift ε))
    (hψU : MapsTo ψ S (costaPhysicalHoleInteriorLift ε)) :
    ContDiffOn ℝ 1 (openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) u.val.2.1 ∘ ψ) (closure S) := by
  let H := scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
    (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2
  have hp := hψ.continuousOn.mono hSV
  have hH : ContinuousOn (openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) H ∘ ψ) (closure S) :=
    (openLiftReading_continuousOn _ _ (costaPhysicalHoleClosedReading_continuous ε) H).comp hp hψT
  have hA : ContinuousOn (fderiv ℝ ψ) (closure S) :=
    ((hψ.fderiv_of_isOpen hV (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousOn).mono hSV
  have huniq : UniqueDiffOn ℝ (closure S) :=
    uniqueDiffOn_convex hconv.closure (hne.mono hS.subset_interior_closure)
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) huniq).mpr
  refine ⟨by norm_num, fun x => (openLiftReading (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleClosedReading ε) H (ψ x)).comp (fderiv ℝ ψ x),
    contDiffOn_zero.mpr (hH.clm_comp hA), ?_⟩
  intro x hx
  apply hasFDerivWithinAt_pullback_closure_of_lifted_derivative
    (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleClosedLift ε)
    (costaPhysicalHoleInteriorLift_isOpen ε) (costaPhysicalHoleInteriorLift_subset_closed ε)
    (costaPhysicalHoleClosedReading ε) (costaPhysicalHoleClosedReading_continuous ε)
    u.val.2.1 H _ S V hS hconv hV hSV ψ hψ hψT hψU hx
  exact u.property.2

def costaWeightedSourceBoundaryGradient
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) : C(CostaPhysicalHoleBoundary ε, ℂ →L[ℝ] ℝ) :=
  ⟨fun q => u.val.2.1 (costaPhysicalBoundaryToHole ε q),
    u.val.2.1.continuous.comp (costaPhysicalBoundaryToHole_continuous ε)⟩

lemma costa_exists_weighted_boundary_gradient_C1_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρle : ρ ≤ costaBoundaryAtlasRadius hHM,
      ∀ (ε : ℝ) (hε : 0 < ε) (hερ : ε < ρ) (α : ℝ≥0)
        (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
          costaPhysicalBoundaryChartedSpace hHM ε hε (hερ.trans_le hρle)
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1 (costaWeightedSourceBoundaryGradient hHM ε hε α u) := by
  obtain ⟨ρ₀, hρ₀, _, hcoords⟩ := costa_exists_weighted_source_closed_boundary_coordinates hHM
  let ρ := min (costaBoundaryAtlasRadius hHM) ρ₀
  have hρ : 0 < ρ := lt_min (costaBoundaryAtlasRadius_pos hHM) hρ₀
  have hρle : ρ ≤ costaBoundaryAtlasRadius hHM := min_le_left _ _
  refine ⟨ρ, hρ, hρle, ?_⟩
  intro ε hε hερ α u
  let hεatlas := hερ.trans_le hρle
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ∀ q : CostaPhysicalHoleBoundary ε,
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1 (costaWeightedSourceBoundaryGradient hHM ε hε α u) q
  intro q
  obtain ⟨d, r, V, ψ, hr, hqs, hcenter, hd, hside, hV, hSV, hψ, hproj, hT, hU, _⟩ :=
    hcoords ε hε (hερ.trans_le (min_le_right _ _)) q.val q.property
  exact contMDiffAt_boundary_of_closed_lift_coordinates hHM ε hε hεatlas 1 u.val.2.1 q
    d r V ψ hr hqs hcenter hd hside hSV hproj hT
    (costaPhysicalHoleWeightedSource_gradient_contDiffOn_coordinate_closure hHM ε hε α u _ V
      (costaBoundaryCoordinateBox_isOpen ε r) (costaBoundaryCoordinateBox_convex ε r)
      (costaBoundaryCoordinateBox_nonempty ε r hr) hV hSV ψ (hψ.of_le (by simp)) hT hU)

end SteklovLean.Costa

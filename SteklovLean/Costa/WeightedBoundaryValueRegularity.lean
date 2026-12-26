module

public import SteklovLean.Costa.BoundaryInclusion
public import SteklovLean.Costa.LiftedPhysicalBoundaryCollar

@[expose] public section

/-! The full weighted source has a genuine intrinsic C2 boundary value trace. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
namespace SteklovLean.Costa
open Filter Set Manifold
open scoped Topology ContDiff Manifold NNReal

def costaPhysicalBoundaryToHole (ε : ℝ) :
    CostaPhysicalHoleBoundary ε → CostaPhysicalHoleCarrier ε :=
  fun q => ⟨q.val, (costaPhysicalHoleDomain_isClosed ε).frontier_subset q.property⟩

lemma costaPhysicalBoundaryToHole_continuous (ε : ℝ) : Continuous (costaPhysicalBoundaryToHole ε) :=
  continuous_subtype_val.subtype_mk _

def costaWeightedSourceBoundaryValue
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) : C(CostaPhysicalHoleBoundary ε, ℝ) :=
  ⟨fun q => localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1
      (costaPhysicalBoundaryToHole ε q),
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1).continuous.comp
      (costaPhysicalBoundaryToHole_continuous ε)⟩

lemma costa_exists_weighted_boundary_value_C2_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρle : ρ ≤ costaBoundaryAtlasRadius hHM,
      ∀ (ε : ℝ) (hε : 0 < ε) (hερ : ε < ρ) (α : ℝ≥0)
        (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
          costaPhysicalBoundaryChartedSpace hHM ε hε (hερ.trans_le hρle)
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (costaWeightedSourceBoundaryValue hHM ε hε α u) := by
  obtain ⟨ρ₀, hρ₀, _, hcoords⟩ := costa_exists_weighted_source_closed_boundary_coordinates hHM
  let ρ := min (costaBoundaryAtlasRadius hHM) ρ₀
  have hρ : 0 < ρ := lt_min (costaBoundaryAtlasRadius_pos hHM) hρ₀
  have hρle : ρ ≤ costaBoundaryAtlasRadius hHM := min_le_left _ _
  refine ⟨ρ, hρ, hρle, ?_⟩
  intro ε hε hερ α u
  let hεatlas := hερ.trans_le hρle
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) :=
    costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ∀ q : CostaPhysicalHoleBoundary ε,
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (costaWeightedSourceBoundaryValue hHM ε hε α u) q
  intro q
  obtain ⟨d, r, V, ψ, hr, hqs, hcenter, hd, hside, hV, hSV, _, hproj, hT, _, hF⟩ :=
    hcoords ε hε (hερ.trans_le (min_le_right _ _)) q.val q.property
  let g : CostaPhysicalHoleBoundary ε → ℝ × ℝ := fun p => d p.val
  have hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 2 g q :=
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
  let f := localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1
  let F := openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε) f ∘ ψ
  have hFc : ContDiffOn ℝ 2 F (closure (costaBoundaryCoordinateBox ε r)) := hF α u
  have hqg : g q ∈ closure (costaBoundaryCoordinateBox ε r) := by
    change d q.val ∈ _
    rw [hcenter]
    exact costaBoundaryCoordinateBox_center_mem_closure ε r hr
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (F ∘ g) q :=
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

lemma costaWeightedSourceBoundaryValue_norm_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ‖costaWeightedSourceBoundaryValue hHM ε hε α u‖ ≤ ‖costaPhysicalHoleWeight hHM ε‖ * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg u))).mpr
  intro q
  let p := costaPhysicalBoundaryToHole ε q
  have hu0 : ‖u.val.1‖ ≤ ‖u‖ := le_max_left _ _
  change ‖costaPhysicalHoleWeight hHM ε p * u.val.1 p‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul ((costaPhysicalHoleWeight hHM ε).norm_coe_le_norm p)
    ((u.val.1.norm_coe_le_norm p).trans hu0) (norm_nonneg _) (norm_nonneg _)

def costaWeightedSourceBoundaryValueTrace
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0) :
    CostaPhysicalHoleWeightedSource hHM ε hε α →L[ℝ] C(CostaPhysicalHoleBoundary ε, ℝ) :=
  LinearMap.mkContinuous {
    toFun := costaWeightedSourceBoundaryValue hHM ε hε α
    map_add' := by
      intro u v
      ext q
      let p := costaPhysicalBoundaryToHole ε q
      change costaPhysicalHoleWeight hHM ε p * (u.val.1 p + v.val.1 p) =
        costaPhysicalHoleWeight hHM ε p * u.val.1 p + costaPhysicalHoleWeight hHM ε p * v.val.1 p
      ring
    map_smul' := by
      intro a u
      ext q
      let p := costaPhysicalBoundaryToHole ε q
      change costaPhysicalHoleWeight hHM ε p * (a * u.val.1 p) =
        a * (costaPhysicalHoleWeight hHM ε p * u.val.1 p)
      ring }
    ‖costaPhysicalHoleWeight hHM ε‖ (costaWeightedSourceBoundaryValue_norm_bound hHM ε hε α)


set_option backward.isDefEq.respectTransparency false in
lemma costaWeightedSourceBoundaryValue_scaled_norm_bound
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    ‖costaWeightedSourceBoundaryValue hHM ε hε α u‖ ≤ ε * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg u))).mpr
  intro q
  let p := costaPhysicalBoundaryToHole ε q
  have hw : costaPhysicalHoleWeight hHM ε p = ε :=
    costaPhysicalHoleWeight_on_frontier hHM ε hερ p q.property
  have hu0 : ‖u.val.1‖ ≤ ‖u‖ := le_max_left _ _
  change ‖costaPhysicalHoleWeight hHM ε p * u.val.1 p‖ ≤ _
  have hn : ‖ε‖ = ε := Real.norm_of_nonneg hε.le
  calc
    ‖costaPhysicalHoleWeight hHM ε p * u.val.1 p‖ = ‖ε * u.val.1 p‖ :=
      congrArg (fun a : ℝ => ‖a * u.val.1 p‖) hw
    _ = ε * ‖u.val.1 p‖ := (norm_mul ε (u.val.1 p)).trans
      (congrArg (fun a : ℝ => a * ‖u.val.1 p‖) hn)
    _ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_left ((u.val.1.norm_coe_le_norm p).trans hu0) hε.le

end SteklovLean.Costa

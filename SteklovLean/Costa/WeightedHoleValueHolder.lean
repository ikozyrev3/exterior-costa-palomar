module

public import SteklovLean.Costa.HalfBoxLipschitzTransport
public import SteklovLean.Costa.TorusProductChartLipschitz
public import SteklovLean.Costa.WeightedHoleJacobiReading

@[expose] public section

/-! Full source-value Holder regularity on the actual closed physical hole.
Closed one-sided charts are used at its boundary, without an extension. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
namespace SteklovLean.Costa
open Filter Metric Set Manifold
open scoped Topology NNReal ContDiff Manifold
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace

lemma costaWeightedSource_closed_halfbox_reading
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (q : CostaParameterTorus) (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (hqs : q ∈ d.source) (hcenter : d q = (ε, 0))
    (hdi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target)
    (hside : ∀ p ∈ d.source, p ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (d p).1) :
    ∃ r : ℝ, 0 < r ∧ ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
      ∃ g : (ℝ × ℝ) → ℝ,
        ContDiffOn ℝ 2 g (closure (costaBoundaryCoordinateBox ε r)) ∧
        ∀ p : CostaPhysicalHoleCarrier ε, p.val ∈ d.source →
          d p.val ∈ closure (costaBoundaryCoordinateBox ε r) →
          g (d p.val) = costaWeightedSourceValueContinuousOperator hHM ε hε α u p := by
  obtain ⟨V, hV, hcenterV, hVtarget, ψ, hψ, hproj⟩ :=
    costaBoundaryChart_exists_smooth_complex_inverse_lift d hdi q hqs
  rw [hcenter] at hcenterV
  obtain ⟨r, hr, hbox⟩ := costaBoundaryCoordinateBox_exists_in_open ε V hV hcenterV
  have hT : MapsTo ψ (closure (costaBoundaryCoordinateBox ε r)) (costaPhysicalHoleClosedLift ε) := by
    intro y hy
    have hyt := hVtarget (hbox hy)
    change costaTorusProjection (ψ y) ∈ costaPhysicalHoleDomain ε
    rw [hproj y (hbox hy)]
    apply (hside _ (d.map_target hyt)).mpr
    rw [d.right_inv hyt]
    rw [costaBoundaryCoordinateBox_closure ε r hr] at hy
    exact hy.1.1
  have hU : MapsTo ψ (costaBoundaryCoordinateBox ε r) (costaPhysicalHoleInteriorLift ε) := by
    intro y hy
    have hyt := hVtarget (hbox (subset_closure hy))
    change costaTorusProjection (ψ y) ∈ interior (costaPhysicalHoleDomain ε)
    rw [hproj y (hbox (subset_closure hy))]
    let O := d.source ∩ d ⁻¹' {v : ℝ × ℝ | ε < v.1}
    have hO : IsOpen O := d.isOpen_inter_preimage (isOpen_lt continuous_const continuous_fst)
    have hOD : O ⊆ costaPhysicalHoleDomain ε := fun p hp => (hside p hp.1).mpr hp.2.le
    apply hO.subset_interior_iff.mpr hOD
    refine ⟨d.map_target hyt, ?_⟩
    change ε < (d (d.symm y)).1
    rw [d.right_inv hyt]
    exact hy.1.1
  refine ⟨r, hr, ?_⟩
  intro α u
  let f := localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1
  let g := openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε) f ∘ ψ
  refine ⟨g, costaPhysicalHoleWeightedSource_contDiffOn_coordinate_closure hHM ε hε α u
    _ V (costaBoundaryCoordinateBox_isOpen ε r) (costaBoundaryCoordinateBox_convex ε r)
    (costaBoundaryCoordinateBox_nonempty ε r hr) hV hbox ψ (hψ.of_le (by simp)) hT hU, ?_⟩
  intro p hps hpbox
  change openLiftReading _ _ f (ψ (d p.val)) = f p
  rw [openLiftReading_mem _ _ f ⟨ψ (d p.val), hT hpbox⟩]
  apply congrArg f
  apply Subtype.ext
  change costaTorusProjection (ψ (d p.val)) = p.val
  rw [hproj _ (hbox hpbox), d.left_inv hps]

/- On a fixed genuine boundary half-box, the source-value reading has a
Lipschitz constant proportional to the weighted source norm. The coefficient
depends only on the geometric chart and the physical hole. -/

def costaWeightedSourceValueHolderRadius (hHM : HoffmanMeeks1985CostaEmbeddedness) : ℝ :=
  (costa_exists_real_physical_boundary_normal_forms hHM).choose

lemma costaWeightedSourceValueHolderRadius_pos (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    0 < costaWeightedSourceValueHolderRadius hHM :=
  (costa_exists_real_physical_boundary_normal_forms hHM).choose_spec.1


lemma costaWeightedSourceValue_boundary_locally_lipschitz
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (q : CostaPhysicalHoleCarrier ε)
    (hq : q.val ∈ frontier (costaPhysicalHoleDomain ε)) :
    ∃ U : Set (CostaPhysicalHoleCarrier ε), IsOpen U ∧ q ∈ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (costaWeightedSourceValueContinuousOperator hHM ε hε α u) U := by
  revert α
  obtain ⟨d, hqs, hcenter, hd, hdi, hside⟩ :=
    (costa_exists_real_physical_boundary_normal_forms hHM).choose_spec.2.2 ε hε hερ q.val hq
  obtain ⟨V, hV, hqV, K, hK⟩ := costaTorus_smooth_real_chart_locally_lipschitz d hd q.val hqs
  obtain ⟨r, hr, hread⟩ := costaWeightedSource_closed_halfbox_reading hHM ε hε q.val d hqs hcenter
    hdi (fun p hp => (hside p hp).2)
  have hcompact : IsCompact (closure (costaBoundaryCoordinateBox ε r)) := by
    rw [costaBoundaryCoordinateBox_closure ε r hr]
    exact isCompact_Icc.prod isCompact_Icc
  intro α u
  let g := (hread α u).choose
  have hg : ContDiffOn ℝ 2 g (closure (costaBoundaryCoordinateBox ε r)) := (hread α u).choose_spec.1
  have hgf := (hread α u).choose_spec.2
  have hLipExists := hg.exists_lipschitzOnWith (by norm_num)
    (costaBoundaryCoordinateBox_convex ε r).closure hcompact
  let C := hLipExists.choose
  have hC : LipschitzOnWith C g (closure (costaBoundaryCoordinateBox ε r)) := hLipExists.choose_spec
  exact (halfBox_lipschitz_transport (costaPhysicalHoleDomain ε) q ε r hr
    d hqs hcenter (fun p hp => (hside p hp).2) V hV hqV K hK
    (costaWeightedSourceValueContinuousOperator hHM ε hε α u) g C hC hgf).imp
      (fun U hU => ⟨hU.1, hU.2.1, C * K, hU.2.2⟩)

lemma costaWeightedSourceValue_interior_locally_lipschitz
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (q : CostaPhysicalHoleCarrier ε)
    (hq : q.val ∈ interior (costaPhysicalHoleDomain ε)) :
    ∃ U : Set (CostaPhysicalHoleCarrier ε), IsOpen U ∧ q ∈ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (costaWeightedSourceValueContinuousOperator hHM ε hε α u) U := by
  obtain ⟨V, hV, hqV, L, hL, _, hproj, _, hdist⟩ := costaTorus_exists_isometric_lift_neighborhood q.val
  have hLq : L q.val ∈ costaPhysicalHoleInteriorLift ε := by
    change costaTorusProjection (L q.val) ∈ interior (costaPhysicalHoleDomain ε)
    rwa [hproj q.val hqV]
  let f := localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1
  let F := openLiftReading (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε) f
  have hF : ContDiffAt ℝ 1 F (L q.val) :=
    ((costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u).contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hLq)).of_le (by norm_num)
  obtain ⟨K, S, hS, hKS⟩ := hF.exists_lipschitzOnWith
  have hN : V ∩ L ⁻¹' (S ∩ costaPhysicalHoleInteriorLift ε) ∈ 𝓝 q.val := by
    apply inter_mem (hV.mem_nhds hqV)
    apply (hL.continuousAt (hV.mem_nhds hqV)).preimage_mem_nhds
    exact inter_mem hS ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds hLq)
  have hN' : Subtype.val ⁻¹' (V ∩ L ⁻¹' (S ∩ costaPhysicalHoleInteriorLift ε)) ∈ 𝓝 q :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hN
  obtain ⟨U, hUsub, hUopen, hUq⟩ := _root_.mem_nhds_iff.mp hN'
  have hread : ∀ p ∈ U, F (L p.val) = costaWeightedSourceValueContinuousOperator hHM ε hε α u p := by
    intro p hp
    change openLiftReading _ _ f (L p.val) = f p
    rw [openLiftReading_mem _ _ f ⟨L p.val, (hUsub hp).2.2⟩]
    apply congrArg f
    apply Subtype.ext
    exact hproj p.val (hUsub hp).1
  refine ⟨U, hUopen, hUq, K, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp t ht
  rw [← hread p hp, ← hread t ht]
  exact (hKS.dist_le_mul _ (hUsub hp).2.1 _ (hUsub ht).2.1).trans (by
    change (K : ℝ) * dist (L p.val) (L t.val) ≤ (K : ℝ) * dist p.val t.val
    rw [hdist p.val (hUsub hp).1 t.val (hUsub ht).1])


lemma costaWeightedSourceValue_memHolder_one
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    MemHolder 1 (costaWeightedSourceValueContinuousOperator hHM ε hε α u) := by
  apply compact_memHolder_of_locally_holder
  intro q
  have hlocal : ∃ U : Set (CostaPhysicalHoleCarrier ε), IsOpen U ∧ q ∈ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (costaWeightedSourceValueContinuousOperator hHM ε hε α u) U := by
    by_cases hi : q.val ∈ interior (costaPhysicalHoleDomain ε)
    · exact costaWeightedSourceValue_interior_locally_lipschitz hHM ε hε α u q hi
    · exact costaWeightedSourceValue_boundary_locally_lipschitz hHM ε hε hερ α u q
        (by rw [frontier, closure_eq_iff_isClosed.mpr (costaPhysicalHoleDomain_isClosed ε)]; exact ⟨q.property, hi⟩)
  obtain ⟨U, hU, hqU, K, hK⟩ := hlocal
  exact ⟨U, hU, hqU, K, hK.holderOnWith⟩

lemma costaWeightedSourceValue_memHolder
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hερ : ε < costaWeightedSourceValueHolderRadius hHM) (α β : ℝ≥0) (hβ : β ≤ 1)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    MemHolder β (costaWeightedSourceValueContinuousOperator hHM ε hε α u) := by
  let f := costaWeightedSourceValueContinuousOperator hHM ε hε α u
  have hL : LipschitzWith (nnHolderNorm 1 f) f :=
    holderWith_one.mp (costaWeightedSourceValue_memHolder_one hHM ε hε hερ α u).holderWith
  let C : ℝ≥0 := nnHolderNorm 1 f + ‖f‖₊
  have hLC : LipschitzWith C f := hL.weaken (le_add_of_nonneg_right (by positivity))
  have hb (p : CostaPhysicalHoleCarrier ε) : ‖f p‖ ≤ (C : ℝ) :=
    (f.norm_coe_le_norm p).trans (by exact le_add_of_nonneg_left (NNReal.coe_nonneg _))
  exact (compactLipschitz_holderWith f C hLC hb β hβ).memHolder

end SteklovLean.Costa

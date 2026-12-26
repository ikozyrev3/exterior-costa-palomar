module

public import SteklovLean.Costa.CHMRemovable

@[expose] public section

/-! Extension of bounded C² Jacobi fields of the Costa surface across the three
punctures: the restriction from the compactified kernel is surjective. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Set Complex Manifold InnerProductSpace Laplacian
open scoped Topology ContDiff Manifold

/-- Near any point of the plane, every other point avoids a given translate of
the square lattice. -/
lemma eventually_nhdsNE_sub_not_mem_squareLattice (c z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, z - c ∉ squareLattice := by
  have hS : IsClosed {l : ℂ | l ∈ squareLattice ∧ l ≠ z₀ - c} :=
    squarePeriods.isClosed_of_subset_lattice (fun l hl ↦ hl.1)
  have hz : z₀ - c ∉ {l : ℂ | l ∈ squareLattice ∧ l ≠ z₀ - c} := fun h ↦ h.2 rfl
  have hev : ∀ᶠ z in 𝓝 z₀, z - c ∉ {l : ℂ | l ∈ squareLattice ∧ l ≠ z₀ - c} :=
    (show ContinuousAt (fun z : ℂ ↦ z - c) z₀ by fun_prop).eventually
      (hS.isOpen_compl.mem_nhds hz)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hev] with z hzS hne hmem
  exact hzS ⟨hmem, fun h ↦ hne (sub_left_injective h)⟩

/-- Every point of the plane has a punctured neighbourhood of regular
parameters. -/
lemma costaRegularParameters_eventually_nhdsNE (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, z ∈ costaRegularParameters := by
  filter_upwards [eventually_nhdsNE_sub_not_mem_squareLattice 0 z₀,
    eventually_nhdsNE_sub_not_mem_squareLattice (1 / 2) z₀,
    eventually_nhdsNE_sub_not_mem_squareLattice (I / 2) z₀] with z h0 h1 h2
  exact ⟨by simpa using h0, h1, h2⟩

/-- Cover form of the Jacobi equation of a bounded Jacobi field. -/
lemma costaBoundedJacobiField_cover_equation {u : costaRegularTorusOpen → ℝ}
    (hu : u ∈ costaBoundedJacobiFields) {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ContDiffAt ℝ 2 (costaScalarCoverReadout u) z ∧
      Δ (costaScalarCoverReadout u) z +
        costaCompactifiedPotentialCover z * costaScalarCoverReadout u z = 0 := by
  obtain ⟨hdom, hker⟩ := (mem_costaBoundedJacobiFields_iff u).mp hu
  refine ⟨contDiffAt_costaBoundedScalarCover ⟨u, hdom⟩ hz, ?_⟩
  have hc := costaJacobiOperator_conformal ⟨u, hdom⟩
    ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩
  rw [hker, mul_zero, costaCoverScalarLaplacian_lift ⟨u, hdom⟩ hz,
    ← costaCompactifiedPotentialCover_eq_geometric hz] at hc
  have hr : costaScalarCoverReadout u z =
      u ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩ := by
    simp only [costaScalarCoverReadout, dite_eq_left hz]
  rw [hr]
  exact hc.symm

/-- Removal of the singularity at an arbitrary cover point. -/
theorem costaBoundedJacobiField_local_extension {u : costaRegularTorusOpen → ℝ}
    (hu : u ∈ costaBoundedJacobiFields) (z₀ : ℂ) :
    ∃ g : ℂ → ℝ, ContDiffAt ℝ 2 g z₀ ∧ g =ᶠ[𝓝[≠] z₀] costaScalarCoverReadout u := by
  obtain ⟨hdom, -⟩ := (mem_costaBoundedJacobiFields_iff u).mp hu
  obtain ⟨M, hM⟩ := hdom.2
  have ht : Tendsto (fun w : ℂ ↦ w + z₀) (𝓝 0) (𝓝 z₀) := by
    have h := (show Continuous (fun w : ℂ ↦ w + z₀) by fun_prop).tendsto 0
    simpa using h
  have hV : ContDiffAt ℝ 1 (fun w : ℂ ↦ costaCompactifiedPotentialCover (w + z₀)) 0 := by
    have h : ContDiff ℝ 1 (fun w : ℂ ↦ costaCompactifiedPotentialCover (w + z₀)) :=
      (contDiff_costaCompactifiedPotentialCover.of_le (by norm_num)).comp
        (contDiff_id.add contDiff_const)
    exact h.contDiffAt
  have hreg := costaRegularParameters_eventually_nhdsNE z₀
  rw [eventually_nhdsWithin_iff] at hreg
  obtain ⟨v, hv, hev⟩ := chmPunctured_removable (M := M)
    (u := fun w : ℂ ↦ costaScalarCoverReadout u (w + z₀)) hV (by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [ht.eventually hreg] with w hw hne
      have hzr : w + z₀ ∈ costaRegularParameters :=
        hw (fun h ↦ hne (by simpa using h))
      obtain ⟨hC, hE⟩ := costaBoundedJacobiField_cover_equation hu hzr
      refine ⟨?_, ?_, ?_⟩
      · exact ContDiffAt.comp (g := costaScalarCoverReadout u) w hC
          (contDiffAt_id.add contDiffAt_const)
      · rw [complex_laplacian_comp_add]
        exact hE
      · change |costaScalarCoverReadout u (w + z₀)| ≤ M
        simp only [costaScalarCoverReadout, dite_eq_left hzr]
        exact hM _)
  refine ⟨fun z ↦ v (z - z₀), ?_, ?_⟩
  · exact ContDiffAt.comp (g := v) z₀ (by simpa using hv) (contDiffAt_id.sub contDiffAt_const)
  · rw [EventuallyEq, eventually_nhdsWithin_iff] at hev ⊢
    have ht' : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝 z₀) (𝓝 0) := by
      have h := (show Continuous (fun z : ℂ ↦ z - z₀) by fun_prop).tendsto z₀
      simpa using h
    filter_upwards [ht'.eventually hev] with z hz hne
    have h := hz (sub_ne_zero.mpr hne)
    simpa using h

/-- Every bounded C² Jacobi field on the Costa surface is the restriction of a
C² function on the whole parameter torus. -/
theorem exists_costaBoundedJacobiField_compact_extension {u : costaRegularTorusOpen → ℝ}
    (hu : u ∈ costaBoundedJacobiFields) :
    ∃ f : costaCompactC2ScalarDomain, ∀ q : costaRegularTorusOpen, f.val q.val = u q := by
  classical
  choose g hg he using costaBoundedJacobiField_local_extension hu
  let E : ℂ → ℝ := fun z ↦ if z ∈ costaRegularParameters then costaScalarCoverReadout u z
    else g z z
  have hER : ∀ z ∈ costaRegularParameters, E z = costaScalarCoverReadout u z :=
    fun z hz ↦ if_pos hz
  have hEC : ∀ z₀, ContDiffAt ℝ 2 E z₀ := by
    intro z₀
    by_cases hz : z₀ ∈ costaRegularParameters
    · apply (costaBoundedJacobiField_cover_equation hu hz).1.congr_of_eventuallyEq
      filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with z hz'
      exact if_pos hz'
    · apply (hg z₀).congr_of_eventuallyEq
      apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
      · filter_upwards [costaRegularParameters_eventually_nhdsNE z₀, he z₀] with z hz' h
        exact (if_pos hz').trans h.symm
      · exact if_neg hz
  have hEper : ∀ (l : squareLattice) (z : ℂ), E (z + l) = E z := by
    intro l z
    have h1 : Tendsto (fun y : ℂ ↦ E (y + l)) (𝓝[≠] z) (𝓝 (E (z + l))) :=
      (ContinuousAt.comp (g := E) (f := fun y : ℂ ↦ y + l) (hEC (z + l)).continuousAt
        (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto E (𝓝[≠] z) (𝓝 (E z)) :=
      (hEC z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have heq : (fun y : ℂ ↦ E (y + l)) =ᶠ[𝓝[≠] z] E := by
      filter_upwards [costaRegularParameters_eventually_nhdsNE z] with y hy
      change E (y + l) = E y
      rw [hER y hy, hER (y + l) ((costaRegularParameters_add_period l y).mpr hy)]
      exact costaScalarCoverReadout_add_period u l y
    exact tendsto_nhds_unique (h1.congr' heq) h2
  let f : CostaParameterTorus → ℝ := fun q ↦ E (Quotient.out q)
  have hfp : ∀ z : ℂ, f (costaTorusProjection z) = E z := by
    intro z
    have hm : Quotient.out (z : CostaParameterTorus) - z ∈ squareLattice :=
      QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (z : CostaParameterTorus))
    have h := hEper ⟨_, hm⟩ z
    change E (Quotient.out (z : CostaParameterTorus)) = E z
    rw [← h]
    congr 1
    simp
  have hEcont : Continuous E := continuous_iff_continuousAt.mpr fun z ↦ (hEC z).continuousAt
  have hfcont : Continuous f := by
    have hq : Topology.IsQuotientMap costaTorusProjection :=
      isLocalHomeomorph_costaTorusProjection.isOpenMap.isQuotientMap
        isLocalHomeomorph_costaTorusProjection.continuous Quotient.mk_surjective
    apply hq.continuous_iff.mpr
    exact hEcont.congr (fun z ↦ (hfp z).symm)
  have hfc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 f := by
    intro q
    apply contMDiffAt_iff.mpr
    refine ⟨hfcont.continuousAt, ?_⟩
    have h := hEC (Quotient.out q)
    apply ContDiffAt.contDiffWithinAt
    convert! h using 1
    · funext w
      change f ((costaTorusChart q).symm w) = _
      rw [costaTorusChart_symm]
      exact hfp w
    · exact costaTorusChart_apply q
  refine ⟨⟨f, hfc⟩, ?_⟩
  intro q
  have hz : Quotient.out q.val ∈ costaRegularParameters :=
    (mem_costaRegularTorusDomain _).mp (by
      have h : costaTorusProjection (Quotient.out q.val) = q.val := Quotient.out_eq q.val
      have hp : q.val ∈ costaRegularTorusDomain := q.property
      change costaTorusProjection (Quotient.out q.val) ∈ costaRegularTorusDomain
      rw [h]
      exact hp)
  change E (Quotient.out q.val) = u q
  rw [hER _ hz]
  simp only [costaScalarCoverReadout, dite_eq_left hz]
  congr 1
  exact Subtype.ext (Quotient.out_eq q.val)


end SteklovLean.Costa



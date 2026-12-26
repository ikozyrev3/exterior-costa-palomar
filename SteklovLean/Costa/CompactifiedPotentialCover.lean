module

public import SteklovLean.Costa.GaussNormalPlanarExtension
public import SteklovLean.Costa.NormalDerivativeEnergy

@[expose] public section

/-! Actual periodic normal energy and the compactified potential on the cover. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter Manifold
open scoped Topology ContDiff RealInnerProductSpace

lemma fderiv_costaGaussNormal_add_period (l : squareLattice) (z : ℂ) :
    fderiv ℝ costaGaussNormal (z + l) = fderiv ℝ costaGaussNormal z := by
  have he : (fun w : ℂ ↦ costaGaussNormal (w + l)) = costaGaussNormal :=
    funext (costaGaussNormal_add_period l)
  rw [← fderiv_comp_add_right]
  rw [he]

def costaGaussNormalCoverEnergy (z : ℂ) : ℝ :=
  ‖fderiv ℝ costaGaussNormal z (1 : ℂ)‖ ^ 2 + ‖fderiv ℝ costaGaussNormal z I‖ ^ 2

lemma costaGaussNormalCoverEnergy_add_period (l : squareLattice) (z : ℂ) :
    costaGaussNormalCoverEnergy (z + l) = costaGaussNormalCoverEnergy z := by
  simp only [costaGaussNormalCoverEnergy, fderiv_costaGaussNormal_add_period]

lemma costaGaussNormalCoverEnergy_eq_geometric {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaGaussNormalCoverEnergy z =
      costaConformalMetricFactor ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩ *
        costaSquaredSecondFundamentalForm ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩ := by
  let q : costaRegularTorusOpen := ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩
  have hm : Quotient.out (z : CostaParameterTorus) - z ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (z : CostaParameterTorus))
  have hp := costaGaussNormalCoverEnergy_add_period ⟨_, hm⟩ z
  have he : z + (Quotient.out (z : CostaParameterTorus) - z) = Quotient.out (z : CostaParameterTorus) := by ring
  rw [he] at hp
  rw [← hp]
  exact costaGaussNormal_cover_energy q

lemma contDiffAt_costaGaussNormalCoverEnergy {z : ℂ} (hz : z ∉ squareLattice) :
    ContDiffAt ℝ ∞ costaGaussNormalCoverEnergy z := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ costaGaussNormal) z :=
    (contDiffAt_costaGaussNormal_of_nonlattice hz).fderiv_right (by simp)
  have h1 : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ costaGaussNormal y (1 : ℂ)) z :=
    hD.clm_apply contDiffAt_const
  have hI : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ costaGaussNormal y I) z :=
    hD.clm_apply contDiffAt_const
  simpa only [costaGaussNormalCoverEnergy, real_inner_self_eq_norm_sq]
    using! (h1.inner ℝ h1).add (hI.inner ℝ hI)

def costaCompactifiedPotentialCover (z : ℂ) : ℝ := by
  classical
  exact if z ∈ squareLattice then costaPlanarJacobiPotentialExtension 0 else costaGaussNormalCoverEnergy z

lemma costaCompactifiedPotentialCover_of_nonlattice {z : ℂ} (hz : z ∉ squareLattice) :
    costaCompactifiedPotentialCover z = costaGaussNormalCoverEnergy z := by
  simp only [costaCompactifiedPotentialCover, ite_eq_right hz]

lemma costaCompactifiedPotentialCover_add_period (l : squareLattice) (z : ℂ) :
    costaCompactifiedPotentialCover (z + l) = costaCompactifiedPotentialCover z := by
  have hm : z + (l : ℂ) ∈ squareLattice ↔ z ∈ squareLattice :=
    ⟨fun h ↦ by simpa using squareLattice.sub_mem h l.property,
      fun h ↦ squareLattice.add_mem h l.property⟩
  by_cases hz : z ∈ squareLattice
  · have hz' := hm.mpr hz
    simp only [costaCompactifiedPotentialCover, ite_eq_left hz, ite_eq_left hz']
  · have hz' : z + (l : ℂ) ∉ squareLattice := mt hm.mp hz
    simp only [costaCompactifiedPotentialCover, ite_eq_right hz, ite_eq_right hz',
      costaGaussNormalCoverEnergy_add_period]

lemma costaCompactifiedPotentialCover_planar_germ :
    costaCompactifiedPotentialCover =ᶠ[𝓝 (0 : ℂ)] costaPlanarJacobiPotentialExtension := by
  have he := costaPlanarJacobiPotentialExtension_germ
  change ∀ᶠ z in 𝓝[≠] (0 : ℂ), costaPlanarJacobiPotentialExtension z = costaGaussNormalCoverEnergy z at he
  rw [eventually_nhdsWithin_iff] at he
  have hl : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((squarePeriods.lattice : Set ℂ) \ {0})ᶜ :=
    squarePeriods.compl_lattice_sdiff_singleton_mem_nhds 0
  filter_upwards [he, hl] with z hz hlz
  by_cases h0 : z = 0
  · subst z
    simp [costaCompactifiedPotentialCover]
  · have hn : z ∉ squareLattice := by
      intro hlat
      exact hlz ⟨hlat, h0⟩
    rw [costaCompactifiedPotentialCover_of_nonlattice hn]
    exact (hz h0).symm

lemma contDiffAt_costaCompactifiedPotentialCover_zero :
    ContDiffAt ℝ ∞ costaCompactifiedPotentialCover 0 :=
  contDiffAt_costaPlanarJacobiPotentialExtension.congr_of_eventuallyEq
    costaCompactifiedPotentialCover_planar_germ

lemma contDiffAt_costaCompactifiedPotentialCover (z : ℂ) :
    ContDiffAt ℝ ∞ costaCompactifiedPotentialCover z := by
  by_cases hz : z ∈ squareLattice
  · have h0 : ContDiffAt ℝ ∞ costaCompactifiedPotentialCover (z - z) := by
      simpa only [sub_self] using contDiffAt_costaCompactifiedPotentialCover_zero
    have hg : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w - z) z := contDiffAt_id.sub contDiffAt_const
    have h := h0.comp (f := fun w : ℂ ↦ w - z) z hg
    have he : (fun w : ℂ ↦ costaCompactifiedPotentialCover (w - z)) =
        costaCompactifiedPotentialCover := by
      funext w
      exact costaCompactifiedPotentialCover_add_period ⟨-z, squareLattice.neg_mem hz⟩ w
    change ContDiffAt ℝ ∞ (fun w : ℂ ↦ costaCompactifiedPotentialCover (w - z)) z at h
    rwa [he] at h
  · have he : costaCompactifiedPotentialCover =ᶠ[𝓝 z] costaGaussNormalCoverEnergy := by
      filter_upwards [squarePeriods.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      exact costaCompactifiedPotentialCover_of_nonlattice hw
    exact (contDiffAt_costaGaussNormalCoverEnergy hz).congr_of_eventuallyEq he

lemma contDiff_costaCompactifiedPotentialCover :
    ContDiff ℝ ∞ costaCompactifiedPotentialCover :=
  contDiff_iff_contDiffAt.mpr contDiffAt_costaCompactifiedPotentialCover

lemma costaCompactifiedPotentialCover_eq_geometric {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaCompactifiedPotentialCover z =
      costaConformalMetricFactor ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩ *
        costaSquaredSecondFundamentalForm ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩ := by
  rw [costaCompactifiedPotentialCover_of_nonlattice hz.1]
  exact costaGaussNormalCoverEnergy_eq_geometric hz

def costaCompactifiedPotential : CostaParameterTorus → ℝ :=
  Quotient.lift costaCompactifiedPotentialCover (by
    intro z w h
    have hm : z - w ∈ squareLattice := QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.sound h)
    have hp := costaCompactifiedPotentialCover_add_period ⟨z - w, hm⟩ w
    simpa only [add_sub_cancel] using hp)

lemma costaCompactifiedPotential_coe (z : ℂ) :
    costaCompactifiedPotential (z : CostaParameterTorus) = costaCompactifiedPotentialCover z := rfl

lemma costaCompactifiedPotential_eq_out (q : CostaParameterTorus) :
    costaCompactifiedPotential q = costaCompactifiedPotentialCover (Quotient.out q) := by
  exact (congrArg costaCompactifiedPotential (Quotient.out_eq q)).symm

lemma costaCompactifiedPotential_eq_geometric (q : costaRegularTorusOpen) :
    costaCompactifiedPotential q.val =
      costaConformalMetricFactor q * costaSquaredSecondFundamentalForm q := by
  rw [costaCompactifiedPotential_eq_out,
    costaCompactifiedPotentialCover_of_nonlattice (costa_chart_center_regular q).1]
  exact costaGaussNormal_cover_energy q

lemma continuous_costaCompactifiedPotential : Continuous costaCompactifiedPotential := by
  apply (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuous_iff.mpr
  exact contDiff_costaCompactifiedPotentialCover.continuous

lemma contMDiff_costaCompactifiedPotential :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ costaCompactifiedPotential := by
  intro q
  apply contMDiffAt_iff.mpr
  refine ⟨continuous_costaCompactifiedPotential.continuousAt, ?_⟩
  have h := contDiffAt_costaCompactifiedPotentialCover (Quotient.out q)
  apply ContDiffAt.contDiffWithinAt
  convert! h using 1
  · funext w
    change costaCompactifiedPotential ((costaTorusChart q).symm w) = _
    rw [costaTorusChart_symm]
    rfl
  · exact costaTorusChart_apply q

end SteklovLean.Costa

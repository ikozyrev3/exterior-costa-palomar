module

public import SteklovLean.Costa.SmoothChartDomains

@[expose] public section

/-! A single real model for the actual physical boundary normal forms. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Metric Set Manifold
open scoped Topology ContDiff Manifold Classical

lemma costa_normal_form_real_model
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (hK : Module.finrank ℝ K = 1)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × K))
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × K) ∞ d d.source)
    (hdi : ContMDiffOn 𝓘(ℝ, ℝ × K) 𝓘(ℝ, ℂ) ∞ d.symm d.target) :
    ∃ c : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ),
      c.source = d.source ∧ (∀ q, (c q).1 = (d q).1) ∧
        (∀ ε q, d q = (ε, 0) → c q = (ε, 0)) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ c c.source ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ c.symm c.target := by
  let A : K ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by simpa using hK)
  let B := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr A
  let c := d.trans B.toHomeomorph.toOpenPartialHomeomorph
  have hsource : c.source = d.source := by
    change d.source ∩ d ⁻¹' Set.univ = d.source
    simp
  refine ⟨c, hsource, fun q => rfl, ?_, ?_, ?_⟩
  · intro ε q hq
    change B (d q) = (ε, 0)
    rw [hq]
    simp [B]
  · intro q hq
    have hq' : q ∈ d.source := hsource ▸ hq
    have hdA := hd.contMDiffAt (d.open_source.mem_nhds hq')
    exact (B.contDiff.contDiffAt.contMDiffAt.comp q hdA).contMDiffWithinAt
  · intro y hy
    have hy' : B.symm y ∈ d.target := hy.2
    have hdiA := hdi.contMDiffAt (d.open_target.mem_nhds hy')
    exact (hdiA.comp y B.symm.contDiff.contDiffAt.contMDiffAt).contMDiffWithinAt

lemma costa_exists_real_physical_boundary_normal_forms
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaPhysicalHoleFrontierRadius hHM ∧
      ∀ ε : ℝ, 0 < ε → ε < ρ → ∀ q ∈ frontier (costaPhysicalHoleDomain ε),
        ∃ d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ),
          q ∈ d.source ∧ d q = (ε, 0) ∧
            ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target ∧
            (∀ p ∈ d.source,
              (p ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d p).1 = ε) ∧
              (p ∈ costaPhysicalHoleDomain ε ↔ ε ≤ (d p).1)) := by
  obtain ⟨ρ, hρ, hρle, hb⟩ := costa_exists_smooth_physical_hole_open_torus_charts hHM
  refine ⟨ρ, hρ, hρle, fun ε hε hερ q hq => ?_⟩
  obtain ⟨z, _, hfin, d, hsource, hcenter, hd, hdi, hside⟩ := hb ε hε hερ q hq
  obtain ⟨c, hsourceeq, hfirst, hzero, hc, hci⟩ := costa_normal_form_real_model hfin d hd hdi
  refine ⟨c, hsourceeq.symm ▸ hsource, hzero ε q hcenter, hc, hci, ?_⟩
  intro p hp
  rw [hfirst p]
  exact hside p (hsourceeq ▸ hp)


abbrev CostaPhysicalHoleBoundary (ε : ℝ) := ↥(frontier (costaPhysicalHoleDomain ε))

def costaBoundaryLineInverse (ε : ℝ)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (q₀ : CostaPhysicalHoleBoundary ε)
    (hside : ∀ q ∈ d.source, q ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d q).1 = ε)
    (t : ℝ) : CostaPhysicalHoleBoundary ε :=
  if ht : (ε, t) ∈ d.target then
    ⟨d.symm (ε, t), (hside _ (d.map_target ht)).mpr (by rw [d.right_inv ht])⟩
  else q₀

lemma costaBoundaryLineInverse_val (ε : ℝ)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (q₀ : CostaPhysicalHoleBoundary ε)
    (hside : ∀ q ∈ d.source, q ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d q).1 = ε)
    (t : ℝ) (ht : (ε, t) ∈ d.target) :
    (costaBoundaryLineInverse ε d q₀ hside t).val = d.symm (ε, t) := by
  simp only [costaBoundaryLineInverse, dite_eq_left ht]

/-- Actual boundary-subtype chart obtained by restriction to its physical
level line. Its target is the open slice of the ambient chart target. -/
def costaBoundaryLineChart (ε : ℝ)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (q₀ : CostaPhysicalHoleBoundary ε)
    (hside : ∀ q ∈ d.source, q ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d q).1 = ε) :
    OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ where
  toFun q := (d q.val).2
  invFun := costaBoundaryLineInverse ε d q₀ hside
  source := {q | q.val ∈ d.source}
  target := {t | (ε, t) ∈ d.target}
  map_source' := by
    intro q hq
    have he : (ε, (d q.val).2) = d q.val := Prod.ext ((hside _ hq).mp q.property).symm rfl
    change (ε, (d q.val).2) ∈ d.target
    rw [he]
    exact d.map_source hq
  map_target' := by
    intro t ht
    change (costaBoundaryLineInverse ε d q₀ hside t).val ∈ d.source
    rw [costaBoundaryLineInverse_val ε d q₀ hside t ht]
    exact d.map_target ht
  left_inv' := by
    intro q hq
    apply Subtype.ext
    have he : (ε, (d q.val).2) = d q.val := Prod.ext ((hside _ hq).mp q.property).symm rfl
    have ht : (ε, (d q.val).2) ∈ d.target := he ▸ d.map_source hq
    rw [costaBoundaryLineInverse_val ε d q₀ hside _ ht, he, d.left_inv hq]
  right_inv' := by
    intro t ht
    rw [costaBoundaryLineInverse_val ε d q₀ hside t ht, d.right_inv ht]
  open_source := d.open_source.preimage continuous_subtype_val
  open_target := d.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := by
    exact continuous_snd.comp_continuousOn
      (d.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h))
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    have hc : ContinuousOn (fun t : ℝ => d.symm (ε, t)) {t | (ε, t) ∈ d.target} :=
      d.symm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ht)
    apply hc.congr
    intro t ht
    exact costaBoundaryLineInverse_val ε d q₀ hside t ht


lemma costaBoundaryLineChart_inverse_contMDiffOn (ε : ℝ)
    (d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (q₀ : CostaPhysicalHoleBoundary ε)
    (hside : ∀ q ∈ d.source, q ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d q).1 = ε)
    (hdi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      (fun t => ((costaBoundaryLineChart ε d q₀ hside).symm t).val)
      (costaBoundaryLineChart ε d q₀ hside).target := by
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => (ε, t)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t => d.symm (ε, t))
      (costaBoundaryLineChart ε d q₀ hside).target :=
    hdi.comp hline.contMDiffOn (fun t ht => ht)
  apply hc.congr
  intro t ht
  exact costaBoundaryLineInverse_val ε d q₀ hside t ht

lemma costaBoundaryLineChart_transition_contDiffOn (ε : ℝ)
    (c d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ))
    (q₀ q₁ : CostaPhysicalHoleBoundary ε)
    (hcside : ∀ q ∈ c.source, q ∈ frontier (costaPhysicalHoleDomain ε) ↔ (c q).1 = ε)
    (hdside : ∀ q ∈ d.source, q ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d q).1 = ε)
    (hci : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ c.symm c.target)
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source) :
    let a := costaBoundaryLineChart ε c q₀ hcside
    let b := costaBoundaryLineChart ε d q₁ hdside
    ContDiffOn ℝ ∞ (b ∘ a.symm) (a.target ∩ a.symm ⁻¹' b.source) := by
  dsimp only
  let a := costaBoundaryLineChart ε c q₀ hcside
  let b := costaBoundaryLineChart ε d q₁ hdside
  have hE := costaBoundaryLineChart_inverse_contMDiffOn ε c q₀ hcside hci
  have hC : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun t => d (a.symm t).val) (a.target ∩ a.symm ⁻¹' b.source) :=
    hd.comp (hE.mono inter_subset_left) (fun t ht => ht.2)
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contDiff_snd.contMDiff
  exact contMDiffOn_iff_contDiffOn.mp (hsnd.comp_contMDiffOn hC)

lemma costa_exists_real_physical_boundary_line_charts
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ costaPhysicalHoleFrontierRadius hHM ∧
      ∀ ε : ℝ, 0 < ε → ε < ρ → ∀ q : CostaPhysicalHoleBoundary ε,
        ∃ d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ),
          ∃ hside : ∀ p ∈ d.source, p ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d p).1 = ε,
            q ∈ (costaBoundaryLineChart ε d q hside).source ∧
              costaBoundaryLineChart ε d q hside q = 0 ∧
              ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source ∧
              ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target := by
  obtain ⟨ρ, hρ, hρle, hb⟩ := costa_exists_real_physical_boundary_normal_forms hHM
  refine ⟨ρ, hρ, hρle, fun ε hε hερ q => ?_⟩
  obtain ⟨d, hsource, hcenter, hd, hdi, hside⟩ := hb ε hε hερ q.val q.property
  let hs := fun p hp => (hside p hp).1
  refine ⟨d, hs, hsource, ?_, hd, hdi⟩
  change (d q.val).2 = 0
  rw [hcenter]


def costaBoundaryAtlasRadius (hHM : HoffmanMeeks1985CostaEmbeddedness) : ℝ :=
  (costa_exists_real_physical_boundary_line_charts hHM).choose

lemma costaBoundaryAtlasRadius_pos (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    0 < costaBoundaryAtlasRadius hHM :=
  (costa_exists_real_physical_boundary_line_charts hHM).choose_spec.1

lemma costaBoundaryAtlasRadius_le (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    costaBoundaryAtlasRadius hHM ≤ costaPhysicalHoleFrontierRadius hHM :=
  (costa_exists_real_physical_boundary_line_charts hHM).choose_spec.2.1

lemma costaBoundaryAtlasRadius_charts (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM)
    (q : CostaPhysicalHoleBoundary ε) :
    ∃ d : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ),
      ∃ hside : ∀ p ∈ d.source, p ∈ frontier (costaPhysicalHoleDomain ε) ↔ (d p).1 = ε,
        q ∈ (costaBoundaryLineChart ε d q hside).source ∧
          costaBoundaryLineChart ε d q hside q = 0 ∧
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ d d.source ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ d.symm d.target :=
  (costa_exists_real_physical_boundary_line_charts hHM).choose_spec.2.2 ε hε hερ q

def costaBoundaryAmbientFrame (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM)
    (q : CostaPhysicalHoleBoundary ε) : OpenPartialHomeomorph CostaParameterTorus (ℝ × ℝ) :=
  (costaBoundaryAtlasRadius_charts hHM ε hε hερ q).choose

lemma costaBoundaryFrameSide (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM)
    (q : CostaPhysicalHoleBoundary ε) :
    ∀ p ∈ (costaBoundaryAmbientFrame hHM ε hε hερ q).source,
      p ∈ frontier (costaPhysicalHoleDomain ε) ↔
        (costaBoundaryAmbientFrame hHM ε hε hερ q p).1 = ε :=
  (costaBoundaryAtlasRadius_charts hHM ε hε hερ q).choose_spec.choose

def costaPhysicalBoundaryChart (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM)
    (q : CostaPhysicalHoleBoundary ε) : OpenPartialHomeomorph (CostaPhysicalHoleBoundary ε) ℝ :=
  costaBoundaryLineChart ε (costaBoundaryAmbientFrame hHM ε hε hερ q) q
    (costaBoundaryFrameSide hHM ε hε hερ q)

lemma costaBoundaryFrame_properties (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM)
    (q : CostaPhysicalHoleBoundary ε) :
    q ∈ (costaPhysicalBoundaryChart hHM ε hε hερ q).source ∧
      costaPhysicalBoundaryChart hHM ε hε hερ q q = 0 ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞
        (costaBoundaryAmbientFrame hHM ε hε hερ q) (costaBoundaryAmbientFrame hHM ε hε hερ q).source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞
        (costaBoundaryAmbientFrame hHM ε hε hερ q).symm (costaBoundaryAmbientFrame hHM ε hε hερ q).target :=
  (costaBoundaryAtlasRadius_charts hHM ε hε hερ q).choose_spec.choose_spec

@[instance_reducible]
def costaPhysicalBoundaryChartedSpace (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM) :
    ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) where
  atlas := Set.range (costaPhysicalBoundaryChart hHM ε hε hερ)
  chartAt := costaPhysicalBoundaryChart hHM ε hε hερ
  mem_chart_source q := (costaBoundaryFrame_properties hHM ε hε hερ q).1
  chart_mem_atlas q := Set.mem_range_self q

lemma costaPhysicalBoundary_isManifold (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM) :
    let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
    IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := by
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hερ
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨q, rfl⟩ := he
  obtain ⟨q', rfl⟩ := he'
  simpa only [mfld_simps, costaPhysicalBoundaryChart] using costaBoundaryLineChart_transition_contDiffOn ε
    (costaBoundaryAmbientFrame hHM ε hε hερ q)
    (costaBoundaryAmbientFrame hHM ε hε hερ q') q q'
    (costaBoundaryFrameSide hHM ε hε hερ q)
    (costaBoundaryFrameSide hHM ε hε hερ q')
    (costaBoundaryFrame_properties hHM ε hε hερ q).2.2.2
    (costaBoundaryFrame_properties hHM ε hε hερ q').2.2.1

instance costaPhysicalHoleBoundary_compactSpace (ε : ℝ) :
    CompactSpace (CostaPhysicalHoleBoundary ε) :=
  isCompact_iff_compactSpace.mp (costaPhysicalHoleDomain_frontier_isCompact ε)

lemma costaPhysicalHoleBoundary_nonempty (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (hερ : ε < costaBoundaryAtlasRadius hHM) :
    Nonempty (CostaPhysicalHoleBoundary ε) :=
  (costaPhysicalHoleDomain_frontier_nonempty hHM ε hε
    ((hερ.trans_le (costaBoundaryAtlasRadius_le hHM)).trans_le
      (costaPhysicalHoleFrontierRadius_le hHM))).to_subtype

end SteklovLean.Costa

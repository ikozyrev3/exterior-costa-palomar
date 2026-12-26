module

public import SteklovLean.Costa.ArticleRobinShiftedForm
public import SteklovLean.Costa.PhysicalHoleInteriorDensity

@[expose] public section

/-! Positive-semidefinite structure of the actual shifted Costa source form.
This uses the already proved energy coercivity and does not identify the form
with an operator through Green's formula. -/

noncomputable section
namespace SteklovLean.Costa

open MeasureTheory
open Set
open Filter Topology
open scoped NNReal

theorem costaPhysicalHoleFlatAreaMeasure_pos_of_open
    (ε : ℝ) {V : Set CostaParameterTorus}
    (hV : IsOpen V) (hVD : V ⊆ costaPhysicalHoleDomain ε)
    (hVne : V.Nonempty) :
    0 < costaPhysicalHoleFlatAreaMeasure ε (Subtype.val ⁻¹' V) := by
  let ι : CostaPhysicalHoleCarrier ε → CostaParameterTorus := fun q => q.val
  let hD : MeasurableSet (costaPhysicalHoleDomain ε) :=
    (costaPhysicalHoleDomain_isClosed ε).measurableSet
  let hEmb : MeasurableEmbedding ι :=
    MeasurableEmbedding.subtype_coe hD
  have hpre : MeasurableSet (ι ⁻¹' V) :=
    hV.measurableSet.preimage hEmb.measurable
  have himage : ι '' (ι ⁻¹' V) = V := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hx
      exact ⟨⟨x, hVD hx⟩, hx, rfl⟩
  have hmeasure :
      costaPhysicalHoleFlatAreaMeasure ε (ι ⁻¹' V) =
        costaTorusHaarProbability V := by
    change (costaTorusHaarProbability.restrict (costaPhysicalHoleDomain ε)).comap
      ι (ι ⁻¹' V) = _
    rw [Measure.comap_apply _ hEmb.injective hEmb.measurableSet_image' _
        hpre, himage]
    rw [Measure.restrict_apply hV.measurableSet]
    simp [Set.inter_eq_left.mpr hVD]
  change 0 < costaPhysicalHoleFlatAreaMeasure ε (ι ⁻¹' V)
  rw [hmeasure]
  exact hV.measure_pos costaTorusHaarProbability hVne

/-- If the flat H¹ energy vanishes, the actual weighted source reading and
hence the complete derivative-compatible source vanish. The proof uses the
positive Haar measure of every nonempty open subset of the genuine interior,
then the proved density of that interior in the physical-hole carrier. -/
theorem costaArticlePhysicalHoleH1Energy_eq_zero_iff_source_eq_zero
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    costaArticlePhysicalHoleH1Energy hHM ε hε α u = 0 ↔ u = 0 := by
  constructor
  · intro henergy
    let μ := costaPhysicalHoleFlatAreaMeasure ε
    let f := costaPhysicalHoleWeightedSourceValue hHM ε hε α u
    letI : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite ε
    have hfcont : Continuous f := by
      exact costaPhysicalHoleWeightedSourceValue_continuous hHM ε hε α u
    have hgradcont : Continuous (fun q : CostaPhysicalHoleCarrier ε =>
        ‖u.val.2.1 q‖) := (u.val.2.1).continuous.norm
    have hdencont : Continuous (costaArticlePhysicalHoleH1Density hHM ε hε α u) := by
      change Continuous (fun q => ‖u.val.2.1 q‖ ^ 2 + (f q) ^ 2)
      exact (hgradcont.pow 2).add (hfcont.pow 2)
    have hdenint : Integrable (costaArticlePhysicalHoleH1Density hHM ε hε α u) μ :=
      hdencont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdennonneg (q : CostaPhysicalHoleCarrier ε) :
        0 ≤ costaArticlePhysicalHoleH1Density hHM ε hε α u q := by
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hAEden :
        costaArticlePhysicalHoleH1Density hHM ε hε α u =ᵐ[μ] 0 := by
      apply (integral_eq_zero_iff_of_nonneg hdennonneg hdenint).mp
      simpa [costaArticlePhysicalHoleH1Energy, μ] using henergy
    have hAEf : f =ᵐ[μ] 0 := by
      filter_upwards [hAEden] with q hq
      have hq' : ‖u.val.2.1 q‖ ^ 2 + (f q) ^ 2 = 0 := by
        simpa [costaArticlePhysicalHoleH1Density, f] using hq
      have hsq : (f q) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (‖u.val.2.1 q‖)]
      exact (sq_nonpos_iff (f q)).mp hsq
    have hbad : μ {q | f q ≠ 0} = 0 := by
      rw [← ae_iff]
      exact hAEf
    have hzeroInterior (q : CostaPhysicalHoleCarrier ε)
        (hq : q.val ∈ interior (costaPhysicalHoleDomain ε)) : f q = 0 := by
      by_contra hqzero
      have hnhds : {r | f r ≠ 0} ∈ 𝓝 q := hfcont.continuousAt.eventually_ne hqzero
      obtain ⟨U, hUsub, hUopen, hqU⟩ := (mem_nhds_iff.mp hnhds)
      obtain ⟨V, hVopen, hpre⟩ := isOpen_induced_iff.mp hUopen
      have hqV : q.val ∈ V := by
        have : q ∈ U := hqU
        rw [← hpre] at this
        exact this
      have hqclosure : q.val ∈ closure (interior (costaPhysicalHoleDomain ε)) := by
        rw [costaPhysicalHoleDomain_closure_interior hHM ε hε hεnormal]
        exact q.property
      obtain ⟨x, hxV, hxInterior⟩ :=
        (mem_closure_iff_nhds.mp hqclosure) V (hVopen.mem_nhds hqV)
      let W : Set CostaParameterTorus := V ∩ interior (costaPhysicalHoleDomain ε)
      have hWopen : IsOpen W := hVopen.inter isOpen_interior
      have hWne : W.Nonempty := ⟨x, hxV, hxInterior⟩
      have hWdomain : W ⊆ costaPhysicalHoleDomain ε :=
        fun _ hx => interior_subset hx.2
      have hWbad : Subtype.val ⁻¹' W ⊆ {r | f r ≠ 0} := by
        intro r hr
        apply hUsub
        rw [← hpre]
        exact hr.1
      have hWpos := costaPhysicalHoleFlatAreaMeasure_pos_of_open
        ε hWopen hWdomain hWne
      have hWle : μ (Subtype.val ⁻¹' W) ≤ μ {r | f r ≠ 0} :=
        measure_mono hWbad
      rw [hbad] at hWle
      exact (not_lt_of_ge hWle) hWpos
    have hrange :
        Set.range (costaPhysicalHoleInteriorReading ε) ⊆ {q | f q = 0} := by
      rintro q ⟨z, rfl⟩
      exact hzeroInterior _ z.property
    have hzeroClosed : IsClosed {q | f q = 0} :=
      isClosed_eq hfcont continuous_const
    have hclosure : closure (Set.range (costaPhysicalHoleInteriorReading ε)) ⊆
        {q | f q = 0} := closure_minimal hrange hzeroClosed
    have hdense := costaPhysicalHoleInteriorReading_denseRange
      hHM ε hε hεnormal
    have hfzero : f = 0 := by
      ext q
      exact hclosure (hdense q)
    apply costaPhysicalHoleWeightedSource_value_injective hHM ε hε hεnormal α
    simpa [f, costaPhysicalHoleWeightedSourceValue] using hfzero
  · rintro rfl
    simp [costaArticlePhysicalHoleH1Energy, costaArticlePhysicalHoleH1Density]

/-- The article-coordinate flat H¹ energy is nonnegative on the genuine
physical-hole source carrier. -/
theorem costaArticlePhysicalHoleH1Energy_nonneg
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α) :
    0 ≤ costaArticlePhysicalHoleH1Energy hHM ε hε α u := by
  unfold costaArticlePhysicalHoleH1Energy costaArticlePhysicalHoleH1Density
  apply integral_nonneg
  intro q
  positivity

/-- The actual shifted source pairing is a positive-semidefinite real
bilinear form on the derivative-compatible physical-hole sources. -/
theorem costaArticlePhysicalHoleShiftedBilinForm_isPosSemidef
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (α : ℝ≥0) :
    (costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α).IsPosSemidef := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · intro u v
    exact costaArticlePhysicalHoleShiftedBilinForm_symm
      hHM ε hε hεatlas α u v
  · intro u
    calc
      0 ≤ costaArticlePhysicalHoleH1Energy hHM ε hε α u :=
        costaArticlePhysicalHoleH1Energy_nonneg hHM ε hε α u
      _ ≤ costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α u u :=
        costaArticlePhysicalHoleShiftedBilinForm_controls_h1
          hHM ε hε hεatlas α u

/-- Strict positivity of the actual shifted form on every nonzero source.
This is the positive-definite source-space input required before taking its
energy completion. -/
theorem costaArticlePhysicalHoleShiftedBilinForm_pos_of_ne_zero
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ε : ℝ) (hε : 0 < ε)
    (hεatlas : ε < costaBoundaryAtlasRadius hHM)
    (hεnormal : ε < costaBoundaryNormalRadius hHM)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hu : u ≠ 0) :
    0 < costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α u u := by
  have hnonneg :
      0 ≤ costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α u u :=
    (costaArticlePhysicalHoleShiftedBilinForm_isPosSemidef
      hHM ε hε hεatlas α).isNonneg.nonneg u
  have hne : costaArticlePhysicalHoleShiftedBilinForm
      hHM ε hε hεatlas α u u ≠ 0 := by
    intro hzero
    have hle : costaArticlePhysicalHoleH1Energy hHM ε hε α u ≤
        costaArticlePhysicalHoleShiftedBilinForm hHM ε hε hεatlas α u u :=
      costaArticlePhysicalHoleShiftedBilinForm_controls_h1
        hHM ε hε hεatlas α u
    rw [hzero] at hle
    have hH1 : costaArticlePhysicalHoleH1Energy hHM ε hε α u = 0 :=
      le_antisymm hle
        (costaArticlePhysicalHoleH1Energy_nonneg hHM ε hε α u)
    exact hu ((costaArticlePhysicalHoleH1Energy_eq_zero_iff_source_eq_zero
      hHM ε hε hεnormal α u).mp hH1)
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

end SteklovLean.Costa

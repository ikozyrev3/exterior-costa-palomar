module

public import SteklovLean.Costa.FlatTorusLocalMetric
public import SteklovLean.Costa.TorusHaarFundamentalCell

@[expose] public section

/-! Integrability and pairings of actual small-support torus periodizations. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set

lemma costaTorusHaar_integrable_iff_fundamentalCell {F : Type*} [NormedAddCommGroup F]
    (f : CostaParameterTorus → F) (a : ℝ) :
    Integrable f costaTorusHaarProbability ↔
      IntegrableOn (fun z ↦ f (costaTorusProjection z)) (costaPlaneFundamentalCell a) volume := by
  let g := fun x : UnitAddTorus (Fin 2) ↦ f (costaSquareTorusCoordinateHomeomorph.symm x)
  let S := {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc a (a + 1)}
  have hc := measurePreserving_costaSquareTorusCoordinates_symm.integrable_comp_emb
    costaSquareTorusCoordinateHomeomorph.symm.measurableEmbedding (g := f)
  have he := (UnitAddTorus.measurePreserving_equivPiIoc (fun _ : Fin 2 ↦ a)).symm.integrable_comp_emb
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 ↦ a)).symm.measurableEmbedding (g := g)
  have hp := Complex.volume_preserving_equiv_pi.integrableOn_comp_preimage
    Complex.measurableEquivPi.measurableEmbedding
    (f := fun x ↦ f (costaTorusProjection (Complex.measurableEquivPi.symm x))) (s := S)
  calc
    _ ↔ Integrable g (volume : Measure (UnitAddTorus (Fin 2))) := by
      simpa [g, Function.comp_def, costaSquareCircleHaarProbability, volume, AddCircle.haarAddCircle] using hc.symm
    _ ↔ IntegrableOn (fun x : Fin 2 → ℝ ↦ g (fun i ↦ (x i : UnitAddCircle))) S volume := by
      rw [integrableOn_iff_comap_subtypeVal (MeasurableSet.univ_pi' (fun _ ↦ measurableSet_Ioc))]
      simpa [Function.comp_def, UnitAddTorus.coe_symm_measurableEquivPiIoc, volume, AddCircle.haarAddCircle] using! he.symm
    _ ↔ IntegrableOn (fun x : Fin 2 → ℝ ↦
        f (costaTorusProjection (Complex.measurableEquivPi.symm x))) S volume := by
      dsimp only [g]
      simp_rw [costaTorusCoordinates_inverse_pi]
    _ ↔ _ := by
      simpa only [costaPlaneFundamentalCell, S, Function.comp_def, Set.preimage_setOf_eq,
        Complex.measurableEquivPi.symm_apply_apply] using hp.symm

lemma costaTorusPeriodization_integrable_small_support (f : ℂ → ℝ)
    (hf : ∀ w, 1 / 4 < ‖w‖ → f w = 0) (hfi : Integrable f volume) :
    Integrable (costaTorusPeriodization f) costaTorusHaarProbability := by
  rw [costaTorusHaar_integrable_iff_fundamentalCell _ (-(1 / 2))]
  apply (hfi.integrableOn).congr_fun _ (costaPlaneFundamentalCell_measurable _)
  intro z hz
  dsimp only
  rw [costaTorusPeriodization_coe]
  exact (costaLatticePeriodization_eq_on_centered_cell f hf z hz).symm

lemma costaTorusPeriodization_mul (f : ℂ → ℝ) (g : CostaParameterTorus → ℝ) :
    costaTorusPeriodization (fun z ↦ f z * g (costaTorusProjection z)) =
      fun q ↦ costaTorusPeriodization f q * g q := by
  funext q
  induction q using Quotient.inductionOn with
  | _ z =>
    change (∑' l : squareLattice, f (z + l) * g (costaTorusProjection (z + l))) =
      (∑' l : squareLattice, f (z + l)) * g (costaTorusProjection z)
    simp_rw [costaTorusProjection_add_period]
    exact tsum_mul_right

lemma costaTorusPeriodization_integral_pair_small_support (f : ℂ → ℝ)
    (hf : ∀ w, 1 / 4 < ‖w‖ → f w = 0) (g : CostaParameterTorus → ℝ) :
    (∫ q, costaTorusPeriodization f q * g q ∂costaTorusHaarProbability) =
      ∫ z : ℂ, f z * g (costaTorusProjection z) := by
  rw [← costaTorusPeriodization_mul]
  apply costaTorusPeriodization_integral_small_support
  intro z hz
  rw [hf z hz, zero_mul]

/-- Unfold a periodized pairing in any injectivity disk of radius `1/4`.
The center is arbitrary: Haar translation invariance moves the fundamental
cell to that disk, while the square-lattice gap suppresses every nontrivial
translate there. -/
lemma costaTorusPeriodization_integral_pair_centered_small_support (f : ℂ → ℝ)
    (c : ℂ) (hf : ∀ w, 1 / 4 < ‖w - c‖ → f w = 0)
    (g : CostaParameterTorus → ℝ) :
    (∫ q, costaTorusPeriodization f q * g q ∂costaTorusHaarProbability) =
      ∫ z : ℂ, f z * g (costaTorusProjection z) := by
  let C := costaPlaneFundamentalCell (-(1 / 2))
  let F : ℂ → ℝ := fun z => f z * g (costaTorusProjection z)
  have hshift :
      (∫ q, costaTorusPeriodization f q * g q ∂costaTorusHaarProbability) =
        ∫ q, costaTorusPeriodization f (q + costaTorusProjection c) *
          g (q + costaTorusProjection c) ∂costaTorusHaarProbability := by
    calc
      _ = ∫ q, costaTorusPeriodization f (costaTorusProjection c + q) *
          g (costaTorusProjection c + q) ∂costaTorusHaarProbability :=
        (integral_add_left_eq_self
          (fun q : CostaParameterTorus => costaTorusPeriodization f q * g q)
          (costaTorusProjection c)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with q
        rw [add_comm (costaTorusProjection c) q]
  calc
    _ = ∫ z in C,
        costaTorusPeriodization f (costaTorusProjection (z + c)) *
          g (costaTorusProjection (z + c)) := by
      rw [hshift]
      exact costaTorusHaar_integral_fundamentalCell
        (fun q => costaTorusPeriodization f (q + costaTorusProjection c) *
          g (q + costaTorusProjection c)) (-(1 / 2))
    _ = ∫ z in C, F (z + c) := by
      apply setIntegral_congr_fun (costaPlaneFundamentalCell_measurable _)
      intro z hz
      dsimp only [F]
      rw [show costaTorusProjection (z + c) =
          costaTorusProjection z + costaTorusProjection c by
            simp [costaTorusProjection]]
      have hp : costaTorusPeriodization f (costaTorusProjection (z + c)) = f (z + c) := by
        rw [costaTorusPeriodization_coe]
        change (∑' l : squareLattice, f (z + c + l)) = f (z + c)
        rw [tsum_eq_single (0 : squareLattice)]
        · simp
        · intro l hl
          apply hf
          have he : (z + c + (l : ℂ)) - c = z + l := by abel
          rw [he]
          exact lt_of_lt_of_le (by norm_num) (costaSquareLattice_translate_norm_ge_half z hz l hl)
      rw [show costaTorusProjection z + costaTorusProjection c =
          costaTorusProjection (z + c) by simp [costaTorusProjection], hp]
    _ = ∫ z, F (z + c) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      dsimp only [F]
      by_cases hnorm : ‖z‖ ≤ 1 / 4
      · exact False.elim (hz (costaPlaneFundamentalCell_contains_small_disk z hnorm))
      · have hz' : 1 / 4 < ‖z‖ := lt_of_not_ge hnorm
        rw [hf (z + c) (by simpa using hz'), zero_mul]
    _ = ∫ z, F z := by
      calc
        _ = ∫ z, F (c + z) := by
          apply integral_congr_ae
          filter_upwards [] with z
          congr 1
          exact add_comm z c
        _ = _ := integral_add_left_eq_self F c
    _ = _ := by rfl

/-- Periodizing the indicator of a subset of a radius-`1/4` chart gives the
indicator of its quotient image. Injectivity on the chart ensures that each
quotient point receives at most one nonzero lattice translate. -/
lemma costaTorusPeriodization_indicator_of_subset_quarter_ball {s : Set ℂ}
    (c : ℂ) (hs : s ⊆ Metric.ball c (1 / 4 : ℝ)) :
    costaTorusPeriodization (s.indicator (fun _ : ℂ => (1 : ℝ))) =
      (costaTorusProjection '' s).indicator (fun _ : CostaParameterTorus => (1 : ℝ)) := by
  funext q
  induction q using Quotient.inductionOn with
  | _ z =>
    change (∑' l : squareLattice,
        s.indicator (fun _ : ℂ => (1 : ℝ)) (z + l)) =
      (costaTorusProjection '' s).indicator
        (fun _ : CostaParameterTorus => (1 : ℝ)) (costaTorusProjection z)
    by_cases hq : costaTorusProjection z ∈
        costaTorusProjection '' s
    · obtain ⟨w, hw, hwp⟩ := hq
      have hq' : costaTorusProjection z ∈
          costaTorusProjection '' s := ⟨w, hw, hwp⟩
      have hl : w - z ∈ squareLattice :=
        QuotientAddGroup.eq_iff_sub_mem.mp hwp
      let l₀ : squareLattice := ⟨w - z, hl⟩
      have he : z + (l₀ : ℂ) = w := by
        dsimp [l₀]
        abel
      have hzero : ∀ l : squareLattice, l ≠ l₀ →
          s.indicator (fun _ : ℂ => (1 : ℝ)) (z + l) = 0 := by
        intro l hne
        have hnot : z + (l : ℂ) ∉ s := by
          intro hmem
          have hmemBall := hs hmem
          have hproj : costaTorusProjection (z + (l : ℂ)) = costaTorusProjection w := by
            rw [costaTorusProjection_add_period, hwp]
          have hzEq := costaTorusProjection_injOn_quarter_ball c hmemBall (hs hw) hproj
          apply hne
          apply Subtype.ext
          calc
            (l : ℂ) = z + (l : ℂ) - z := by ring
            _ = w - z := by rw [hzEq]
        exact Set.indicator_of_notMem hnot _
      rw [tsum_eq_single l₀ hzero]
      rw [Set.indicator_of_mem hq', he, Set.indicator_of_mem hw]
    · have hzero : ∀ l : squareLattice,
          s.indicator (fun _ : ℂ => (1 : ℝ)) (z + l) = 0 := by
        intro l
        have hnot : z + (l : ℂ) ∉ s := by
          intro hmem
          exact hq ⟨z + (l : ℂ), hmem, costaTorusProjection_add_period z l⟩
        exact Set.indicator_of_notMem hnot _
      rw [tsum_eq_single (0 : squareLattice) (fun l hl => hzero l)]
      have hzero0 :
          s.indicator (fun _ : ℂ => (1 : ℝ)) z = 0 := by
        simpa using hzero 0
      rw [Submodule.coe_zero, add_zero, hzero0, Set.indicator_of_notMem hq]


/-- A radius-`1/4` quotient chart preserves Euclidean volume on every
measurable subset. The proof identifies its indicator periodization and
unfolds the resulting pairing against the constant function. -/
lemma costaTorusProjection_measure_image_of_subset_quarter_ball {s : Set ℂ}
    (c : ℂ) (hs : s ⊆ Metric.ball c (1 / 4 : ℝ)) (hsm : MeasurableSet s) :
    costaTorusHaarProbability (costaTorusProjection '' s) = volume s := by
  let B : Type := Metric.ball c (1 / 4 : ℝ)
  let e : B → CostaParameterTorus := fun z => costaTorusProjection z.val
  have heiso : Isometry e := isometry_costaTorusProjection_quarter_ball c
  have hproj : IsOpenMap costaTorusProjection := by
    change IsOpenMap (fun z : ℂ => (z : CostaParameterTorus))
    exact QuotientAddGroup.isOpenMap_coe
  have heopen : IsOpenMap e := by
    change IsOpenMap (fun z : B => costaTorusProjection z.val)
    exact hproj.comp Metric.isOpen_ball.isOpenMap_subtype_val
  have he : MeasurableEmbedding e := by
    exact (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      heiso.continuous heiso.injective heopen).measurableEmbedding
  let t : Set B := {z | (z : ℂ) ∈ s}
  have htm : MeasurableSet t := hsm.preimage measurable_subtype_coe
  have himage : e '' t = costaTorusProjection '' s := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.val, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hs hz⟩, hz, rfl⟩
  have him : MeasurableSet (costaTorusProjection '' s) := by
    rw [← himage]
    exact he.measurableSet_image' htm
  have hpair := costaTorusPeriodization_integral_pair_centered_small_support
    (fun z : ℂ => s.indicator (fun _ => (1 : ℝ)) z) c
    (by
      intro z hz
      apply Set.indicator_of_notMem
      intro hmem
      have hball := hs hmem
      rw [Metric.mem_ball, dist_eq_norm] at hball
      linarith)
    (fun _ : CostaParameterTorus => (1 : ℝ))
  rw [costaTorusPeriodization_indicator_of_subset_quarter_ball c hs] at hpair
  have hreal :
      (costaTorusHaarProbability (costaTorusProjection '' s)).toReal =
        (volume s).toReal := by
    have hpair' :
        (∫ q, (costaTorusProjection '' s).indicator
          (fun _ : CostaParameterTorus => (1 : ℝ)) q ∂costaTorusHaarProbability) =
        ∫ z : ℂ, s.indicator (fun _ : ℂ => (1 : ℝ)) z := by
      simpa using hpair
    change costaTorusHaarProbability.real (costaTorusProjection '' s) = volume.real s
    rw [← integral_indicator_one him, ← integral_indicator_one hsm]
    exact hpair'
  have hvol : volume s < ⊤ := by
    calc
      volume s ≤ volume (Metric.ball c (1 / 4 : ℝ)) := measure_mono hs
      _ < ⊤ := measure_ball_lt_top
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hvol.ne).mp hreal

/-- The quotient chart pushes restricted Euclidean volume to the restriction
of normalized Haar measure on its image. This is the measure-level adapter
for transferring local L2 classes between the two carriers. -/
lemma costaTorusProjection_measurePreserving_quarter_ball (c : ℂ) :
    MeasurePreserving costaTorusProjection
      (volume.restrict (Metric.ball c (1 / 4 : ℝ)))
      (costaTorusHaarProbability.restrict
        (costaTorusProjection '' Metric.ball c (1 / 4 : ℝ))) := by
  have hp : Measurable costaTorusProjection :=
    (QuotientAddGroup.continuous_mk : Continuous costaTorusProjection).measurable
  constructor
  · exact hp
  · apply Measure.ext
    intro A hA
    let s := Metric.ball c (1 / 4 : ℝ) ∩ costaTorusProjection ⁻¹' A
    have hs : s ⊆ Metric.ball c (1 / 4 : ℝ) := fun _ hz => hz.1
    have hsm : MeasurableSet s :=
      measurableSet_ball.inter (hA.preimage hp)
    have himage : costaTorusProjection '' s =
        (costaTorusProjection '' Metric.ball c (1 / 4 : ℝ)) ∩ A := by
      ext q
      constructor
      · rintro ⟨z, ⟨hzball, hzA⟩, rfl⟩
        exact ⟨⟨z, hzball, rfl⟩, hzA⟩
      · rintro ⟨⟨z, hzball, rfl⟩, hqA⟩
        exact ⟨z, ⟨hzball, hqA⟩, rfl⟩
    calc
      ((volume.restrict (Metric.ball c (1 / 4 : ℝ))).map costaTorusProjection) A
          = volume s := by
              rw [Measure.map_apply hp hA, Measure.restrict_apply (hA.preimage hp)]
              simp [s, Set.inter_comm]
      _ = costaTorusHaarProbability (costaTorusProjection '' s) := by
            symm
            exact costaTorusProjection_measure_image_of_subset_quarter_ball c hs hsm
      _ = costaTorusHaarProbability
            ((costaTorusProjection '' Metric.ball c (1 / 4 : ℝ)) ∩ A) := by
            rw [himage]
      _ = (costaTorusHaarProbability.restrict
            (costaTorusProjection '' Metric.ball c (1 / 4 : ℝ))) A := by
            rw [Measure.restrict_apply hA]
            congr 1
            exact Set.inter_comm _ _

lemma costaTorusPeriodization_integrable_pair_small_support (f : ℂ → ℝ)
    (hf : ∀ w, 1 / 4 < ‖w‖ → f w = 0) (g : CostaParameterTorus → ℝ)
    (hfg : Integrable (fun z ↦ f z * g (costaTorusProjection z)) volume) :
    Integrable (fun q ↦ costaTorusPeriodization f q * g q) costaTorusHaarProbability := by
  rw [← costaTorusPeriodization_mul]
  apply costaTorusPeriodization_integrable_small_support _ _ hfg
  intro z hz
  rw [hf z hz, zero_mul]

lemma costaTorusLocalLogPotential_integrable :
    Integrable costaTorusLocalLogPotential costaTorusHaarProbability :=
  costaTorusPeriodization_integrable_small_support _
    (fun z hz ↦ costaPlaneLocalizedLogPotential_zero_outside z hz.le)
    costaPlaneLocalizedLogPotential_integrable

end SteklovLean.Costa

module

public import SteklovLean.Costa.PeriodicLogParametrix
public import SteklovLean.Costa.SquareTorusHaarFourier

@[expose] public section

/-! Exact transfer between actual torus probability Haar measure and a unit square in C. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set

def costaPlaneFundamentalCell (a : ℝ) : Set ℂ :=
  {z | ∀ i : Fin 2, Complex.measurableEquivPi z i ∈ Ioc a (a + 1)}

lemma costaPlaneFundamentalCell_mem (a : ℝ) (z : ℂ) :
    z ∈ costaPlaneFundamentalCell a ↔ z.re ∈ Ioc a (a + 1) ∧ z.im ∈ Ioc a (a + 1) := by
  simp [costaPlaneFundamentalCell, Complex.measurableEquivPi_apply, Fin.forall_fin_two]

lemma costaPlaneFundamentalCell_measurable (a : ℝ) : MeasurableSet (costaPlaneFundamentalCell a) :=
  (MeasurableSet.univ_pi' (fun _ : Fin 2 ↦ measurableSet_Ioc)).preimage
    Complex.measurableEquivPi.measurable

lemma costaTorusCoordinates_inverse_pi (x : Fin 2 → ℝ) :
    costaSquareTorusCoordinateHomeomorph.symm (fun i ↦ (x i : UnitAddCircle)) =
      costaTorusProjection (Complex.measurableEquivPi.symm x) := by
  apply costaSquareTorusCoordinateHomeomorph.injective
  rw [costaSquareTorusCoordinateHomeomorph.apply_symm_apply]
  change (fun i ↦ (x i : UnitAddCircle)) =
    costaPlaneUnitTorusCoordinates (Complex.measurableEquivPi.symm x)
  ext i
  fin_cases i <;> simp [costaPlaneUnitTorusCoordinates, Complex.measurableEquivPi_symm_apply]

lemma costaTorusHaar_integral_fundamentalCell {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : CostaParameterTorus → F) (a : ℝ) :
    (∫ q, f q ∂costaTorusHaarProbability) =
      ∫ z in costaPlaneFundamentalCell a, f (costaTorusProjection z) := by
  have hc := measurePreserving_costaSquareTorusCoordinates_symm.integral_comp
    costaSquareTorusCoordinateHomeomorph.symm.measurableEmbedding f
  have hpre := UnitAddTorus.integral_preimage
    (fun x ↦ f (costaSquareTorusCoordinateHomeomorph.symm x)) (fun _ : Fin 2 ↦ a)
  have hplane := Complex.volume_preserving_equiv_pi.setIntegral_preimage_emb
    Complex.measurableEquivPi.measurableEmbedding
    (fun x ↦ f (costaTorusProjection (Complex.measurableEquivPi.symm x)))
    {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc a (a + 1)}
  calc
    _ = ∫ x : UnitAddTorus (Fin 2), f (costaSquareTorusCoordinateHomeomorph.symm x) := by
      simpa [costaSquareCircleHaarProbability, volume, AddCircle.haarAddCircle] using hc.symm
    _ = ∫ x in {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc a (a + 1)},
        f (costaSquareTorusCoordinateHomeomorph.symm (fun i ↦ (x i : UnitAddCircle))) := by
      simpa [volume, AddCircle.haarAddCircle] using hpre
    _ = ∫ x in {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc a (a + 1)},
        f (costaTorusProjection (Complex.measurableEquivPi.symm x)) := by
      simp_rw [costaTorusCoordinates_inverse_pi]
    _ = _ := by
      simpa only [costaPlaneFundamentalCell, Set.preimage_setOf_eq,
        Complex.measurableEquivPi.symm_apply_apply] using hplane.symm

lemma costaPlaneFundamentalCell_contains_small_disk (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) :
    z ∈ costaPlaneFundamentalCell (-(1 / 2)) := by
  rw [costaPlaneFundamentalCell_mem]
  have hr := Complex.abs_re_le_norm z
  have hi := Complex.abs_im_le_norm z
  rcases abs_le.mp (hr.trans hz) with ⟨hrlo, hrhi⟩
  rcases abs_le.mp (hi.trans hz) with ⟨hilo, hihi⟩
  constructor <;> constructor <;> linarith

lemma costaSquareLattice_translate_norm_ge_half (z : ℂ)
    (hz : z ∈ costaPlaneFundamentalCell (-(1 / 2))) (l : squareLattice) (hl : l ≠ 0) :
    1 / 2 ≤ ‖z + l‖ := by
  by_contra h
  have hnorm : ‖z + l‖ < 1 / 2 := lt_of_not_ge h
  obtain ⟨m, n, he⟩ := PeriodPair.mem_lattice.mp l.property
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [squarePeriods] at hr hi
  have hzr := (costaPlaneFundamentalCell_mem _ z).mp hz
  have hmr := (Complex.abs_re_le_norm (z + l)).trans_lt hnorm
  have hnr := (Complex.abs_im_le_norm (z + l)).trans_lt hnorm
  rw [Complex.add_re, ← hr] at hmr
  rw [Complex.add_im, ← hi] at hnr
  rcases abs_lt.mp hmr with ⟨hmrlo, hmrhi⟩
  rcases abs_lt.mp hnr with ⟨hnrlo, hnrhi⟩
  have hmlo : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith [hzr.1.2])
  have hmhi : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith [hzr.1.1])
  have hnlo : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith [hzr.2.2])
  have hnhi : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hzr.2.1])
  have hm : m = 0 := by omega
  have hn : n = 0 := by omega
  apply hl
  apply Subtype.ext
  simpa only [hm, hn, Int.cast_zero, zero_mul, zero_add] using! he.symm

lemma costaLatticePeriodization_eq_on_centered_cell (f : ℂ → ℝ)
    (hf : ∀ w, 1 / 4 < ‖w‖ → f w = 0) (z : ℂ)
    (hz : z ∈ costaPlaneFundamentalCell (-(1 / 2))) : costaLatticePeriodization f z = f z := by
  have h : (∑' l : squareLattice, f (z + l)) = f (z + (0 : squareLattice)) := by
    apply tsum_eq_single
    intro l hl
    exact hf _ (by linarith [costaSquareLattice_translate_norm_ge_half z hz l hl])
  simpa only [costaLatticePeriodization, Submodule.coe_zero, add_zero] using h

lemma costaTorusPeriodization_integral_small_support (f : ℂ → ℝ)
    (hf : ∀ w, 1 / 4 < ‖w‖ → f w = 0) :
    (∫ q, costaTorusPeriodization f q ∂costaTorusHaarProbability) = ∫ z : ℂ, f z := by
  rw [costaTorusHaar_integral_fundamentalCell _ (-(1 / 2))]
  calc
    _ = ∫ z in costaPlaneFundamentalCell (-(1 / 2)), f z := by
      apply setIntegral_congr_fun (costaPlaneFundamentalCell_measurable _)
      intro z hz
      dsimp only
      rw [costaTorusPeriodization_coe]
      exact costaLatticePeriodization_eq_on_centered_cell f hf z hz
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      apply hf
      by_contra hn
      exact hz (costaPlaneFundamentalCell_contains_small_disk z (le_of_not_gt hn))

lemma costaTorusLocalLogResidual_integrable :
    Integrable costaTorusLocalLogResidual costaTorusHaarProbability :=
  costaTorusLocalLogResidual_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma costaTorusLocalLogResidual_integral :
    (∫ q, costaTorusLocalLogResidual q ∂costaTorusHaarProbability) = -1 := by
  change (∫ q, costaTorusPeriodization costaPlaneLogResidual q ∂costaTorusHaarProbability) = _
  rw [costaTorusPeriodization_integral_small_support _ costaPlaneLogResidual_zero_outside,
    costaPlaneLogResidual_integral]

end SteklovLean.Costa

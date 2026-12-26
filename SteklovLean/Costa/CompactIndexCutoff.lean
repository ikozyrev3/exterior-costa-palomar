module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Costa.ArticleConformalArea
public import SteklovLean.Costa.PlaneCutoff

@[expose] public section

/-!
# Cut-off functions at the ends of the Costa surface

Smooth functions on the torus which vanish near the three punctures, equal one
off a set of small area, and have small Dirichlet energy.
-/

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter Topology Manifold Metric
open scoped ContDiff Manifold ENNReal NNReal
local notation "J" => 𝓘(ℝ, ℂ)
local notation "T" => CostaParameterTorus
local notation "π₀" => costaTorusProjection
local notation "ν" => costaTorusHaarProbability
set_option maxHeartbeats 1000000

theorem costaTorus_continuous_of_cover {f : T → ℝ} (h : Continuous (f ∘ π₀)) : Continuous f :=
  (isCoveringMap_costaTorusProjection.isQuotientMap QuotientAddGroup.mk_surjective).continuous_iff.mpr h

theorem costaTorus_contMDiff_of_cover {f : T → ℝ} (h : ContDiff ℝ ∞ (f ∘ π₀)) :
    ContMDiff J 𝓘(ℝ, ℝ) ∞ f := by
  intro q
  refine contMDiffAt_iff.mpr ⟨(costaTorus_continuous_of_cover h.continuous).continuousAt, ?_⟩
  have h1 := h.contDiffAt (x := Quotient.out q)
  apply ContDiffAt.contDiffWithinAt
  convert! h1 using 1
  · funext w
    change f ((costaTorusChart q).symm w) = _
    rw [costaTorusChart_symm]
    rfl
  · exact costaTorusChart_apply q

/-- The gradient on the cover, as a function on the torus. -/
theorem costaTorus_fderiv_lift {f : T → ℝ} {q : T} {z : ℂ} (h : π₀ z = q) :
    fderiv ℝ (f ∘ π₀) (Quotient.out q) = fderiv ℝ (f ∘ π₀) z := by
  have hm : Quotient.out q - z ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp ((Quotient.out_eq q).trans h.symm)
  have hp (y : ℂ) : (f ∘ π₀) (y + (Quotient.out q - z)) = (f ∘ π₀) y :=
    congrArg f (QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using hm))
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := f ∘ π₀) (x := z) (Quotient.out q - z)
  rw [show z + (Quotient.out q - z) = Quotient.out q by ring] at h1
  rw [← h1]
  exact congrArg (fun g => fderiv ℝ g z) (funext hp)

theorem costaTorus_fderiv_continuous {f : T → ℝ} (h : ContDiff ℝ 1 (f ∘ π₀)) :
    Continuous fun q : T => fderiv ℝ (f ∘ π₀) (Quotient.out q) := by
  refine (isCoveringMap_costaTorusProjection.isQuotientMap QuotientAddGroup.mk_surjective).continuous_iff.mpr ?_
  refine (h.continuous_fderiv (by norm_num)).congr fun z => ?_
  exact (costaTorus_fderiv_lift rfl).symm

/-- Data of a cut-off function which costs at most `κ`. -/
structure CostaSmallCutoff (P : Set T) (κ : ℝ) where
  η : T → ℝ
  S : Set T
  smooth : ContDiff ℝ ∞ (η ∘ π₀)
  range : ∀ q, 0 ≤ η q ∧ η q ≤ 1
  zero : ∀ p ∈ P, η =ᶠ[𝓝 p] fun _ => 0
  closed : IsClosed S
  one : ∀ q ∉ S, η q = 1
  area : Measure.real ν S ≤ κ
  energy : ∫ q, ‖fderiv ℝ (η ∘ π₀) (Quotient.out q)‖^2 ∂ν ≤ κ

theorem exists_costaSmallCutoff_point (c : ℂ) {κ : ℝ} (hκ : 0 < κ) :
    Nonempty (CostaSmallCutoff {π₀ c} κ) := by
  classical
  obtain ⟨r, hr, hr1, hrκ⟩ : ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧ Real.pi * r^2 ≤ κ := by
    refine ⟨min (1/8) (Real.sqrt (κ/Real.pi)), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    calc _ ≤ Real.pi * (Real.sqrt (κ/Real.pi))^2 := by gcongr; exact min_le_right _ _
      _ = κ := by rw [Real.sq_sqrt (by positivity)]; field_simp
  obtain ⟨χ, hχs, hχ01, hχ0, hχ1, hχi, hχe⟩ := exists_small_energy_cutoff hr hκ
  let S : Set T := π₀ '' closedBall c r
  have hcont : Continuous π₀ := isCoveringMap_costaTorusProjection.continuous
  have hSc : IsCompact S := (isCompact_closedBall c r).image hcont
  let η : T → ℝ := fun q =>
    if h : ∃ z ∈ ball c (1/4 : ℝ), π₀ z = q then χ (h.choose - c) else 1
  have hη {y : ℂ} (hy : y ∈ ball c (1/4 : ℝ)) : η (π₀ y) = χ (y - c) := by
    have h : ∃ z ∈ ball c (1/4 : ℝ), π₀ z = π₀ y := ⟨y, hy, rfl⟩
    have h2 := costaTorusProjection_injOn_quarter_ball c h.choose_spec.1 hy h.choose_spec.2
    simp only [η, dite_eq_left h, h2]
  have hη1 {q : T} (hq : q ∉ S) : η q = 1 := by
    by_cases h : ∃ z ∈ ball c (1/4 : ℝ), π₀ z = q
    · obtain ⟨z, hz, rfl⟩ := h
      rw [hη hz]
      refine hχ1 _ (le_of_not_ge fun h2 => hq ⟨z, ?_, rfl⟩)
      rwa [mem_closedBall, dist_eq_norm]
    · simp only [η, dite_eq_right h]
  have hgerm {y : ℂ} (hy : y ∈ ball c (1/4 : ℝ)) : η ∘ π₀ =ᶠ[𝓝 y] fun w => χ (w - c) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with w hw using hη hw
  have hχc : ContDiff ℝ ∞ fun w => χ (w - c) := hχs.comp (contDiff_id.sub contDiff_const)
  have hsm : ContDiff ℝ ∞ (η ∘ π₀) := by
    refine contDiff_iff_contDiffAt.mpr fun w => ?_
    by_cases hw : π₀ w ∈ S
    · obtain ⟨y, hy, hyw⟩ := hw
      have hm : y - w ∈ squareLattice := QuotientAddGroup.eq_iff_sub_mem.mp hyw
      have hyb : y ∈ ball c (1/4 : ℝ) := closedBall_subset_ball hr1 hy
      have h1 : ContDiffAt ℝ ∞ (η ∘ π₀) (w + (y - w)) := by
        rw [add_sub_cancel]; exact hχc.contDiffAt.congr_of_eventuallyEq (hgerm hyb)
      have h2 : ContDiffAt ℝ ∞ ((η ∘ π₀) ∘ fun x => x + (y - w)) w :=
        h1.comp w (contDiffAt_id.add contDiffAt_const)
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      exact congrArg η (QuotientAddGroup.eq_iff_sub_mem.mpr (by
        simpa using squareLattice.neg_mem hm))
    · have h1 : η ∘ π₀ =ᶠ[𝓝 w] fun _ => 1 := by
        filter_upwards [hcont.continuousAt.eventually_mem (hSc.isClosed.isOpen_compl.mem_nhds hw)]
          with x hx using hη1 hx
      exact contDiffAt_const.congr_of_eventuallyEq h1
  refine ⟨⟨η, S, hsm, ?_, ?_, hSc.isClosed, fun q hq => hη1 hq, ?_, ?_⟩⟩
  · intro q
    by_cases h : ∃ z ∈ ball c (1/4 : ℝ), π₀ z = q
    · obtain ⟨z, hz, rfl⟩ := h
      rw [hη hz]; exact hχ01 _
    · simp only [η, dite_eq_right h]; norm_num
  · rintro p rfl
    have h1 : ∀ᶠ w in 𝓝 c, χ (w - c) = 0 := by
      have : Tendsto (fun w => w - c) (𝓝 c) (𝓝 0) := by
        simpa using (continuous_id.sub continuous_const).tendsto (x := c) (f := fun w : ℂ => w - c)
      exact this.eventually hχ0
    have h2 : ∀ᶠ w in 𝓝 c, η (π₀ w) = 0 := by
      filter_upwards [h1, hgerm (mem_ball_self (by norm_num : (0:ℝ) < 1/4))] with w a b
      exact b.trans a
    have h3 : map π₀ (𝓝 c) = 𝓝 (π₀ c) := isLocalHomeomorph_costaTorusProjection.map_nhds_eq c
    change ∀ᶠ q in 𝓝 (π₀ c), η q = 0
    rw [← h3]; exact h2
  all_goals have hmp := costaArticle_flat_patch_projection (isCompact_closedBall c r) c (closedBall_subset_ball hr1)
  · have h := hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h
    rw [measureReal_def, ← h, Complex.volume_closedBall]
    refine le_trans (le_of_eq ?_) hrκ
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  · let N : T → ℝ := fun q => ‖fderiv ℝ (η ∘ π₀) (Quotient.out q)‖^2
    have hNc : Continuous N := (costaTorus_fderiv_continuous (hsm.of_le (by simp))).norm.pow 2
    have hN0 : ∀ q ∉ S, N q = 0 := by
      intro q hq
      have h1 : η ∘ π₀ =ᶠ[𝓝 (Quotient.out q)] fun _ => 1 := by
        have hq' : π₀ (Quotient.out q) ∈ Sᶜ := by
          rw [show π₀ (Quotient.out q) = q from Quotient.out_eq q]; exact hq
        filter_upwards [hcont.continuousAt.eventually_mem (hSc.isClosed.isOpen_compl.mem_nhds hq')]
          with x hx using hη1 hx
      simp [N, h1.fderiv_eq]
    have hNχ : ∀ y ∈ closedBall c r, N (π₀ y) = ‖fderiv ℝ χ (y - c)‖^2 := by
      intro y hy
      simp only [N]
      rw [costaTorus_fderiv_lift rfl, (hgerm (closedBall_subset_ball hr1 hy)).fderiv_eq,
        show (fun w => χ (w - c)) = fun w => χ (w + -c) by simp only [sub_eq_add_neg],
        fderiv_comp_add_right, ← sub_eq_add_neg]
    change ∫ q, N q ∂ν ≤ κ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hN0, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable hNc.aestronglyMeasurable,
      setIntegral_congr_fun measurableSet_closedBall hNχ]
    have hi : Integrable fun y : ℂ => ‖fderiv ℝ χ (y - c)‖^2 := hχi.comp_sub_right c
    refine (setIntegral_le_integral hi (Eventually.of_forall fun y => sq_nonneg _)).trans ?_
    rw [integral_sub_right_eq_self (fun y : ℂ => ‖fderiv ℝ χ y‖^2) c]
    exact hχe.le

theorem CostaSmallCutoff.integrable {P : Set T} {κ : ℝ} (a : CostaSmallCutoff P κ) :
    Integrable (fun q => ‖fderiv ℝ (a.η ∘ π₀) (Quotient.out q)‖^2) ν :=
  ((costaTorus_fderiv_continuous (a.smooth.of_le (by simp))).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The product of two cut-off functions. -/
def CostaSmallCutoff.mul {P P' : Set T} {κ κ' : ℝ} (a : CostaSmallCutoff P κ)
    (b : CostaSmallCutoff P' κ') : CostaSmallCutoff (P ∪ P') (2*κ + 2*κ') where
  η := fun q => a.η q * b.η q
  S := a.S ∪ b.S
  smooth := a.smooth.mul b.smooth
  range q := ⟨mul_nonneg (a.range q).1 (b.range q).1,
    (mul_le_of_le_one_left (b.range q).1 (a.range q).2).trans (b.range q).2⟩
  zero p hp := by
    rcases hp with hp | hp
    · filter_upwards [a.zero p hp] with q hq; rw [hq, zero_mul]
    · filter_upwards [b.zero p hp] with q hq; rw [hq, mul_zero]
  closed := a.closed.union b.closed
  one q hq := by
    rw [a.one q fun h => hq (Or.inl h), b.one q fun h => hq (Or.inr h), one_mul]
  area := by
    have h := measureReal_union_le (μ := ν) a.S b.S
    have h1 := a.area
    have h2 := b.area
    have h3 := measureReal_nonneg (μ := ν) (s := a.S)
    have h4 := measureReal_nonneg (μ := ν) (s := b.S)
    linarith
  energy := by
    have h : ∀ q : T, ‖fderiv ℝ ((fun q => a.η q * b.η q) ∘ π₀) (Quotient.out q)‖^2 ≤
        2 * ‖fderiv ℝ (a.η ∘ π₀) (Quotient.out q)‖^2 +
          2 * ‖fderiv ℝ (b.η ∘ π₀) (Quotient.out q)‖^2 := by
      intro q
      let z := Quotient.out q
      have hd : fderiv ℝ ((fun q => a.η q * b.η q) ∘ π₀) z =
          (a.η ∘ π₀) z • fderiv ℝ (b.η ∘ π₀) z + (b.η ∘ π₀) z • fderiv ℝ (a.η ∘ π₀) z :=
        fderiv_fun_mul (a.smooth.differentiable (by simp) z) (b.smooth.differentiable (by simp) z)
      change ‖fderiv ℝ ((fun q => a.η q * b.η q) ∘ π₀) z‖^2 ≤ _
      rw [hd]
      have h1 : ‖(a.η ∘ π₀) z • fderiv ℝ (b.η ∘ π₀) z + (b.η ∘ π₀) z • fderiv ℝ (a.η ∘ π₀) z‖ ≤
          ‖fderiv ℝ (b.η ∘ π₀) z‖ + ‖fderiv ℝ (a.η ∘ π₀) z‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs] <;>
          refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨?_, ?_⟩)
        · linarith [(a.range (π₀ z)).1, show (a.η ∘ π₀) z = a.η (π₀ z) from rfl]
        · exact (a.range (π₀ z)).2
        · linarith [(b.range (π₀ z)).1, show (b.η ∘ π₀) z = b.η (π₀ z) from rfl]
        · exact (b.range (π₀ z)).2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖fderiv ℝ (b.η ∘ π₀) z‖ - ‖fderiv ℝ (a.η ∘ π₀) z‖)]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun q => sq_nonneg _)
      ((a.integrable.const_mul 2).add (b.integrable.const_mul 2)) (Eventually.of_forall h)).trans ?_
    have h2 := integral_add (a.integrable.const_mul 2) (b.integrable.const_mul 2)
    rw [integral_const_mul, integral_const_mul] at h2
    refine (le_of_eq h2).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left a.energy zero_le_two)
      (mul_le_mul_of_nonneg_left b.energy zero_le_two)

/-- A cut-off function at the three ends. -/
theorem exists_costaSmallCutoff {κ : ℝ} (hκ : 0 < κ) :
    ∃ P : Set T, (costaRegularTorusOpen : Set T)ᶜ ⊆ P ∧ Nonempty (CostaSmallCutoff P κ) := by
  have h (c : ℂ) := exists_costaSmallCutoff_point c (show 0 < κ/10 by positivity)
  obtain ⟨a⟩ := h 0
  obtain ⟨b⟩ := h (1/2)
  obtain ⟨c⟩ := h (Complex.I/2)
  let m := (a.mul b).mul c
  refine ⟨({π₀ 0} ∪ {π₀ (1/2)}) ∪ {π₀ (Complex.I/2)}, ?_, ⟨{ m with
    area := m.area.trans (by linarith)
    energy := m.energy.trans (by linarith) }⟩⟩
  intro q hq
  by_contra hn
  simp only [mem_union, mem_singleton_iff, not_or] at hn
  exact hq ⟨hn.1.1, hn.1.2, hn.2⟩

end SteklovLean.Costa

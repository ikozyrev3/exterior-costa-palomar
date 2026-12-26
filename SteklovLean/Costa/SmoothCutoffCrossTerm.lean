module

public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Vanishing of an `L²` cross term

This is the abstract estimate needed for the gradient cross term in the
Costa cutoff argument. It isolates the analytic implication without treating
the actual Costa gradients, the finite-dimensional negative space, or their
uniform `L²` bounds as proved.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace SteklovLean.Costa

/-- Cauchy--Schwarz for the real integral pairing, stated with the concrete
`eLpNorm` representatives used by the cutoff estimates. -/
theorem abs_integral_mul_le_eLpNorm_two
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hinner :
      (∫ x, f x * g x ∂μ) = inner ℝ (hf.toLp f) (hg.toLp g) := by
    rw [L2.inner_def]
    simp only [Real.inner_apply]
    exact integral_congr_ae ((hf.coeFn_toLp.mul hg.coeFn_toLp).symm)
  rw [hinner]
  have h := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rwa [Lp.norm_toLp, Lp.norm_toLp] at h


/-- The squared real `L²` norm is the integral of the squared pointwise norm
for any Hilbert-valued `L²` field. -/
theorem eLpNorm_two_toReal_sq_eq_integral_norm_sq
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Measure X)
    {f : X → E} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ :=
    integral_nonneg (fun x ↦ sq_nonneg ‖f x‖)
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _)]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt hnonneg]


/-- A finite linear combination of `L²` fields has norm bounded by the
coefficient-weighted sum of the basis-field norms. This is the uniform
gradient estimate needed when cutoff tests range over a bounded coefficient
set in a finite-dimensional negative space. -/
theorem memLp_finset_linearCombination_eLpNorm_two_le
    {X E ι : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure X) (s : Finset ι)
    (c : ι → ℝ) (f : ι → X → E)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, c i • f i x) 2 μ ∧
      (eLpNorm (fun x ↦ ∑ i ∈ s, c i • f i x) 2 μ).toReal ≤
        ∑ i ∈ s, |c i| * (eLpNorm (f i) 2 μ).toReal := by
  classical
  let g : ι → X → E := fun i x ↦ c i • f i x
  have hg : ∀ i ∈ s, MemLp (g i) 2 μ := by
    intro i hi
    exact (hf i hi).const_smul (c i)
  have hsumMem : MemLp (fun x ↦ ∑ i ∈ s, g i x) 2 μ :=
    memLp_finsetSum s hg
  have hp : (1 : ENNReal) ≤ 2 := by norm_num
  have hsumNorm := eLpNorm_sum_le (f := g) (s := s) (μ := μ) hp
  have hsumFunction : (∑ i ∈ s, g i) = fun x ↦ ∑ i ∈ s, g i x := by
    ext x
    simp
  rw [hsumFunction] at hsumNorm
  have hsumNorm' :
      eLpNorm (fun x ↦ ∑ i ∈ s, g i x) 2 μ ≤ ∑ i ∈ s, eLpNorm (g i) 2 μ := by
    exact hsumNorm
  have hRhsFinite : (∑ i ∈ s, eLpNorm (g i) 2 μ) ≠ (⊤ : ENNReal) := by
    apply ENNReal.sum_ne_top.2
    intro i hi
    exact (hg i hi).eLpNorm_ne_top
  have hsumReal := ENNReal.toReal_mono hRhsFinite hsumNorm'
  rw [ENNReal.toReal_sum (fun i hi ↦ (hg i hi).eLpNorm_ne_top)] at hsumReal
  have hscale (i : ι) (hi : i ∈ s) :
      (eLpNorm (g i) 2 μ).toReal =
        |c i| * (eLpNorm (f i) 2 μ).toReal := by
    change (eLpNorm (c i • f i) 2 μ).toReal = _
    rw [eLpNorm_const_smul]
    simp [Real.norm_eq_abs, ENNReal.toReal_mul]
  have hsumEq :
      (∑ i ∈ s, (eLpNorm (g i) 2 μ).toReal) =
        ∑ i ∈ s, |c i| * (eLpNorm (f i) 2 μ).toReal := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hscale i hi
  constructor
  · simpa [g] using hsumMem
  · rw [← hsumEq]
    exact hsumReal


/-- A finite family of continuous compactly supported fields has one common
pointwise norm bound. This is the compact-support input needed for the
scale-uniform cutoff estimate on a finite-dimensional test space. -/
theorem exists_uniform_bound_finset_compactlySupported
    {X E ι : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i) ∧ HasCompactSupport (f i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ∈ s, ∀ x, ‖f i x‖ ≤ B := by
  classical
  let b : ι → ℝ := fun i =>
    if hi : i ∈ s then
      Classical.choose ((hf i hi).1.bounded_above_of_compact_support (hf i hi).2)
    else 0
  have hb (i : ι) (hi : i ∈ s) (x : X) : ‖f i x‖ ≤ b i := by
    dsimp [b]
    rw [dite_eq_left hi]
    exact Classical.choose_spec
      ((hf i hi).1.bounded_above_of_compact_support (hf i hi).2) x
  refine ⟨∑ i ∈ s, max 0 (b i), Finset.sum_nonneg (fun i hi => le_max_left 0 _), ?_⟩
  intro i hi x
  calc
    ‖f i x‖ ≤ b i := hb i hi x
    _ ≤ max 0 (b i) := le_max_right 0 _
    _ ≤ ∑ j ∈ s, max 0 (b j) :=
      Finset.single_le_sum (fun j hj => le_max_left 0 _) hi


/-- Continuous compactly supported gradient fields are in `L²` for any
measure finite on compact sets. The test gradients are such fields for the
intrinsic area measure of the Costa surface. -/
theorem memLp_two_of_continuous_compactlySupported
    {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopologyEither X E]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (f : X → E)
    (hf : Continuous f) (hfc : HasCompactSupport f) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  have hsNorm : HasCompactSupport (fun x => ‖f x‖) := hfc.norm
  have hsSq : HasCompactSupport (fun x => ‖f x‖ ^ 2) := by
    simpa only [Function.comp_def] using
      hsNorm.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  exact (hf.norm.pow 2).integrable_of_hasCompactSupport hsSq

end SteklovLean.Costa



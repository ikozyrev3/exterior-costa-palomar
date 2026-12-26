module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.HalfSpaceInwardMollifier

@[expose] public section

/-! # Smooth approximation of actual first-order weak half-plane data

Only the value and its two first weak derivatives enter the input. Zero
extension supplies L2 data for inward convolution, and is never asserted to
have a global weak derivative across the boundary. Compact support is required
only for the restriction of the scalar to the closed half-plane.
-/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceWeakFirstApprox
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceInwardMollifier WeakDeriv

/-- A genuine first-order approximation with no second derivative or trace slot. -/
structure Approx (f : CoordinatePlane → ℝ) (g : Fin 2 → CoordinatePlane → ℝ) where
  seq : ℕ → CoordinatePlane → ℝ
  seq_contDiff : ∀ n, ContDiff ℝ ∞ (seq n)
  seq_hasCompactSupport : ∀ n, HasCompactSupport (seq n)
  value_memLp : MemLp f 2 (volume.restrict upperHalfPlane)
  first_memLp : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane)
  tendsto_value : Tendsto (fun n ↦ (eLpNorm (fun x ↦ seq n x - f x) 2
    (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)
  tendsto_first : ∀ i, Tendsto (fun n ↦ (eLpNorm
    (fun x ↦ fderiv ℝ (seq n) x (coordinateAxis i) - g i x) 2
    (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)


theorem zeroUpper_memLp {f : CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane)) :
    MemLp (upperHalfPlane.indicator f) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_upperHalfPlane.nullMeasurableSet).mpr hf

theorem norm_sub_zeroUpper (s f : CoordinatePlane → ℝ) :
    eLpNorm (fun x ↦ s x - upperHalfPlane.indicator f x) 2 (volume.restrict upperHalfPlane) =
      eLpNorm (fun x ↦ s x - f x) 2 (volume.restrict upperHalfPlane) := by
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
  rw [indicator_of_mem hx f]

/-- One explicitly constructed compact smooth sequence approximates the
value and both first weak derivatives of arbitrary compact half-plane data. -/
def approx {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hg : ∀ i, MemLp (g i) 2 (volume.restrict upperHalfPlane))
    (H : ∀ i, HasWeakLineDerivAtOn volume f (g i) (coordinateAxis i) openUpperHalfPlane)
    (hfc : HasCompactSupport (upperHalfPlane.indicator f)) : Approx f g := by
  have H0 (i : Fin 2) : HasWeakLineDerivAtOn volume (upperHalfPlane.indicator f)
      (upperHalfPlane.indicator (g i)) (coordinateAxis i) openUpperHalfPlane := by
    apply (H i).congr_on
    · intro x hx
      exact (indicator_of_mem (show x ∈ upperHalfPlane from le_of_lt (show 0 < x 0 from hx)) f).symm
    · intro x hx
      exact (indicator_of_mem (show x ∈ upperHalfPlane from le_of_lt (show 0 < x 0 from hx)) (g i)).symm
  exact {
    seq := smoothSeq (upperHalfPlane.indicator f)
    seq_contDiff := smoothSeq_contDiff (zeroUpper_memLp hf)
    seq_hasCompactSupport := smoothSeq_hasCompactSupport hfc
    value_memLp := hf
    first_memLp := hg
    tendsto_value := (HalfSpaceInwardMollifier.tendsto_value (zeroUpper_memLp hf)).congr
      fun n ↦ congrArg ENNReal.toReal (norm_sub_zeroUpper _ f)
    tendsto_first := fun i ↦
      (HalfSpaceInwardMollifier.tendsto_first (zeroUpper_memLp hf) (zeroUpper_memLp (hg i))
        (H0 i)).congr fun n ↦ congrArg ENNReal.toReal (norm_sub_zeroUpper _ (g i)) }


variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}

/-- Every approximating value has finite actual half-plane energy. -/
theorem Approx.seq_value_memLp (A : Approx f g) (n : ℕ) :
    MemLp (A.seq n) 2 (volume.restrict upperHalfPlane) :=
  ((A.seq_contDiff n).continuous.memLp_of_hasCompactSupport (A.seq_hasCompactSupport n)).restrict _

/-- Each approximating first derivative has finite actual half-plane energy. -/
theorem Approx.seq_first_memLp (A : Approx f g) (n : ℕ) (i : Fin 2) :
    MemLp (fun x ↦ fderiv ℝ (A.seq n) x (coordinateAxis i)) 2
      (volume.restrict upperHalfPlane) :=
  ((EuclideanClosable.contDiff_fderiv_apply (A.seq_contDiff n) (coordinateAxis i)).continuous.memLp_of_hasCompactSupport
    (EuclideanClosable.hasCompactSupport_fderiv_apply (A.seq_hasCompactSupport n) (coordinateAxis i))).restrict _

/-- Value convergence is convergence of the original L² classes, with finite norms. -/
theorem Approx.tendsto_value_toLp (A : Approx f g) :
    Tendsto (fun n ↦ (A.seq_value_memLp n).toLp (A.seq n)) atTop
      (𝓝 (A.value_memLp.toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  exact A.tendsto_value

/-- Both first derivative classes converge to their actual weak slots. -/
theorem Approx.tendsto_first_toLp (A : Approx f g) (i : Fin 2) :
    Tendsto (fun n ↦ (A.seq_first_memLp n i).toLp
      (fun x ↦ fderiv ℝ (A.seq n) x (coordinateAxis i))) atTop
      (𝓝 ((A.first_memLp i).toLp (g i))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  exact A.tendsto_first i

end SteklovLean.HalfSpaceWeakFirstApprox



module

public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SteklovLean.HalfSpaceGreenDensityTransfer
public import SteklovLean.WeakDeriv

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ClosableManifold
end SteklovLean.ClosableManifold
namespace SteklovLean.GenuineWeakW22
end SteklovLean.GenuineWeakW22
namespace SteklovLean.InvariantWeakW22
end SteklovLean.InvariantWeakW22

@[expose] public section

/-!
# Compact-local L² limits preserve weak derivatives

Only the compact support of a smooth test and its derivative is used in the
limit passage. Thus global unweighted L² bounds are unnecessary. The limit
functions' compact-local L² membership is explicit; construction of these limits
from a global invariant graph Cauchy sequence is a separate step.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace SteklovLean.WeakDerivativeLimits

open WeakDeriv EuclideanClosable HalfSpaceGreenDensityTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

/-- Convergence in L² on every compact subset of the displayed test domain.
Membership of the limits and approximants is kept in the consuming theorems. -/
def TendstoLocallyL2 (U : Set E) (f : ℕ → E → ℝ) (f₀ : E → ℝ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ U →
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - f₀ x) 2 (μ.restrict K)).toReal)
      atTop (𝓝 0)

/-- A weak first derivative survives compact-local L² convergence of both
slots, with the same measure, direction, and test domain. -/
theorem weakLine_of_tendstoLocallyL2 {U : Set E} {v : E}
    {f g : ℕ → E → ℝ} {f₀ g₀ : E → ℝ}
    (H : ∀ n, HasWeakLineDerivAtOnLocallyL2 μ (f n) (g n) v U)
    (hmem : ∀ K : Set E, IsCompact K → K ⊆ U →
      MemLp f₀ 2 (μ.restrict K) ∧ MemLp g₀ 2 (μ.restrict K))
    (hf : TendstoLocallyL2 μ U f f₀) (hg : TendstoLocallyL2 μ U g g₀) :
    HasWeakLineDerivAtOnLocallyL2 μ f₀ g₀ v U := by
  refine ⟨?_, hmem⟩
  intro φ hφ hφc hφU
  let K := tsupport φ
  have hK : IsCompact K := hφc
  have hKU : K ⊆ U := hφU
  have hφmem : MemLp φ 2 (μ.restrict K) :=
    (hφ.continuous.memLp_of_hasCompactSupport (μ := μ) hφc).restrict K
  have hdφmem : MemLp (fun x ↦ fderiv ℝ φ x v) 2 (μ.restrict K) :=
    ((contDiff_fderiv_apply hφ v).continuous.memLp_of_hasCompactSupport (μ := μ)
      (hasCompactSupport_fderiv_apply hφc v)).restrict K
  have hre : ∀ (q ψ : E → ℝ), tsupport ψ ⊆ K →
      (∫ x, q x * ψ x ∂μ.restrict K) = ∫ x, q x * ψ x ∂μ := by
    intro q ψ hψK
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hψK h)), mul_zero]
  have hleft := integral_mul_tendsto hdφmem
    (fun n ↦ ((H n).2 K hK hKU).1) (hmem K hK hKU).1 (hf K hK hKU)
  have hright := integral_mul_tendsto hφmem
    (fun n ↦ ((H n).2 K hK hKU).2) (hmem K hK hKU).2 (hg K hK hKU)
  simp_rw [hre _ _ (tsupport_fderiv_apply_subset v)] at hleft
  simp_rw [hre _ _ Subset.rfl] at hright
  exact tendsto_nhds_unique hleft
    (hright.neg.congr (fun n ↦ ((H n).1 φ hφ hφc hφU).symm))


omit [NormedSpace ℝ E] [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
/-- Convergence of actual L² classes supplies compact-local convergence of
their representatives. The restriction estimate uses finite L² norms before
applying ENNReal.toReal. -/
theorem tendstoLocallyL2_of_tendsto_Lp (U : Set E)
    {f : ℕ → Lp ℝ 2 μ} {f₀ : Lp ℝ 2 μ} (hf : Tendsto f atTop (𝓝 f₀)) :
    TendstoLocallyL2 μ U (fun n ↦ (f n : E → ℝ)) (f₀ : E → ℝ) := by
  have hglobal : Tendsto
      (fun n ↦ (eLpNorm (fun x ↦ f n x - f₀ x) 2 μ).toReal) atTop (𝓝 0) := by
    have h := tendsto_iff_dist_tendsto_zero.mp hf
    simp only [Lp.dist_def] at h
    exact h
  intro K _ _
  apply squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) _ hglobal
  intro n
  apply ENNReal.toReal_mono ((Lp.memLp (f n)).sub (Lp.memLp f₀)).eLpNorm_ne_top
  exact eLpNorm_restrict_le _ _ _ _

/-- The first weak derivative relation is a closed graph in the product of
two model L² spaces, with the same explicit test domain. -/
theorem isClosed_weakLineLpGraph (U : Set E) (v : E) :
    IsClosed {q : Lp ℝ 2 μ × Lp ℝ 2 μ |
      HasWeakLineDerivAtOnLocallyL2 μ q.1 q.2 v U} := by
  apply isSeqClosed_iff_isClosed.mp
  intro q q₀ hq hlim
  apply weakLine_of_tendstoLocallyL2 μ hq
    (fun K _ _ ↦ ⟨(Lp.memLp q₀.1).restrict K, (Lp.memLp q₀.2).restrict K⟩)
  · exact tendstoLocallyL2_of_tendsto_Lp μ U ((continuous_fst.tendsto q₀).comp hlim)
  · exact tendstoLocallyL2_of_tendsto_Lp μ U ((continuous_snd.tendsto q₀).comp hlim)


section Manifold

open Bundle Manifold ClosableManifold GenuineWeakW22 InvariantWeakW22
open scoped Manifold

variable [FiniteDimensional ℝ E]
  {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)


end Manifold


end SteklovLean.WeakDerivativeLimits

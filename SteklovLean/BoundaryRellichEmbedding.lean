module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.BoundaryRealL2
end SteklovLean.BoundaryRealL2

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# Compactness of a diagonal multiplier on complex sequences

`isCompactOperator_cdiagCLM`: the diagonal multiplier by a real bounded null sequence is a compact operator on `ℓ²(I; ℂ)`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

noncomputable section
set_option maxHeartbeats 1000000

namespace SteklovLean.BoundaryCircle

/-! ## 1. The diagonal multiplier on the complex sequence space `ℓ²(I; ℂ)`

This is the exact complex-fibre analogue of `HalfCylinder.diagCLM` and
`HalfCylinder.isCompactOperator_diagCLM`.  The weights are still real (they are the reciprocal
Japanese brackets), acting on complex coordinates by the real scalar action; the compactness proof
is the same finite-rank norm-approximation argument. -/

namespace ComplexDiag

variable {I : Type*}

/-- The coordinatewise real-scalar product `i ↦ w i • v i`, before it is known to stay in `ℓ²`. -/
def cdiagFun (w : I → ℝ) (v : lp (fun _ : I => ℂ) 2) : I → ℂ := fun i ↦ w i • v i

theorem norm_smul_coord (w : I → ℝ) (v : lp (fun _ : I => ℂ) 2) (i : I) :
    ‖cdiagFun w v i‖ = |w i| * ‖(v : I → ℂ) i‖ := by
  rw [cdiagFun, norm_smul, Real.norm_eq_abs]

theorem memℓp_cdiagFun {w : I → ℝ} {C : ℝ} (hw : ∀ i, |w i| ≤ C) (v : lp (fun _ : I => ℂ) 2) :
    Memℓp (cdiagFun w v) 2 := by
  refine memℓp_gen ?_
  have hv : Summable fun i ↦ ‖(v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal :=
    (lp.hasSum_norm (by norm_num) v).summable
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) (hv.mul_left (C ^ (2:ℝ)))
  have hC : 0 ≤ C := le_trans (abs_nonneg (w i)) (hw i)
  have h1 : ‖cdiagFun w v i‖ ≤ C * ‖(v : I → ℂ) i‖ := by
    rw [norm_smul_coord]
    exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
  calc ‖cdiagFun w v i‖ ^ ((2 : ℝ≥0∞)).toReal
      ≤ (C * ‖(v : I → ℂ) i‖) ^ ((2 : ℝ≥0∞)).toReal :=
        Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
    _ = C ^ (2:ℝ) * ‖(v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal := by
        rw [show ((2 : ℝ≥0∞)).toReal = 2 by norm_num, Real.mul_rpow hC (norm_nonneg _)]

/-- the complex diagonal operator `v ↦ (w i • v i)` as an `ℝ`-linear map -/
def cdiagLM (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) :
    lp (fun _ : I => ℂ) 2 →ₗ[ℝ] lp (fun _ : I => ℂ) 2 where
  toFun v := ⟨cdiagFun w v, memℓp_cdiagFun hw v⟩
  map_add' x y := by
    refine lp.ext ?_
    funext i
    simp only [cdiagFun, Pi.add_apply, lp.coeFn_add]
    rw [smul_add]
  map_smul' c x := by
    refine lp.ext ?_
    funext i
    simp only [cdiagFun, Pi.smul_apply, lp.coeFn_smul, RingHom.id_apply]
    rw [smul_comm]

theorem cdiagLM_apply (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) (v : lp (fun _ : I => ℂ) 2)
    (i : I) : (cdiagLM w C hw v : I → ℂ) i = w i • (v : I → ℂ) i := rfl

theorem norm_cdiagLM_le {w : I → ℝ} {C : ℝ} (hw : ∀ i, |w i| ≤ C) (hC : 0 ≤ C)
    (v : lp (fun _ : I => ℂ) 2) : ‖cdiagLM w C hw v‖ ≤ C * ‖v‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) ?_
  intro s
  have hle : ∀ i ∈ s, ‖(cdiagLM w C hw v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal
      ≤ C ^ (2:ℝ) * ‖(v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal := by
    intro i _
    have h1 : ‖(cdiagLM w C hw v : I → ℂ) i‖ ≤ C * ‖(v : I → ℂ) i‖ := by
      rw [cdiagLM_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
    calc ‖(cdiagLM w C hw v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal
        ≤ (C * ‖(v : I → ℂ) i‖) ^ ((2 : ℝ≥0∞)).toReal :=
          Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
      _ = C ^ (2:ℝ) * ‖(v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal := by
          rw [show ((2 : ℝ≥0∞)).toReal = 2 by norm_num, Real.mul_rpow hC (norm_nonneg _)]
  calc ∑ i ∈ s, ‖(cdiagLM w C hw v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal
      ≤ ∑ i ∈ s, C ^ (2:ℝ) * ‖(v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal := Finset.sum_le_sum hle
    _ = C ^ (2:ℝ) * ∑ i ∈ s, ‖(v : I → ℂ) i‖ ^ ((2 : ℝ≥0∞)).toReal := by rw [Finset.mul_sum]
    _ ≤ C ^ (2:ℝ) * ‖v‖ ^ ((2 : ℝ≥0∞)).toReal := by
        have := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) v s
        exact mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hC _)
    _ = (C * ‖v‖) ^ ((2 : ℝ≥0∞)).toReal := by
        rw [show ((2 : ℝ≥0∞)).toReal = 2 by norm_num, Real.mul_rpow hC (norm_nonneg _)]

/-- the complex diagonal operator on `ℓ²(I; ℂ)` with real bounded weights -/
def cdiagCLM (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) (hC : 0 ≤ C) :
    lp (fun _ : I => ℂ) 2 →L[ℝ] lp (fun _ : I => ℂ) 2 :=
  (cdiagLM w C hw).mkContinuous C (norm_cdiagLM_le hw hC)

@[simp] theorem cdiagCLM_apply (w : I → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) (hC : 0 ≤ C)
    (v : lp (fun _ : I => ℂ) 2) (i : I) :
    (cdiagCLM w C hw hC v : I → ℂ) i = w i • (v : I → ℂ) i := rfl

theorem norm_sub_cdiagCLM_le {w w' : I → ℝ} {C C' D : ℝ} (hw : ∀ i, |w i| ≤ C) (hC : 0 ≤ C)
    (hw' : ∀ i, |w' i| ≤ C') (hC' : 0 ≤ C') (hD : 0 ≤ D) (h : ∀ i, |w i - w' i| ≤ D) :
    ‖cdiagCLM w C hw hC - cdiagCLM w' C' hw' hC'‖ ≤ D := by
  refine ContinuousLinearMap.opNorm_le_bound _ hD (fun v ↦ ?_)
  have hEq : (cdiagCLM w C hw hC - cdiagCLM w' C' hw' hC') v
      = cdiagCLM (fun i ↦ w i - w' i) D h hD v := by
    refine lp.ext (funext fun i ↦ ?_)
    simp only [ContinuousLinearMap.sub_apply, lp.coeFn_sub, Pi.sub_apply, cdiagCLM_apply]
    rw [sub_smul]
  rw [hEq]
  have := norm_cdiagLM_le h hD v
  simpa [cdiagCLM] using this

theorem finiteDimensional_range_cdiagCLM [DecidableEq I] {w : I → ℝ} {C : ℝ} (hw : ∀ i, |w i| ≤ C)
    (hC : 0 ≤ C) (s : Finset I) (hsupp : ∀ i, i ∉ s → w i = 0) :
    FiniteDimensional ℝ
      (LinearMap.range ((cdiagCLM w C hw hC : lp (fun _ : I => ℂ) 2 →L[ℝ] lp (fun _ : I => ℂ) 2)
        : lp (fun _ : I => ℂ) 2 →ₗ[ℝ] lp (fun _ : I => ℂ) 2)) := by
  haveI : Fintype ↥(s : Set I) := FinsetCoe.fintype s
  set R := LinearMap.range ((cdiagCLM w C hw hC : lp (fun _ : I => ℂ) 2 →L[ℝ] lp (fun _ : I => ℂ) 2)
    : lp (fun _ : I => ℂ) 2 →ₗ[ℝ] lp (fun _ : I => ℂ) 2) with hRdef
  set ev : lp (fun _ : I => ℂ) 2 →ₗ[ℝ] (↥(s : Set I) → ℂ) :=
    { toFun := fun v i ↦ (v : I → ℂ) i.1
      map_add' := fun x y ↦ by funext i; simp
      map_smul' := fun c x ↦ by funext i; simp } with hev
  refine FiniteDimensional.of_injective (ev.comp R.subtype) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨x, hx⟩ hker
  obtain ⟨v, hv⟩ := hx
  have hzero : (x : I → ℂ) = 0 := by
    funext i
    by_cases hi : i ∈ s
    · have := congrFun (congrArg (fun z : (↥(s : Set I) → ℂ) ↦ z) hker) ⟨i, hi⟩
      simpa [hev] using this
    · have hxi : (x : I → ℂ) i = w i • (v : I → ℂ) i := by
        rw [← hv]; rfl
      rw [hxi, hsupp i hi, zero_smul]
      rfl
  exact Submodule.coe_eq_zero.1 (lp.ext hzero)

theorem isCompactOperator_of_finiteDimensional_range {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    (h : FiniteDimensional ℝ (LinearMap.range (T : E →ₗ[ℝ] F))) :
    IsCompactOperator (T : E → F) := by
  set R := LinearMap.range (T : E →ₗ[ℝ] F) with hR
  have : FiniteDimensional ℝ R := h
  set T' : E →L[ℝ] R := T.codRestrict R (fun x ↦ LinearMap.mem_range_self _ x) with hT'
  have h1 : IsCompactOperator (T' : E → R) := isCompactOperator_of_locallyCompactSpace_dom T'
  exact h1.clm_comp R.subtypeL

/-- **The complex diagonal multiplier with weights tending to `0` is a compact operator.**  The
proof is the norm-approximation by finite-rank truncations, exactly as in the real
`HalfCylinder.isCompactOperator_diagCLM`. -/
theorem isCompactOperator_cdiagCLM [DecidableEq I] {w : I → ℝ} {C : ℝ} (hw : ∀ i, |w i| ≤ C)
    (hC : 0 ≤ C) (h0 : Tendsto w cofinite (𝓝 0)) :
    IsCompactOperator ((cdiagCLM w C hw hC : lp (fun _ : I => ℂ) 2 →L[ℝ] lp (fun _ : I => ℂ) 2)
      : lp (fun _ : I => ℂ) 2 → lp (fun _ : I => ℂ) 2) := by
  have hset : IsClosed {f : lp (fun _ : I => ℂ) 2 →L[ℝ] lp (fun _ : I => ℂ) 2 |
      IsCompactOperator (f : lp (fun _ : I => ℂ) 2 → lp (fun _ : I => ℂ) 2)} :=
    isClosed_setOfPred_isCompactOperator
  suffices hmem : cdiagCLM w C hw hC ∈
      closure {f : lp (fun _ : I => ℂ) 2 →L[ℝ] lp (fun _ : I => ℂ) 2 |
        IsCompactOperator (f : lp (fun _ : I => ℂ) 2 → lp (fun _ : I => ℂ) 2)} by
    rwa [hset.closure_eq] at hmem
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hfin : {i | ¬ |w i| < ε / 2}.Finite := by
    have hev : ∀ᶠ i in cofinite, |w i| < ε / 2 := by
      have hb := h0 (Metric.ball_mem_nhds (0:ℝ) (by linarith : (0:ℝ) < ε / 2))
      filter_upwards [hb] with i hi
      simpa [Real.dist_eq] using hi
    exact eventually_cofinite.1 hev
  obtain ⟨s, hs⟩ : ∃ s : Finset I, ∀ i, i ∉ s → |w i| ≤ ε / 2 := by
    refine ⟨hfin.toFinset, fun i hi ↦ ?_⟩
    by_contra hcon
    exact hi (hfin.mem_toFinset.2 (fun hlt ↦ hcon hlt.le))
  have hw'bd : ∀ i, |(if i ∈ s then w i else 0)| ≤ C := by
    intro i
    by_cases hi : i ∈ s
    · simpa [hi] using hw i
    · simpa [hi] using hC
  refine ⟨cdiagCLM (fun i ↦ if i ∈ s then w i else 0) C hw'bd hC, ?_, ?_⟩
  · refine isCompactOperator_of_finiteDimensional_range _
      (finiteDimensional_range_cdiagCLM hw'bd hC s ?_)
    intro i hi
    simp [hi]
  · have hdiff : ∀ i, |w i - (if i ∈ s then w i else 0)| ≤ ε / 2 := by
      intro i
      by_cases hi : i ∈ s
      · simp only [hi, ↓reduceIte, sub_self, abs_zero]; linarith
      · simpa [hi] using hs i hi
    have hle := norm_sub_cdiagCLM_le hw hC hw'bd hC (by linarith : (0:ℝ) ≤ ε / 2) hdiff
    rw [dist_eq_norm]
    linarith

end ComplexDiag

/-! ## 2. The weighted-coefficient description of the Fourier Sobolev norm

The measure of `FiniteHs κ s` is `⟨n⟩^{2s}` times counting measure, so the `L²` norm is the
weighted `ℓ²` sum of the Fourier coefficients.  We record the summability and the exact norm
identity; both are needed to build the weighted `ℓ²` embedding below. -/

variable {κ : Type*} [MeasurableSpace κ] [MeasurableSingletonClass κ] [Finite κ] [DecidableEq κ]


/-! ## 3. The weighted `ℓ²` embedding of `FiniteHs κ 1`

Multiplying a coefficient by `⟨n⟩ = (1 + n²)^{1/2}` sends `FiniteHs κ 1` isometrically into the
plain complex `ℓ²`; composed with the reciprocal-bracket multiplier it reproduces the
coefficient-preserving inclusion into `FiniteHs κ 0`. -/


/-! ## 4. Compactness of the coefficient-preserving inclusion -/


end SteklovLean.BoundaryCircle

/-! ## 5. Compactness of the abstract emb field and the actual boundary carrier -/

namespace SteklovLean.BoundaryCircle

variable {B32 B12 V H κ : Type*}
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [Finite κ] [DecidableEq κ] [Nonempty κ]


end SteklovLean.BoundaryCircle

namespace SteklovLean.BoundaryCircle.ActualBoundarySobolevScale

open SteklovLean.BoundaryRealL2

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] [DecidableEq κ] [Nonempty κ]


end SteklovLean.BoundaryCircle.ActualBoundarySobolevScale

section AxiomCheck


end AxiomCheck

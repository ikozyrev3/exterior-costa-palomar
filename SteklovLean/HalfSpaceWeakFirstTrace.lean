module

public import SteklovLean.HalfSpaceL2TraceClosure
public import SteklovLean.HalfSpaceWeakFirstApprox

@[expose] public section

/-! # A boundary trace from only first-order weak half-plane data

The actual value and normal derivative enter the closed normal energy graph
by the constructed first-order approximation. Its continuous trace supplies
the boundary limit, with the original sum-of-squares bound. No second weak
derivative, prior trace or graph-closure membership is an input.
-/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal

namespace SteklovLean.HalfSpaceWeakFirstTrace
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakFirstApprox
open HalfSpaceWeakTraceOperator HalfSpaceL2TraceClosure

variable {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}

/-- The actual smooth approximant as an element of the trace core. -/
def smoothCore (A : Approx f g) (n : ℕ) : H1CS :=
  (⟨A.seq n, A.seq_contDiff n, A.seq_hasCompactSupport n⟩ : SmoothFieldSub)

/-- The value/normal pair converges in its actual product of L² spaces. -/
theorem energy_tendsto (A : Approx f g) :
    Tendsto (embLM ∘ smoothCore A) atTop
      (𝓝 (A.value_memLp.toLp f, (A.first_memLp 0).toLp (g 0))) :=
  A.tendsto_value_toLp.prodMk_nhds (A.tendsto_first_toLp 0)

/-- Membership of the genuine first-order pair is a conclusion of density. -/
theorem valuePair_mem (A : Approx f g) :
    (A.value_memLp.toLp f, (A.first_memLp 0).toLp (g 0)) ∈ energyClosure :=
  mem_energyClosure_of_tendsto (energy_tendsto A)

/-- The boundary L² class of first-order data, obtained from its interior pair. -/
def trace (A : Approx f g) : L2bd :=
  closureTrace ⟨(A.value_memLp.toLp f, (A.first_memLp 0).toLp (g 0)), valuePair_mem A⟩

/-- The literal smooth boundary classes converge to the constructed trace. -/
theorem tendsto_trace (A : Approx f g) :
    Tendsto (traceCLM ∘ smoothCore A) atTop (𝓝 (trace A)) := by
  have hp : Tendsto (energyCore ∘ smoothCore A) atTop
      (𝓝 (⟨(A.value_memLp.toLp f, (A.first_memLp 0).toLp (g 0)),
        valuePair_mem A⟩ : energyClosure)) := tendsto_subtype_rng.mpr (energy_tendsto A)
  have ht := closureTrace.continuous.continuousAt.tendsto.comp hp
  simpa only [Function.comp_def, closureTrace_energyCore, trace] using ht

/-- The same convergence in the finite L² norm of actual boundary functions. -/
theorem tendsto_boundary (A : Approx f g) :
    Tendsto (fun n ↦ (eLpNorm (fun t ↦ A.seq n (boundaryPoint t) - trace A t) 2
      (volume : Measure ℝ)).toReal) atTop (𝓝 0) := by
  have ht := tendsto_trace A
  rw [tendsto_iff_norm_sub_tendsto_zero] at ht
  have he (n : ℕ) :
      ‖traceCLM (smoothCore A n) - trace A‖ =
        (eLpNorm (fun t ↦ A.seq n (boundaryPoint t) - trace A t) 2 volume).toReal := by
    rw [traceCLM_apply, ← Lp.toLp_coeFn (trace A) (Lp.memLp (trace A)),
      ← MemLp.toLp_sub, Lp.norm_toLp]
    simp only [Lp.toLp_coeFn]
    rfl
  exact ht.congr he


end SteklovLean.HalfSpaceWeakFirstTrace



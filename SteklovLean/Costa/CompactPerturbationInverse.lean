module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

@[expose] public section

/-! The Banach-space step for a compact perturbation of the identity. -/
noncomputable section
namespace SteklovLean.Costa
open Module

/-- A compact operator with no nonzero fixed vector has bijective
identity-minus-operator. -/
theorem compact_identity_sub_bijective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (hK : IsCompactOperator K)
    (hfix : ∀ x, K x = x → x = 0) :
    Function.Bijective (ContinuousLinearMap.id ℝ E - K) := by
  have hne : ¬ Module.End.HasEigenvalue (K : Module.End ℝ E) 1 := by
    rw [Module.End.hasEigenvalue_iff]
    intro h
    apply h
    apply le_antisymm _ bot_le
    intro x hx
    have he : K x = x := by
      simpa using (Module.End.mem_eigenspace_iff.mp hx)
    exact (Submodule.mem_bot ℝ).mpr (hfix x he)
  have hr := (IsCompactOperator.hasEigenvalue_or_mem_resolventSet hK
    (show (1 : ℝ) ≠ 0 by norm_num)).resolve_left hne
  rw [spectrum.mem_resolventSet_iff] at hr
  have hunit : IsUnit (ContinuousLinearMap.id ℝ E - K) := by
    have he : (algebraMap ℝ (E →L[ℝ] E)) 1 = ContinuousLinearMap.id ℝ E := by
      ext x
      simp
    rw [he] at hr
    exact hr
  exact ContinuousLinearMap.isUnit_iff_bijective.mp hunit


end SteklovLean.Costa

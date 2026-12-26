module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Passing local measure inequalities to a countable cover. -/
noncomputable section
namespace SteklovLean.Costa
open Set MeasureTheory

/-- A measure inequality can be checked on an open neighborhood of each
point of a second-countable space. -/
theorem indexMeasure_le_of_local {A : Type*} [TopologicalSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [OpensMeasurableSpace A]
    (μ ν : Measure A)
    (h : ∀ x : A, ∃ U : Set A, IsOpen U ∧ x ∈ U ∧ μ.restrict U ≤ ν.restrict U) :
    μ ≤ ν := by
  classical
  cases isEmpty_or_nonempty A with
  | inl hA =>
    let _ := hA
    have he : μ = ν := Subsingleton.elim _ _
    exact he.le
  | inr hA =>
    let _ := hA
    choose U hU hxU hle using h
    obtain ⟨f, hf⟩ := LindelofSpace.isLindelof_univ.indexed_countable_subcover U hU
      (show (univ : Set A) ⊆ ⋃ i, U i from fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩)
    let V : ℕ → Set A := fun n ↦ U (f n)
    let W : ℕ → Set A := disjointed V
    have hV (n : ℕ) : MeasurableSet (V n) := (hU _).measurableSet
    have hW (n : ℕ) : MeasurableSet (W n) := MeasurableSet.disjointed hV n
    have hc : (⋃ n, W n) = univ := by
      rw [show (⋃ n, W n) = ⋃ n, V n from iUnion_disjointed]
      exact eq_univ_of_univ_subset hf
    have hwle (n : ℕ) : μ.restrict (W n) ≤ ν.restrict (W n) := by
      have he : W n ∩ V n = W n := inter_eq_left.mpr (disjointed_subset _ _)
      have hh := Measure.restrict_mono (Subset.rfl : W n ⊆ W n) (hle (f n))
      rw [Measure.restrict_restrict (hW n), Measure.restrict_restrict (hW n)] at hh
      change μ.restrict (W n ∩ V n) ≤ ν.restrict (W n ∩ V n) at hh
      rwa [he] at hh
    have hμ : μ = Measure.sum (fun n ↦ μ.restrict (W n)) := by
      rw [← Measure.restrict_iUnion (disjoint_disjointed V) hW, hc, Measure.restrict_univ]
    have hν : ν = Measure.sum (fun n ↦ ν.restrict (W n)) := by
      rw [← Measure.restrict_iUnion (disjoint_disjointed V) hW, hc, Measure.restrict_univ]
    rw [hμ, hν]
    apply Measure.le_iff.mpr
    intro s hs
    simp only [Measure.sum_apply _ hs]
    exact ENNReal.tsum_le_tsum (fun n ↦ Measure.le_iff'.mp (hwle n) s)

end SteklovLean.Costa

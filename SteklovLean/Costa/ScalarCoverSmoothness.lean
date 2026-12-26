module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import SteklovLean.Costa.GlobalSmoothness

@[expose] public section

/-! Smooth covering readouts for scalar functions on the actual punctured torus. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter Manifold
open scoped Topology Manifold ContDiff

lemma contMDiff_costaTorusProjection :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ costaTorusProjection := by
  intro z
  apply contMDiffAt_iff.mpr
  refine ⟨QuotientAddGroup.continuous_mk.continuousAt, ?_⟩
  apply ContDiffAt.contDiffWithinAt
  exact contDiffAt_costa_torus_inverse_readout
    (Quotient.out (costaTorusProjection z)) z
    (mem_costaTorusChart_source (costaTorusProjection z)) ∞

def costaRegularComplexOpen : TopologicalSpace.Opens ℂ :=
  ⟨costaRegularParameters, isOpen_costaRegularParameters⟩

def costaRegularCoverProjection (z : costaRegularComplexOpen) : costaRegularTorusOpen :=
  ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr z.property⟩

lemma contMDiff_costaRegularCoverProjection :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ costaRegularCoverProjection := by
  apply (ContMDiff.subtypeVal_comp_iff costaRegularTorusOpen _).mp
  exact contMDiff_costaTorusProjection.comp contMDiff_subtype_val

def costaScalarCoverReadout (u : costaRegularTorusOpen → ℝ) (z : ℂ) : ℝ :=
  by
  classical
  exact if hz : z ∈ costaRegularParameters then
    u ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩ else 0

lemma costaScalarCoverReadout_regular (u : costaRegularTorusOpen → ℝ)
    (z : costaRegularComplexOpen) :
    costaScalarCoverReadout u z = u (costaRegularCoverProjection z) := by
  have hz : (z : ℂ) ∈ costaRegularParameters := z.property
  simp only [costaScalarCoverReadout, dite_eq_left hz, costaRegularCoverProjection]

lemma contDiffAt_costaScalarCoverReadout_of_contMDiffAt {n : ℕ∞} (u : costaRegularTorusOpen → ℝ)
    {z : ℂ} (hz : z ∈ costaRegularParameters)
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) n u
      ⟨costaTorusProjection z, (mem_costaRegularTorusDomain z).mpr hz⟩) :
    ContDiffAt ℝ n (costaScalarCoverReadout u) z := by
  have h := hu.comp (⟨z, hz⟩ : costaRegularComplexOpen)
    ((contMDiff_costaRegularCoverProjection.of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)) ⟨z, hz⟩)
  have he : (fun w : costaRegularComplexOpen ↦ costaScalarCoverReadout u w) =
      u ∘ costaRegularCoverProjection := by
    funext w
    exact costaScalarCoverReadout_regular u w
  have hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) n
      (fun w : costaRegularComplexOpen ↦ costaScalarCoverReadout u w) ⟨z, hz⟩ := by
    rw [he]
    exact h
  exact contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp hs)

lemma contDiffAt_costaScalarCoverReadout {n : ℕ∞} (u : costaRegularTorusOpen → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) n u)
    {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ContDiffAt ℝ n (costaScalarCoverReadout u) z :=
  contDiffAt_costaScalarCoverReadout_of_contMDiffAt u hz (hu _)

end SteklovLean.Costa

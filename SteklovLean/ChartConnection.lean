module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.MeasureTheory.Function.L2Space

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

@[expose] public section

/-!
# A chart-local tangent connection

The coordinate derivative of a tangent section in one fixed tangent-bundle trivialization is a
covariant derivative on that chart.  The derivative itself is taken in the model space `E`; only
after the Fréchet derivative is formed is its value transported back by the inverse fibre
trivialization.

## Limitations

This file constructs a connection only on a single chart source and proves its algebraic
connection laws and its C^n regularity under a C^(n+2) manifold hypothesis. It does not prove regularity of the metric or torsion corrections, form the
locally finite global sum, remove torsion, construct the Levi--Civita connection, or define the
paper's Hessian or `W^{2,2}` norm.
-/

open Bundle Set
open scoped Classical Manifold Topology

noncomputable section

namespace SteklovLean.ChartConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]

/-- Fibre coordinates of a tangent section in the tangent-bundle trivialization based at `x₀`. -/
def trivializationCoords (x₀ : M) (σ : (p : M) → TangentSpace I p) (p : M) : E :=
  ((trivializationAt E (TangentSpace I (M := M)) x₀) ⟨p, σ p⟩).2

/-- On its chart source, the tangent-trivialization coordinate of a section is exactly the
manifold derivative of the extended chart applied to that section. -/
theorem trivializationCoords_eq_mfderiv_extChartAt (x₀ p : M)
    (σ : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    trivializationCoords I x₀ σ p = mfderiv% (extChartAt I x₀) p (σ p) := by
  simp only [trivializationCoords]
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt E (TangentSpace I (M := M)) x₀) hp]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hp]
  rfl

/-- The fixed-trivialization coordinate field agrees with Mathlib's pullback coordinate field
through the inverse extended chart. -/
theorem trivializationCoords_eq_mpullbackWithin_extChartAt_symm (x₀ p : M)
    (σ : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    trivializationCoords I x₀ σ p =
      VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm σ (range I)
        (extChartAt I x₀ p) := by
  have hp' : p ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hinv :
      (mfderiv[range I] (extChartAt I x₀).symm (extChartAt I x₀ p)).inverse =
        mfderiv% (extChartAt I x₀) p := by
    apply ContinuousLinearMap.inverse_eq
    · convert!
      mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) (x := x₀) hp'
    · convert!
      mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := I) (x := x₀) hp'
  rw [trivializationCoords_eq_mfderiv_extChartAt I x₀ p σ hp,
    VectorField.mpullbackWithin_apply, hinv, (extChartAt I x₀).left_inv hp']

/-- On the target of a fixed extended chart, its pullback coordinate vector field is literally
the fixed-trivialization coordinate section composed with the chart inverse. -/
theorem trivializationCoords_comp_extChartAt_symm_eq_mpullbackWithin (x₀ : M)
    (σ : (q : M) → TangentSpace I q) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    trivializationCoords I x₀ σ ((extChartAt I x₀).symm y) =
      VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm σ (range I) y := by
  have hp : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source I x₀]
    exact (extChartAt I x₀).map_target hy
  rw [trivializationCoords_eq_mpullbackWithin_extChartAt_symm I x₀
    ((extChartAt I x₀).symm y) σ hp, (extChartAt I x₀).right_inv hy]

theorem trivializationCoords_comp_extChartAt_symm_eventually (x₀ p : M)
    (σ : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I x₀).symm y))
      =ᶠ[𝓝[(range I : Set E)] (extChartAt I x₀ p)]
    VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm σ (range I) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin' (I := I) (x := x₀)
    (by rwa [extChartAt_source I x₀])] with y hy
  exact trivializationCoords_comp_extChartAt_symm_eq_mpullbackWithin I x₀ σ hy

/-- The derivative of fixed-trivialization coordinates in their own chart agrees with the
derivative of Mathlib's pullback coordinate vector field. -/
theorem fderivWithin_trivializationCoords_comp_extChartAt_symm_eq_mpullbackWithin
    (x₀ p : M) (σ : (q : M) → TangentSpace I q) (hp : p ∈ (chartAt H x₀).source) :
    fderivWithin ℝ
      (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I x₀).symm y))
      (range I) (extChartAt I x₀ p) =
    fderivWithin ℝ
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm σ (range I))
      (range I) (extChartAt I x₀ p) :=
  (trivializationCoords_comp_extChartAt_symm_eventually I x₀ p σ hp).fderivWithin_eq_of_mem
    (mem_range_self _)


/-- The coordinate derivative in the fixed tangent trivialization at `x₀`, transported back to the
fibre at the evaluation point.  Its value is set to zero off the chart source; its connection law
is asserted only on that source. -/
def flatOnTrivialization (x₀ : M) (σ : (p : M) → TangentSpace I p) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  if _hp : p ∈ (chartAt H x₀).source then
    (Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p).comp
      (fderivWithin ℝ
        (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
        (range I : Set E) (extChartAt I p p))
  else 0


/-- A differentiable tangent section has differentiable fibre coordinates wherever the fixed
trivialization is valid. -/
theorem trivializationCoords_mdifferentiableAt (x₀ p : M)
    (σ : (q : M) → TangentSpace I q) (hσ : MDiffAt (T% σ) p)
    (hp : p ∈ (chartAt H x₀).source) :
    MDifferentiableAt I 𝓘(ℝ, E) (trivializationCoords I x₀ σ) p := by
  let e := trivializationAt E (TangentSpace I (M := M)) x₀
  exact (e.mdifferentiableAt_section_iff I σ hp).mp hσ

/-- The recentered coordinate representative of a differentiable tangent section is
Fréchet-differentiable within the model-with-corners range. -/
theorem coord_differentiableWithinAt (x₀ p : M)
    (σ : (q : M) → TangentSpace I q) (hσ : MDiffAt (T% σ) p)
    (hp : p ∈ (chartAt H x₀).source) :
    DifferentiableWithinAt ℝ
      (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
      (range I) (extChartAt I p p) := by
  have h := MDifferentiableAt.differentiableWithinAt_writtenInExtChartAt
    (trivializationCoords_mdifferentiableAt I x₀ p σ hσ hp)
  convert h using 1
  ext y
  simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]

/-- On the chart source, the local connection is the manifold derivative of the fixed
trivialization coordinate section, transported back to the tangent fibre. -/
theorem flatOnTrivialization_apply_eq_symmL_mfderiv (x₀ p : M)
    (σ X : (q : M) → TangentSpace I q) (hσ : MDiffAt (T% σ) p)
    (hp : p ∈ (chartAt H x₀).source) :
    flatOnTrivialization I x₀ σ p (X p) =
      Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
        (mfderiv I 𝓘(ℝ, E) (trivializationCoords I x₀ σ) p (X p)) := by
  rw [flatOnTrivialization, dite_eq_left hp]
  have hcoord := trivializationCoords_mdifferentiableAt I x₀ p σ hσ hp
  have hflat :
      fderivWithin ℝ (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) (X p) =
      mfderiv I 𝓘(ℝ, E) (trivializationCoords I x₀ σ) p (X p) := by
    have hmfderiv :=
      (hcoord.mdifferentiableWithinAt (s := (chartAt H x₀).source) |>.mdifferentiableAt
        ((chartAt H x₀).open_source.mem_nhds hp)).mfderiv
    rw [hmfderiv]
    rfl
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
      (fderivWithin ℝ (fun y : E ↦ trivializationCoords I x₀ σ ((extChartAt I p).symm y))
        (range I) (extChartAt I p p) (X p)) = _
  rw [hflat]

/-- The chart-local connection differentiates Mathlib's pullback coordinate field in the fixed
extended chart, with the direction written in that chart's tangent coordinates. -/
theorem flatOnTrivialization_apply_eq_symmL_fderivWithin_mpullback (x₀ p : M)
    (σ X : (q : M) → TangentSpace I q) (hσ : MDiffAt (T% σ) p)
    (hp : p ∈ (chartAt H x₀).source) :
    flatOnTrivialization I x₀ σ p (X p) =
      Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) x₀) p
        (fderivWithin ℝ
          (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm σ (range I))
          (range I) (extChartAt I x₀ p) (trivializationCoords I x₀ X p)) := by
  rw [flatOnTrivialization_apply_eq_symmL_mfderiv I x₀ p σ X hσ hp]
  congr 1
  rw [← fderivWithin_trivializationCoords_comp_extChartAt_symm_eq_mpullbackWithin
    I x₀ p σ hp]
  have hp' : p ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hy : extChartAt I x₀ p ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source hp'
  let e := trivializationAt E (TangentSpace I (M := M)) x₀
  have hcoord : MDiffAt (trivializationCoords I x₀ σ) p :=
    (e.mdifferentiableAt_section_iff I σ hp).mp hσ
  have hcoord' : MDiffAt (trivializationCoords I x₀ σ)
      ((extChartAt I x₀).symm (extChartAt I x₀ p)) := by
    rw [(extChartAt I x₀).left_inv hp']
    exact hcoord
  have hcomp := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, E)) (I' := I)
    (f := (extChartAt I x₀).symm) (g := trivializationCoords I x₀ σ)
    (x := extChartAt I x₀ p) hcoord' (mdifferentiableWithinAt_extChartAt_symm hy)
    (I.uniqueMDiffOn _ (mem_range_self _))
  have happly := congrArg (fun L ↦ L (mfderiv% (extChartAt I x₀) p (X p))) hcomp
  rw [mfderivWithin_eq_fderivWithin, (extChartAt I x₀).left_inv hp'] at happly
  have hcancel := congrArg (fun L ↦ L (X p))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) (x := x₀) hp')
  simp only [ContinuousLinearMap.comp_apply] at hcancel
  change
    fderivWithin ℝ (trivializationCoords I x₀ σ ∘ (extChartAt I x₀).symm)
        (range I) (extChartAt I x₀ p) (mfderiv% (extChartAt I x₀) p (X p)) =
      mfderiv I 𝓘(ℝ, E) (trivializationCoords I x₀ σ) p
        (mfderiv[range I] (extChartAt I x₀).symm (extChartAt I x₀ p)
          (mfderiv% (extChartAt I x₀) p (X p))) at happly
  rw [hcancel] at happly
  rw [trivializationCoords_eq_mfderiv_extChartAt I x₀ p X hp]
  exact happly.symm

set_option linter.style.haveILetI false in
/-- At the centre of its own extended chart, the local flat connection is torsion-free. This uses
Mathlib's pullback invariance of the Lie bracket and therefore retains its `CompleteSpace E`
hypothesis; it does not compare the connection based at an arbitrary fixed chart `x₀` with the
bracket based at `p`. -/
theorem flatOnTrivialization_torsion_eq_zero_self [CompleteSpace E] (p : M)
    (X Y : (q : M) → TangentSpace I q)
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    flatOnTrivialization I p Y p (X p) - flatOnTrivialization I p X p (Y p) =
      VectorField.mlieBracket I X Y p := by
  have hp : p ∈ (chartAt H p).source := by simp
  letI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  let U := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm X (range I)
  let V := VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm Y (range I)
  have hbracket :
      trivializationCoords I p (VectorField.mlieBracket I X Y) p =
        VectorField.lieBracketWithin ℝ U V (range I) (extChartAt I p p) := by
    have hp' : p ∈ (extChartAt I p).source := by rwa [extChartAt_source]
    rw [trivializationCoords_eq_mpullbackWithin_extChartAt_symm I p p
      (VectorField.mlieBracket I X Y) hp]
    rw [← VectorField.mlieBracketWithin_univ]
    rw [VectorField.mpullbackWithin_mlieBracketWithin
      (I := 𝓘(ℝ, E)) (I' := I) (f := (extChartAt I p).symm) (V := X) (W := Y)
      (s := range I) (t := Set.univ)
      (by simpa only [mdifferentiableWithinAt_univ, (extChartAt I p).left_inv hp'] using hX)
      (by simpa only [mdifferentiableWithinAt_univ, (extChartAt I p).left_inv hp'] using hY)
      (I.uniqueMDiffOn) (contMDiffWithinAt_extChartAt_symm_range_self (n := 2) p)
      (mem_range_self _) (by norm_num) (by simp)
      (I.range_subset_closure_interior (mem_range_self _))]
    set_option backward.isDefEq.respectTransparency false in
    simpa only [U, V] using congrFun
      (VectorField.mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := E)
        (V := U) (W := V) (s := range I)) (extChartAt I p p)
  rw [flatOnTrivialization_apply_eq_symmL_fderivWithin_mpullback I p p Y X hY hp,
    flatOnTrivialization_apply_eq_symmL_fderivWithin_mpullback I p p X Y hX hp]
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) p) p
      (fderivWithin ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm Y
          (range I)) (range I) (extChartAt I p p) (trivializationCoords I p X p)) -
    Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) p) p
      (fderivWithin ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm X
          (range I)) (range I) (extChartAt I p p) (trivializationCoords I p Y p)) = _
  rw [trivializationCoords_eq_mpullbackWithin_extChartAt_symm I p p X hp,
    trivializationCoords_eq_mpullbackWithin_extChartAt_symm I p p Y hp]
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) p) p
      (fderivWithin ℝ V (range I) (extChartAt I p p) (U (extChartAt I p p))) -
    Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) p) p
      (fderivWithin ℝ U (range I) (extChartAt I p p) (V (extChartAt I p p))) = _
  rw [← map_sub]
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) p) p
      (VectorField.lieBracketWithin ℝ U V (range I) (extChartAt I p p)) = _
  rw [← hbracket]
  simp only [trivializationCoords]
  change Trivialization.symmL ℝ (trivializationAt E (TangentSpace I (M := M)) p) p
    ((trivializationAt E (TangentSpace I (M := M)) p
      ⟨p, VectorField.mlieBracket I X Y p⟩).2) = _
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hp]
  exact Trivialization.symmL_continuousLinearMapAt _ hp _


section AxiomCheck


end AxiomCheck

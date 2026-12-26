module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import SteklovLean.RiemannianVolume

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The weight and the pointwise norm of the differential

The weight `rho^s` for a real exponent, the Riemannian measure, and the pointwise norm of the differential of a
differentiable function. The pointwise differential alone does not define a Sobolev space, because `mfderiv` is zero where the
function is not differentiable; the space is defined in `SobolevW12` as a completion.
-/

open MeasureTheory Bundle
open scoped ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace SteklovLean.Pointwise

/-! ## 1.  The weights `ρ^s`, at arbitrary real exponent -/

section Weight

variable {α : Type*} [MeasurableSpace α]

/-- The weight `ρ^s` as an `ℝ≥0∞`-valued density.  On `{ρ > 0}` — the only locus where the
definition is meant to be read — it is `ENNReal.ofReal (ρ x ^ s)`, see `wt_eq_ofReal_rpow`. -/
def wt (rho : α → ℝ) (s : ℝ) : α → ℝ≥0∞ := fun x ↦ (ENNReal.ofReal (rho x)) ^ s

omit [MeasurableSpace α] in
@[simp] theorem wt_apply (rho : α → ℝ) (s : ℝ) (x : α) :
    wt rho s x = (ENNReal.ofReal (rho x)) ^ s := rfl


omit [MeasurableSpace α] in
@[simp] theorem wt_one (s : ℝ) : wt (fun _ : α ↦ (1:ℝ)) s = fun _ ↦ 1 := by
  funext x; simp [wt_apply]


end Weight

/-! ## 2.  The Riemannian volume measure, named -/

section Volume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Riemannian volume measure `dV_g`**, named.  The package proves it exists and is unique;
this is the chosen one.  It has no computational content: everything about it must come from
`riemannianMeasure_restrict` or `eq_riemannianMeasure`. -/
def riemannianMeasure (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E) :
    Measure M :=
  (SteklovLean.existsUnique_riemannianMeasure (M := M) I μ b).choose

/-- Its defining property: in every chart it is `√det g · μ`. -/
theorem riemannianMeasure_restrict (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (x : M) :
    (riemannianMeasure (M := M) I μ b).restrict (chartAt H x).source
      = (Measure.map (extChartAt I x).symm
          ((μ.withDensity (SteklovLean.riemannianChartDensity I b x)).restrict
            (extChartAt I x).target)).restrict (chartAt H x).source :=
  (SteklovLean.existsUnique_riemannianMeasure (M := M) I μ b).choose_spec.1 x


end Volume

/-! ## 3.  The pointwise `g`-norm of the differential -/

section Diff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

/-- **`|df|_g`**, the fibrewise dual norm of the differential of a real-valued function, taken in
the Riemannian metric of the tangent bundle.  `mvfderiv` lands in `TangentSpace I x →L[ℝ] ℝ`
with `ℝ`'s own norm, unlike `mfderiv I 𝓘(ℝ,ℝ)`. -/
def dfNorm (f : M → ℝ) (x : M) : ℝ := ‖mvfderiv I f x‖

omit [IsManifold I 1 M] in
theorem dfNorm_nonneg (f : M → ℝ) (x : M) : 0 ≤ dfNorm I f x := norm_nonneg (mvfderiv I f x)

omit [IsManifold I 1 M] in
@[simp] theorem dfNorm_const (c : ℝ) : dfNorm I (fun _ : M ↦ c) = fun _ ↦ 0 := by
  funext x
  show ‖mvfderiv I (fun _ : M ↦ c) x‖ = 0
  rw [mvfderiv_const]
  exact @norm_zero (TangentSpace I x →L[ℝ] ℝ) _

omit [IsManifold I 1 M] in
@[simp] theorem dfNorm_neg (f : M → ℝ) : dfNorm I (-f) = dfNorm I f := by
  funext x
  show ‖mvfderiv I (-f) x‖ = ‖mvfderiv I f x‖
  rw [mvfderiv_neg]
  exact norm_neg (mvfderiv I f x)

omit [IsManifold I 1 M] in
/-- The triangle inequality for `|d(f+g)|_g`, at a point where both are differentiable. -/
theorem dfNorm_add_le {f g : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) :
    dfNorm I (f + g) x ≤ dfNorm I f x + dfNorm I g x := by
  unfold dfNorm
  rw [mvfderiv_add hf hg]
  exact norm_add_le (mvfderiv I f x) (mvfderiv I g x)

omit [IsManifold I 1 M] in
/-- **Riesz.**  If the vector field `X` represents `df` at `x`, the fibre norms agree.  Proved
through `innerSL_apply_norm`, so no completeness of the fibre is required. -/
theorem dfNorm_eq_of_representative {f : M → ℝ} {X : ∀ x : M, TangentSpace I x} {x : M}
    (hX : ∀ w : TangentSpace I x, mvfderiv I f x w = ⟪X x, w⟫) :
    dfNorm I f x = ‖X x‖ := by
  unfold dfNorm
  rw [show (mvfderiv I f x) = (innerSL ℝ (X x)) from by ext w; exact hX w]
  exact innerSL_apply_norm ℝ (X x)

variable [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

/-- **Regularity of `|df|_g`, discharged.**  If `df` is represented by a continuous vector field
— i.e. `f` has a continuous gradient — then `x ↦ |df|_g(x)` is continuous.  Mathlib has no
lemma giving continuity of the norm of a section of a Riemannian bundle; this derives it from
`Continuous.inner_bundle`. -/
theorem continuous_dfNorm_of_representative {f : M → ℝ} {X : ∀ x : M, TangentSpace I x}
    (hcont : Continuous (fun x : M ↦
      (TotalSpace.mk' E x (X x) : TotalSpace E (fun x : M ↦ TangentSpace I x))))
    (hX : ∀ (x : M) (w : TangentSpace I x), mvfderiv I f x w = ⟪X x, w⟫) :
    Continuous (dfNorm I f) := by
  have h1 : Continuous fun x : M ↦ ⟪X x, X x⟫ := hcont.inner_bundle hcont
  have h2 : Continuous fun x : M ↦ ‖X x‖ := by
    simp only [norm_eq_sqrt_real_inner]
    exact h1.sqrt
  exact h2.congr (fun x ↦ (dfNorm_eq_of_representative I (hX x)).symm)


end Diff

/-! ## 4.  The spaces `W^{0,2}_δ` and `W^{1,2}_δ` -/

section Space

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)

/-- `f ∈ W^{0,2}_δ`: `∫ |f|² ρ^{2δ} dV_g < ∞`. -/
def MemW02 (rho : M → ℝ) (δ : ℝ) (f : M → ℝ) : Prop :=
  MemLp f 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ)))

/-- **`f ∈ W^{1,2}_δ`**: `∫ |f|² ρ^{2δ} dV_g + ∫ |df|²_g ρ^{2δ+2} dV_g < ∞`.

Note the exponents: `2δ` on the `j = 0` term and `2δ + 2` on the `j = 1` term — the weight RISES
with the derivative order. -/
def MemW12Pointwise (rho : M → ℝ) (δ : ℝ) (f : M → ℝ) : Prop :=
  MemW02 I μ b rho δ f ∧
    MemLp (dfNorm I f) 2 ((riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ + 2)))


theorem MemW12Pointwise.zero {rho : M → ℝ} (δ : ℝ) : MemW12Pointwise I μ b rho δ (fun _ ↦ (0:ℝ)) := by
  refine ⟨MemLp.zero', ?_⟩
  rw [show dfNorm I (fun _ : M ↦ (0:ℝ)) = fun _ ↦ (0:ℝ) from dfNorm_const I 0]
  exact MemLp.zero'


/-- **`W^{1,2}_δ` is closed under addition.**  The differentiability hypotheses are what make
`d(f+g) = df + dg` available; the measurability hypothesis is the one Mathlib cannot supply
(see the module docstring). -/
theorem MemW12Pointwise.add {rho : M → ℝ} {δ : ℝ} {f g : M → ℝ}
    (hf : MemW12Pointwise I μ b rho δ f) (hg : MemW12Pointwise I μ b rho δ g)
    (hfd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hgd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (hmeas : AEStronglyMeasurable (dfNorm I (f + g))
      ((riemannianMeasure (M := M) I μ b).withDensity (wt rho (2 * δ + 2)))) :
    MemW12Pointwise I μ b rho δ (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  refine MemLp.of_le (hf.2.add hg.2) hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have h1 : ‖dfNorm I (f + g) x‖ = dfNorm I (f + g) x :=
    Real.norm_of_nonneg (dfNorm_nonneg I _ x)
  have h2 : dfNorm I f x + dfNorm I g x ≤ ‖(dfNorm I f + dfNorm I g) x‖ := by
    rw [Pi.add_apply,
      Real.norm_of_nonneg (add_nonneg (dfNorm_nonneg I f x) (dfNorm_nonneg I g x))]
  rw [h1]
  exact le_trans (dfNorm_add_le I (hfd x) (hgd x)) h2


end Space

/-! ## 5.  Non-vacuity: the scale on `Set.Icc (0:ℝ) 1`

The manifold has two provably distinct charts (`SteklovLean.charts_ne`), so the cocycle
hypothesis behind the measure is genuinely exercised. -/

namespace Icc

open REF

attribute [local instance] REF.RBstd


/-! ## 6.  Why this is NOT the Sobolev space -/

section Refute

/-! ### 6.1  Definitional unfolding: the exponents really are `2δ` (j=0) and `2δ+2` (j=1). -/


/-! ### 6.2  The gradient term is JUNK-VALUED. -/


/-! ### 6.3  Quantitative measure of coordinate intervals. -/


/-! ### 6.4  A divergent weighted integral. -/


/-! ### 6.5  The space is not everything: an explicit function OUTSIDE it (with `ρ ≡ 1`). -/


/-! ### 6.6  `δ` genuinely moves the space, for a strictly positive weight. -/


end Refute

end Icc

end SteklovLean.Pointwise

end

section RefuterAxioms


end RefuterAxioms

module

public import Mathlib.Analysis.Complex.Isometry
public import SteklovLean.Costa.CompactJacobiOperator
public import SteklovLean.Costa.CompactPotentialSymmetry
public import SteklovLean.Costa.ComplexTorusSymmetries
public import SteklovLean.LaplacianComposition

@[expose] public section

/-! Actual real smooth pullbacks and Jacobi commutation for the article generators. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold Filter InnerProductSpace Laplacian
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate

lemma IsCostaTorusHolomorphic.contMDiff_real {s : CostaParameterTorus → CostaParameterTorus}
    (hs : IsCostaTorusHolomorphic s) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s := by
  intro q
  apply contMDiffAt_iff.mpr
  refine ⟨hs.1.continuousAt, ?_⟩
  convert! ((hs.2 q).contDiffAt.restrict_scalars ℝ).contDiffWithinAt using 1

lemma IsCostaTorusAntiholomorphic.contMDiff_real {s : CostaParameterTorus → CostaParameterTorus}
    (hs : IsCostaTorusAntiholomorphic s) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s := by
  intro q
  apply contMDiffAt_iff.mpr
  refine ⟨hs.1.continuousAt, ?_⟩
  have ha : ContDiffAt ℝ ∞ (fun z : ℂ ↦ costaTorusChart (s q)
      (s ((costaTorusChart q).symm (conj z)))) (conj (costaTorusChart q q)) :=
    (hs.2 q).contDiffAt.restrict_scalars ℝ
  have h := ha.comp
    (f := fun z : ℂ ↦ conj z) (costaTorusChart q q) Complex.conjCLE.contDiff.contDiffAt
  simp only [Function.comp_def, conj_conj] at h
  convert! h.contDiffWithinAt using 1

lemma contMDiff_costaTorusConj_real : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ costaTorusConj :=
  isCostaTorusAntiholomorphic_conj.contMDiff_real

lemma contMDiff_costaTorusQuarterTurn_real : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ costaTorusQuarterTurn :=
  isCostaTorusHolomorphic_quarterTurn.contMDiff_real

def costaCompactConjPullback : costaCompactC2ScalarDomain →ₗ[ℝ] costaCompactC2ScalarDomain where
  toFun u := ⟨u.val ∘ costaTorusConj, u.property.comp (contMDiff_costaTorusConj_real.of_le (by simp))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def costaCompactQuarterTurnPullback : costaCompactC2ScalarDomain →ₗ[ℝ] costaCompactC2ScalarDomain where
  toFun u := ⟨u.val ∘ costaTorusQuarterTurn, u.property.comp (contMDiff_costaTorusQuarterTurn_real.of_le (by simp))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma complex_laplacian_conj (f : ℂ → ℝ) (z : ℂ) :
    laplacian (fun w ↦ f (conj w)) z = laplacian f (conj z) :=
  SteklovLean.LaplacianComposition.laplacian_isometry Complex.conjLIE f z

lemma complex_laplacian_I_mul (f : ℂ → ℝ) (z : ℂ) :
    laplacian (fun w ↦ f (I * w)) z = laplacian f (I * z) := by
  have h := SteklovLean.LaplacianComposition.laplacian_isometry (rotation ⟨I, by simp [Submonoid.unitSphere]⟩) f z
  exact h

lemma costaCompactScalarLaplacian_conj (u : costaCompactC2ScalarDomain) (q : CostaParameterTorus) :
    costaCompactScalarLaplacian (costaCompactConjPullback u) q =
      costaCompactScalarLaplacian u (costaTorusConj q) := by
  induction q using Quotient.inductionOn with
  | _ z =>
    rw [costaTorusConj_coe]
    change costaCompactScalarLaplacian _ (costaTorusProjection z) =
      costaCompactScalarLaplacian u (costaTorusProjection (conj z))
    rw [costaCompactScalarLaplacian_lift, costaCompactScalarLaplacian_lift]
    have he : ((costaCompactConjPullback u).val ∘ costaTorusProjection) =
        (fun w : ℂ ↦ (u.val ∘ costaTorusProjection) (conj w)) := by
      funext w
      exact congrArg u.val (costaTorusConj_coe w)
    rw [he]
    exact complex_laplacian_conj _ _

lemma costaCompactScalarLaplacian_quarterTurn (u : costaCompactC2ScalarDomain) (q : CostaParameterTorus) :
    costaCompactScalarLaplacian (costaCompactQuarterTurnPullback u) q =
      costaCompactScalarLaplacian u (costaTorusQuarterTurn q) := by
  induction q using Quotient.inductionOn with
  | _ z =>
    rw [costaTorusQuarterTurn_coe]
    change costaCompactScalarLaplacian _ (costaTorusProjection z) =
      costaCompactScalarLaplacian u (costaTorusProjection (I * z))
    rw [costaCompactScalarLaplacian_lift, costaCompactScalarLaplacian_lift]
    have he : ((costaCompactQuarterTurnPullback u).val ∘ costaTorusProjection) =
        (fun w : ℂ ↦ (u.val ∘ costaTorusProjection) (I * w)) := by
      funext w
      exact congrArg u.val (costaTorusQuarterTurn_coe w)
    rw [he]
    exact complex_laplacian_I_mul _ _

lemma costaCompactJacobiOperator_conj (u : costaCompactC2ScalarDomain) (q : CostaParameterTorus) :
    costaCompactJacobiOperator (costaCompactConjPullback u) q =
      costaCompactJacobiOperator u (costaTorusConj q) := by
  change costaCompactScalarLaplacian (costaCompactConjPullback u) q +
    costaCompactifiedPotential q * u.val (costaTorusConj q) =
    costaCompactScalarLaplacian u (costaTorusConj q) +
      costaCompactifiedPotential (costaTorusConj q) * u.val (costaTorusConj q)
  rw [costaCompactScalarLaplacian_conj, costaCompactifiedPotential_conj]

lemma costaCompactJacobiOperator_quarterTurn (u : costaCompactC2ScalarDomain) (q : CostaParameterTorus) :
    costaCompactJacobiOperator (costaCompactQuarterTurnPullback u) q =
      costaCompactJacobiOperator u (costaTorusQuarterTurn q) := by
  change costaCompactScalarLaplacian (costaCompactQuarterTurnPullback u) q +
    costaCompactifiedPotential q * u.val (costaTorusQuarterTurn q) =
    costaCompactScalarLaplacian u (costaTorusQuarterTurn q) +
      costaCompactifiedPotential (costaTorusQuarterTurn q) * u.val (costaTorusQuarterTurn q)
  rw [costaCompactScalarLaplacian_quarterTurn, costaCompactifiedPotential_quarterTurn]

end SteklovLean.Costa

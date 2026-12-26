module

public import SteklovLean.Costa.HolderJacobiPoissonReduction
public import SteklovLean.Costa.HolderPoissonSource

@[expose] public section

/-! The actual full Holder Jacobi solution obtained from Poisson regularity. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Filter
open scoped Topology Classical NNReal

set_option backward.isDefEq.respectTransparency false

local instance costaFullJacobiHolderSourceNormedGroup (α : ℝ≥0) : NormedAddCommGroup (CostaCompactHolderSource α) := by
  exact AddSubgroupClass.normedAddCommGroup (CostaCompactHolderSource α)

local instance costaFullJacobiHolderTargetNormedGroup (α : ℝ≥0) : NormedAddCommGroup (CostaCompactHolderTarget α) := by
  exact AddSubgroupClass.normedAddCommGroup (CostaCompactHolderTarget α)

local instance costaFullJacobiHolderSourceNormedSpace (α : ℝ≥0) : NormedSpace ℝ (CostaCompactHolderSource α) := by
  exact Submodule.normedSpace (𝕜 := ℝ) (R := ℝ)
    (E := CompactHolderTwoJet (X := CostaParameterTorus) (E := ℂ) (F := ℝ) α)
    (compactHolderC2Graph (F := ℝ) α costaTorusProjection)

lemma costaArticle_equivariant_integral_zero (f : C(CostaParameterTorus, ℝ))
    (hf : ∀ e : costaArticleSymmetryGroup, ∀ q,
      f (costaArticleFullTorusAction e q) = costaArticleCharacter e * f q) :
    ∫ q, f q ∂costaTorusHaarProbability = 0 := by
  let e : costaArticleSymmetryGroup := costaArticleDihedralEquiv (.sr 3)
  have he : costaArticleCharacter e = -1 := costaDihedralCharacter_named_generators.2.2
  have hi := (measurePreserving_costaArticleFullTorusAction e).integral_comp
    (costaArticleFullTorusAction e).toHomeomorph.measurableEmbedding f
  have hfun : (fun q ↦ f (costaArticleFullTorusAction e q)) = fun q ↦ -f q := by
    funext q
    rw [hf e q, he, neg_one_mul]
  rw [hfun, integral_neg] at hi
  linarith

lemma costaHolderContinuousJacobiInverse_integral_zero (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (f : CostaCompactHolderTarget α) :
    ∫ q, costaHolderContinuousJacobiInverse hN α f q ∂costaTorusHaarProbability = 0 :=
  costaArticle_equivariant_integral_zero _ (costaHolderContinuousJacobiInverse_equivariant hN α f)

lemma costaHolderJacobiInverseZeroOrder_mean_zero (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : α < 1) (f : CostaCompactHolderTarget α) :
    costaHaarMean (costaHolderTargetToHaarL2 α (costaHolderJacobiInverseZeroOrder hN α hα f)) = 0 := by
  change costaHaarMean (costaContinuousToHaarL2 (costaHolderContinuousJacobiInverse hN α f)) = 0
  rw [costaHaarMean_continuous_integral]
  exact costaHolderContinuousJacobiInverse_integral_zero hN α f

def costaFullHolderJacobiInverse (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) :
    CostaCompactHolderTarget α →L[ℝ] CostaCompactHolderSource α :=
  (costaHolderPoissonInverse α hα hα1).comp (costaHolderJacobiPoissonRightHandSide hN α hα1)

lemma costaFullHolderJacobiInverse_toHaarL2 (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) (f : CostaCompactHolderTarget α)
    (hf : ∀ e : costaArticleSymmetryGroup, ∀ q,
      costaHolderTargetToContinuous α f (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * costaHolderTargetToContinuous α f q) :
    costaHolderSourceToHaarL2 α (costaFullHolderJacobiInverse hN α hα hα1 f) =
      costaHolderTargetToHaarL2 α (costaHolderJacobiInverseZeroOrder hN α hα1 f) := by
  change costaHolderSourceToHaarL2 α (costaHolderPoissonInverse α hα hα1
    (costaHolderJacobiPoissonRightHandSide hN α hα1 f)) = _
  rw [costaHolderPoissonInverse_toHaarL2]
  have hr : costaHaarMean (costaHolderTargetToHaarL2 α (costaHolderJacobiPoissonRightHandSide hN α hα1 f)) = 0 :=
    (costaHaarMean_continuous_integral _).trans
      (costaHolderJacobiPoissonRightHandSide_integral_zero hN α hα1 f hf)
  exact costaClosedLaplacian_zero_mean_solution_unique
    (costaMeanZeroPoissonInverse_solves _ hr)
    (costaHolderJacobiPoisson_closed_graph hN α hα1 f hf)
    (costaMeanZeroPoissonInverse_mean _) (costaHolderJacobiInverseZeroOrder_mean_zero hN α hα1 f)

lemma costaFullHolderJacobiInverse_toContinuous (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) (f : CostaCompactHolderTarget α)
    (hf : ∀ e : costaArticleSymmetryGroup, ∀ q,
      costaHolderTargetToContinuous α f (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * costaHolderTargetToContinuous α f q) :
    costaHolderSourceToContinuous α (costaFullHolderJacobiInverse hN α hα hα1 f) =
      costaHolderContinuousJacobiInverse hN α f := by
  apply costaContinuousToHaarL2_injective
  exact costaFullHolderJacobiInverse_toHaarL2 hN α hα hα1 f hf

lemma costaFullHolderJacobiInverse_equivariant (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) (f : CostaCompactHolderTarget α)
    (hf : ∀ e : costaArticleSymmetryGroup, ∀ q,
      costaHolderTargetToContinuous α f (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * costaHolderTargetToContinuous α f q) :
    ∀ e : costaArticleSymmetryGroup, ∀ q,
      (costaFullHolderJacobiInverse hN α hα hα1 f).val.1 (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * (costaFullHolderJacobiInverse hN α hα hα1 f).val.1 q := by
  change ∀ e q, costaHolderSourceToContinuous α (costaFullHolderJacobiInverse hN α hα hα1 f)
      (costaArticleFullTorusAction e q) = costaArticleCharacter e *
        costaHolderSourceToContinuous α (costaFullHolderJacobiInverse hN α hα hα1 f) q
  rw [costaFullHolderJacobiInverse_toContinuous hN α hα hα1 f hf]
  exact costaHolderContinuousJacobiInverse_equivariant hN α f

lemma costaFullHolderJacobiInverse_solves (hN : CostaNoEquivariantKernel)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1) (f : CostaCompactHolderTarget α)
    (hf : ∀ e : costaArticleSymmetryGroup, ∀ q,
      costaHolderTargetToContinuous α f (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * costaHolderTargetToContinuous α f q) :
    costaHolderJacobi α hα1.le (costaFullHolderJacobiInverse hN α hα hα1 f) = f := by
  apply costaHolderTargetToHaarL2_injective α
  apply costaHaarJacobiClosedRealization.mem_graph_snd_inj
    (costaHolderJacobi_closed_graph α hα1.le (costaFullHolderJacobiInverse hN α hα hα1 f))
    (costaHolderContinuousJacobiInverse_solves hN α f hf)
  exact congrArg costaContinuousToHaarL2 (costaFullHolderJacobiInverse_toContinuous hN α hα hα1 f hf)


end SteklovLean.Costa

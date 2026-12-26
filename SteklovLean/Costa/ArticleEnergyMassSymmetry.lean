module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import SteklovLean.Costa.ArticleBoundaryEquiv
public import SteklovLean.Costa.ArticleEnergyMassExtension
public import SteklovLean.Costa.ArticleEnergyPullback

@[expose] public section

/-! The energy action preserves the physical mass form. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace SteklovLean.Costa
open MeasureTheory
open scoped NNReal

theorem costaArticlePhysicalHoleEnergyPullback_mass
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup)
    (he : MeasurePreserving (costaPhysicalBoundaryAction ε e)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (u v : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    inner ℝ (costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε ha hn α
        (costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he
          (costaPhysicalBoundaryAction_measurableEmbedding ε e) u))
      (costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he
        (costaPhysicalBoundaryAction_measurableEmbedding ε e) v) =
    inner ℝ (costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε ha hn α u) v := by
  let E := costaArticlePhysicalHoleEnergySourceToCompletion hHM ε hε ha hn α
  let P := costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he
    (costaPhysicalBoundaryAction_measurableEmbedding ε e)
  let T := costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε ha hn α
  have hd : DenseRange E := costaArticlePhysicalHoleEnergySourceToCompletion_denseRange
    hHM ε hε ha hn α
  change inner ℝ (T (P u)) (P v) = inner ℝ (T u) v
  refine hd.induction_on u ?_ ?_
  · exact isClosed_eq ((T.continuous.comp P.continuous).inner continuous_const)
      (T.continuous.inner continuous_const)
  · intro a
    refine hd.induction_on v ?_ ?_
    · exact isClosed_eq (continuous_const.inner P.continuous)
        (continuous_const.inner continuous_id)
    · intro b
      have hm (x y : CostaPhysicalHoleWeightedSource hHM ε hε α) :
          inner ℝ (T (E x)) (E y) =
            ∫ q, costaPhysicalHoleWeightedSourceValue hHM ε hε α x q *
              costaPhysicalHoleWeightedSourceValue hHM ε hε α y q
                ∂costaPhysicalHoleFlatAreaMeasure ε := by
        change inner ℝ (costaArticlePhysicalHoleCompletedMassCorrection hHM ε hε ha hn α
          (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε ha hn α
            ⟨x⟩)) (costaArticlePhysicalHoleEnergyCompletionEmbedding hHM ε hε ha hn α ⟨y⟩) = _
        rw [costaArticlePhysicalHoleCompletedMassCorrection_apply,
          costaArticlePhysicalHoleMassCorrection_weakEquation]
      change inner ℝ (T (P (E a))) (P (E b)) = inner ℝ (T (E a)) (E b)
      have hP (x : CostaPhysicalHoleWeightedSource hHM ε hε α) :
          P (E x) = E (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e x) :=
        costaArticlePhysicalHoleEnergyPullback_apply hHM ε hε ha hn α e he
          (costaPhysicalBoundaryAction_measurableEmbedding ε e) x
      calc
        _ = inner ℝ (T (E (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e a)))
            (E (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e b)) :=
          congrArg₂ (fun x y => inner ℝ (T x) y) (hP a) (hP b)
        _ = _ := by
          refine (hm _ _).trans (?_)
          refine (show (∫ q, costaPhysicalHoleWeightedSourceValue hHM ε hε α
              (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e a) q *
              costaPhysicalHoleWeightedSourceValue hHM ε hε α
                (costaPhysicalHoleWeightedSourcePullback hHM ε hε α e b) q
                ∂costaPhysicalHoleFlatAreaMeasure ε) = _ from ?_).trans (hm a b).symm
          calc
            _ = ∫ q, (fun r => costaPhysicalHoleWeightedSourceValue hHM ε hε α a r *
                  costaPhysicalHoleWeightedSourceValue hHM ε hε α b r)
                  (costaPhysicalHoleAction ε e q) ∂costaPhysicalHoleFlatAreaMeasure ε := by
              apply integral_congr_ae
              filter_upwards [] with q
              have hx := congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℝ) => f q)
                (costaPhysicalHoleWeightedSourceValuePullback_eq hHM ε hε α e a)
              have hy := congrArg (fun f : C(CostaPhysicalHoleCarrier ε, ℝ) => f q)
                (costaPhysicalHoleWeightedSourceValuePullback_eq hHM ε hε α e b)
              exact congrArg₂ (· * ·) hx hy
            _ = _ := costaPhysicalHoleAction_integral_comp ε e
              (fun r => costaPhysicalHoleWeightedSourceValue hHM ε hε α a r *
                costaPhysicalHoleWeightedSourceValue hHM ε hε α b r)

/-- The raw energy action preserves the real inner product. -/
theorem costaArticlePhysicalHoleEnergyPullback_inner
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (ha : ε < costaBoundaryAtlasRadius hHM)
    (hn : ε < costaBoundaryNormalRadius hHM) (α : ℝ≥0)
    (e : costaArticleSymmetryGroup)
    (he : MeasurePreserving (costaPhysicalBoundaryAction ε e)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha)
      (costaPhysicalHoleBoundaryRiemannianMeasure hHM ε hε ha))
    (u v : costaArticlePhysicalHoleEnergyCompletion hHM ε hε ha hn α) :
    inner ℝ (costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he
      (costaPhysicalBoundaryAction_measurableEmbedding ε e) u)
      (costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he
        (costaPhysicalBoundaryAction_measurableEmbedding ε e) v) = inner ℝ u v := by
  let P := costaArticlePhysicalHoleEnergyPullback hHM ε hε ha hn α e he
    (costaPhysicalBoundaryAction_measurableEmbedding ε e)
  let L : _ →ₗᵢ[ℝ] _ := ⟨P.toLinearMap,
    costaArticlePhysicalHoleEnergyPullback_norm hHM ε hε ha hn α e he
      (costaPhysicalBoundaryAction_measurableEmbedding ε e)⟩
  exact L.inner_map_map u v

end SteklovLean.Costa

module

public import SteklovLean.Costa.ArticleBoundaryMass
public import SteklovLean.Costa.ArticleCompactTestBounds

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set
open scoped NNReal RealInnerProductSpace
set_option maxHeartbeats 4000000

theorem costaArticle_weak_mode_pairing_bound (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s (hs : 0 < s), s < δ →
    ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
      (α : ℝ≥0) (m : ℝ) (_hm : 0 < m)
      (_hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
        (costaPhysicalBoundaryToRegular H s ha q)))
      (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
    let V := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
    (∀ v, inner ℝ U v = (costaCompactifiedPotentialSup + 1) * inner ℝ (V U) (V v)) →
    ∀ (u : costaCompactC2ScalarDomain) (_hh : MemHolder α (costaCompactC2Hessian u)),
    u.val (costaTorusProjection omega) = 0 →
    |inner ℝ (costaContinuousToHaarL2 (costaCompactJacobiContinuousOperator u))
      (costaPhysicalHoleZeroExtension s (V U))| ≤
      s * (2 / Real.sqrt m * ((1 + 2 * Real.pi) * ‖costaCompactC2Gradient u‖) * ‖U‖) := by
  obtain ⟨a,ha',ht⟩ := costaArticle_weak_mode_test H
  obtain ⟨b,hb,hr⟩ := costaArticleCompactTest_robin_bound H
  obtain ⟨c,hc,hl⟩ := costaArticleBoundary_mass_le H
  refine ⟨min a (min b c),lt_min ha' (lt_min hb hc),?_⟩
  intro s hs hd ha hn α m hm hf U V hmode u hh hu
  obtain ⟨h1,h2,h3⟩ := (show s < a ∧ s < b ∧ s < c by simpa using hd)
  rw [ht s hs h1 ha hn α m hm hf U hmode u hh]
  let μ := costaPhysicalHoleBoundaryRiemannianMeasure H s hs ha
  let : IsFiniteMeasure μ := costaPhysicalHoleBoundaryRiemannianMeasure_isFinite H s hs ha
  have hsup := hr s hs h2 ha hn α u hh hu
  have hL := (costaBoundary_toLp_norm_bound μ s hs (hl s hs h3 ha) _).trans
    (mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _))
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine (mul_le_mul hL (costaArticleCompletedTrace_norm_le H s hs ha hn α m hm hf U)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [Real.sqrt_div hs.le,Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by norm_num]
  apply le_of_eq
  conv_rhs => lhs; rw [← Real.mul_self_sqrt hs.le]
  ring

end SteklovLean.Costa

module

public import SteklovLean.Costa.ArticleCompletedTrace
public import SteklovLean.Costa.ArticleGreenWeak
public import SteklovLean.Costa.ArticleLaplacianPartsFromGlobalGreen
public import SteklovLean.Costa.ArticleTorusExtension

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
attribute [local instance] boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
attribute [local instance] weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

variable (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (α : ℝ≥0) (u : costaCompactC2ScalarDomain)
    (hh : MemHolder α (costaCompactC2Hessian u))

def costaCompactTestInclusion : C(CostaPhysicalHoleCarrier s,CostaParameterTorus) :=
  ⟨Subtype.val,continuous_subtype_val⟩

include hh in
lemma hess_holder : MemHolder α ((costaCompactC2Hessian u).comp (costaCompactTestInclusion s)) := by
  have h : HolderWith (nnHolderNorm α (costaCompactC2Hessian u)) α
      ((costaCompactC2Hessian u).comp (costaCompactTestInclusion s)) :=
    fun x y => hh.holderWith x.val y.val
  exact h.memHolder

lemma lift_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : C(CostaParameterTorus,F)) (g : C(CostaParameterTorus,ℂ →L[ℝ] F))
    (hd : ∀ z, HasFDerivAt (f ∘ costaTorusProjection) (g (costaTorusProjection z)) z)
    (z : costaPhysicalHoleInteriorLift s) :
    HasFDerivAt (openLiftReading (costaPhysicalHoleInteriorLift s)
      (costaPhysicalHoleInteriorReading s) (f.comp (costaCompactTestInclusion s)))
      ((g.comp (costaCompactTestInclusion s)) (costaPhysicalHoleInteriorReading s z)) z.val := by
  apply (hd z.val).congr_of_eventuallyEq
  filter_upwards [(costaPhysicalHoleInteriorLift_isOpen s).mem_nhds z.property] with w hw
  exact openLiftReading_mem _ _ _ ⟨w,hw⟩

/-- Restriction of a torus test to the real exterior. The stored zeroth
coordinate is divided by the weight, while its first jet is unscaled. -/
def costaArticleCompactTest (hh : MemHolder α (costaCompactC2Hessian u)) :
    CostaPhysicalHoleWeightedSource H s hs α := by
  let w := costaPhysicalHoleWeight H s
  let hw := costaPhysicalHoleWeight_pos H s hs
  let f : C(CostaParameterTorus,ℝ) := ⟨u.val,u.property.continuous⟩
  let v : C(CostaPhysicalHoleCarrier s,ℝ) :=
    ⟨fun q => f q.val / w q, (f.continuous.comp continuous_subtype_val).div w.continuous
      (fun q => (hw q).ne')⟩
  let G := (costaCompactC2Gradient u).comp (costaCompactTestInclusion s)
  let T := (costaCompactC2Hessian u).comp (costaCompactTestInclusion s)
  let A := scaledLocalHolderOfMemHolder (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α w hw T (hess_holder s α u hh)
  refine ⟨(v,G,A),?_,?_⟩
  · intro z
    change HasFDerivAt (openLiftReading _ _ (localWeightedHolderScalarMultiplier w v))
      (G (costaPhysicalHoleInteriorReading s z)) z.val
    have he : localWeightedHolderScalarMultiplier w v = f.comp (costaCompactTestInclusion s) := by
      ext q
      exact mul_div_cancel₀ (f q.val) (hw q).ne'
    rw [he]
    exact lift_deriv s f _ (costaCompactC2Gradient_hasFDerivAt u) z
  · intro z
    change HasFDerivAt (openLiftReading _ _ G)
      (scaledLocalHolderToContinuous α w hw A (costaPhysicalHoleInteriorReading s z)) z.val
    unfold A
    rw [scaledLocalHolderOfMemHolder_toContinuous]
    exact lift_deriv s _ _ (costaCompactC2Hessian_hasFDerivAt u) z

theorem costaArticleCompactTest_value (q : CostaPhysicalHoleCarrier s) :
    costaPhysicalHoleWeightedSourceValue H s hs α (costaArticleCompactTest H s hs α u hh) q =
      u.val q.val :=
  mul_div_cancel₀ (u.val q.val) (costaPhysicalHoleWeight_pos H s hs q).ne'

theorem costaArticleCompactTest_jacobi (q : CostaPhysicalHoleCarrier s) :
    costaWeightedHoleJacobiContinuousOperator H s hs α (costaArticleCompactTest H s hs α u hh) q =
      costaCompactJacobiOperator u q.val := by
  rw [costaWeightedHoleJacobiContinuousOperator_apply,costaWeightedHoleLaplacian_apply]
  let w := costaPhysicalHoleWeight H s
  let hw := costaPhysicalHoleWeight_pos H s hs
  let T := (costaCompactC2Hessian u).comp (costaCompactTestInclusion s)
  have he := scaledLocalHolderOfMemHolder_toContinuous (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ))
    α w hw T (hess_holder s α u hh)
  exact congrArg₂ (· + ·)
    ((congrArg costaFlatHessianTrace (DFunLike.congr_fun he q)).trans
      (costaCompactScalarLaplacian_eq_hessian_trace u q.val).symm)
    (congrArg (costaCompactifiedPotential q.val * ·) (costaArticleCompactTest_value H s hs α u hh q))

theorem costaArticleCompactTest_robin (hn : s < costaBoundaryNormalRadius H)
    (q : CostaPhysicalHoleBoundary s) :
    let ha := hn.trans_le (costaBoundaryNormalRadius_le H)
    costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α
      (costaArticleCompactTest H s hs α u hh) q =
      Real.exp (-costaConformalLogFactor (costaPhysicalBoundaryToRegular H s ha q)) *
        costaCompactC2Gradient u q.val (costaBoundaryFlatOutwardNormal s q) +
        s⁻¹ * u.val q.val := by
  intro ha
  rw [costaWeightedSourceBoundaryRobinContinuousOperator_apply,
    costaWeightedSourceBoundaryRobinReading_article_formula]
  exact congrArg₂ (· + ·) rfl (congrArg (s⁻¹ * ·)
    (costaArticleCompactTest_value H s hs α u hh (costaPhysicalBoundaryToHole s q)))

theorem costaPhysicalHoleZeroExtension_pairing (s : ℝ)
    (f : C(CostaParameterTorus,ℝ)) (v : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure s)) :
    inner ℝ (costaContinuousToHaarL2 f) (costaPhysicalHoleZeroExtension s v) =
      inner ℝ (costaPhysicalHoleValueL2 s (f.comp (costaCompactTestInclusion s))) v := by
  let μ := costaTorusHaarProbability
  let ν := costaPhysicalHoleFlatAreaMeasure s
  let : IsFiniteMeasure ν := costaPhysicalHoleFlatAreaMeasure_isFinite s
  let D := costaPhysicalHoleDomain s
  let Z := costaPhysicalHoleZeroExtension s v
  let F := fun q => inner ℝ (costaContinuousToHaarL2 f q) (Z q)
  have he : (∫ q, F q ∂μ) = ∫ q in D, F q ∂μ := by
    rw [← integral_indicator (costaPhysicalHoleDomain_isClosed s).measurableSet]
    apply integral_congr_ae
    filter_upwards [costaPhysicalHoleZeroExtension_outside s v] with q hq
    by_cases h : q ∈ D
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    exact (congrArg (inner ℝ (costaContinuousToHaarL2 f q)) (hq h)).trans (inner_zero_right _)
  have hem := MeasurableEmbedding.subtype_coe (costaPhysicalHoleDomain_isClosed s).measurableSet
  have h := ae_restrict_of_ae (s := D) (costaContinuousToHaarL2_coeFn f)
  unfold D at h he
  unfold μ at he
  rw [← costaPhysicalHoleFlatAreaMeasure_map_subtypeVal,hem.ae_map_iff] at h
  rw [← costaPhysicalHoleFlatAreaMeasure_map_subtypeVal,hem.integral_map] at he
  rw [L2.inner_def,L2.inner_def]
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [h,costaPhysicalHoleZeroExtension_inside s v,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν (f.comp (costaCompactTestInclusion s))] with q h1 h2 h3
  exact congrArg₂ (inner ℝ) (h1.trans h3.symm) h2

lemma cancel_shift {x y a b : ℝ} (h : x = y) (h' : x = y - a + b) : a = b := by
  linarith

/-- Testing the homogeneous completed equation cancels the shift and leaves
only the physical Robin pairing on the shrinking boundary. -/
theorem costaArticle_weak_mode_test (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s (hs : 0 < s), s < δ →
    ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
      (α : ℝ≥0) (m : ℝ) (hm : 0 < m)
      (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
        (costaPhysicalBoundaryToRegular H s ha q)))
      (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
    let V := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
    (∀ v, inner ℝ U v = (costaCompactifiedPotentialSup + 1) * inner ℝ (V U) (V v)) →
    ∀ (u : costaCompactC2ScalarDomain) (hh : MemHolder α (costaCompactC2Hessian u)),
    inner ℝ (costaContinuousToHaarL2 (costaCompactJacobiContinuousOperator u))
      (costaPhysicalHoleZeroExtension s (V U)) =
    inner ℝ (costaBoundaryPhysicalL2 H s hs ha
      (costaArticlePhysicalHoleShiftedRobinExponential H s hs ha *
        costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α
          (costaArticleCompactTest H s hs α u hh)))
      (costaArticleCompletedTrace H s hs ha hn α m hm hf U) := by
  obtain ⟨δ,hd,_,hg⟩ := costaArticlePhysicalHoleGreenIdentity_of_globalGreen H
  refine ⟨δ,hd,?_⟩
  intro s hs hδ ha hn α m hm hf U V hmode u hh
  let w := costaArticleCompactTest H s hs α u hh
  let f := costaWeightedHoleJacobiContinuousOperator H s hs α w
  let g := costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α w
  let a := costaArticleShiftedVolumeDatum H s hs α w f
  let E := costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α
  let x : costaArticlePhysicalHoleEnergySource H s hs ha hn α := ⟨w⟩
  have he : costaArticlePhysicalHoleMixedWeakSolution H s hs ha hn m hm hf α a g = E x :=
    costaArticleGreen_weakSolution_eq H s hs ha hn m hm hf α w f g (hg s hs hδ α w)
  have hmix := costaArticleCompletedTrace_mixed H s hs ha hn α m hm hf a g U
  have hR : inner ℝ (E x) U =
      (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α a g).fromCompletion U := by
    rw [← he]
    exact InnerProductSpace.toDual_symm_apply
  have ha' : costaPhysicalHoleValueL2 s a =
      (costaCompactifiedPotentialSup+1) • V (E x) - costaPhysicalHoleValueL2 s f := by
    unfold a costaArticleShiftedVolumeDatum V E
    rw [map_sub,map_smul,costaArticlePhysicalHoleCompletedValueL2_apply]
  have hJ : (costaCompactJacobiContinuousOperator u).comp (costaCompactTestInclusion s) = f :=
    ContinuousMap.ext (fun q => (costaArticleCompactTest_jacobi H s hs α u hh q).symm)
  rw [costaPhysicalHoleZeroExtension_pairing,hJ]
  have htest := hmode (E x)
  rw [real_inner_comm (E x) U, real_inner_comm (V (E x)) (V U)] at htest
  rw [← hR,ha',inner_sub_left,real_inner_smul_left] at hmix
  exact cancel_shift htest hmix

end SteklovLean.Costa

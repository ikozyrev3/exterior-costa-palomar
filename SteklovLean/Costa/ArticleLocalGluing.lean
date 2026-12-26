module

public import SteklovLean.Costa.ArticleValueDetermination

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open MeasureTheory Set Filter
open scoped Topology NNReal RealInnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] boundaryHessianCovectorNormedAddCommGroup boundaryHessianCovectorNormedSpace
  boundaryHessianTensorNormedAddCommGroup boundaryHessianTensorNormedSpace
  weightedRobinSourceNormedAddCommGroup weightedRobinSourceNormedSpace

local notation "T" => CostaParameterTorus
local notation "X" => CostaPhysicalHoleCarrier
local notation "π₀" => costaTorusProjection
local notation "D₁" => costaCompactC2Gradient
local notation "D₂" => costaCompactC2Hessian

lemma glue_derivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (hn : s < costaBoundaryNormalRadius H) {O : Set T} (ho : IsOpen O)
    (f g : T → F) (df dg : C(T,ℂ →L[ℝ] F))
    (hf : ∀ z, HasFDerivAt (f ∘ π₀) (df (π₀ z)) z)
    (hg : ∀ z, HasFDerivAt (g ∘ π₀) (dg (π₀ z)) z)
    (he : ∀ q : X s, q.val ∈ O → f q.val = g q.val) :
    ∀ q : X s, q.val ∈ O → df q.val = dg q.val := by
  let A : Set (X s) := Subtype.val ⁻¹' O
  have ha : IsOpen A := ho.preimage continuous_subtype_val
  intro q
  change q ∈ A → _
  rw [imp_iff_not_or]
  refine (costaPhysicalHoleInteriorReading_denseRange H s hs hn).induction_on q
    (ha.isClosed_compl.union (isClosed_eq (df.continuous.comp continuous_subtype_val)
      (dg.continuous.comp continuous_subtype_val))) ?_
  intro z
  rw [← imp_iff_not_or]
  intro hz
  have h : f ∘ π₀ =ᶠ[𝓝 z.val] g ∘ π₀ := by
    filter_upwards [(costaPhysicalHoleInteriorLift_isOpen s).mem_nhds z.property,
      (ho.preimage isCoveringMap_costaTorusProjection.continuous).mem_nhds
        (show z.val ∈ π₀ ⁻¹' O from hz)] with w hw hw'
    exact he (costaPhysicalHoleInteriorReading s ⟨w,hw⟩) hw'
  exact ((hf z.val).congr_of_eventuallyEq h.symm).unique (hg z.val)

theorem costaArticle_local_jet_unique
    (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (hn : s < costaBoundaryNormalRadius H) {O : Set T} (ho : IsOpen O)
    (u v : costaCompactC2ScalarDomain)
    (he : ∀ᵐ q ∂costaPhysicalHoleFlatAreaMeasure s, q.val ∈ O → u.val q.val = v.val q.val) :
    ∀ q : X s, q.val ∈ O → u.val q.val = v.val q.val ∧
      D₁ u q.val = D₁ v q.val ∧ D₂ u q.val = D₂ v q.val := by
  let := costaArticle_area_open_pos H s hs hn
  have ho' : IsOpen ((Subtype.val : X s → T) ⁻¹' O) := ho.preimage continuous_subtype_val
  have h0 : ∀ q : X s, q.val ∈ O → u.val q.val = v.val q.val := by
    have h := Measure.eqOn_open_of_ae_eq
      (f := u.val ∘ (Subtype.val : X s → T)) (g := v.val ∘ Subtype.val)
      ((ae_restrict_iff' ho'.measurableSet).mpr he) ho'
      (u.property.continuous.comp continuous_subtype_val).continuousOn
      (v.property.continuous.comp continuous_subtype_val).continuousOn
    exact fun _ hx => h hx
  have h1 := glue_derivative H s hs hn ho u.val v.val (D₁ u) (D₁ v)
    (costaCompactC2Gradient_hasFDerivAt u) (costaCompactC2Gradient_hasFDerivAt v) h0
  have h2 := glue_derivative H s hs hn ho (D₁ u) (D₁ v) (D₂ u) (D₂ v)
    (costaCompactC2Hessian_hasFDerivAt u) (costaCompactC2Hessian_hasFDerivAt v) h1
  exact fun q hq => ⟨h0 q hq,h1 q hq,h2 q hq⟩

lemma glue_lift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℝ) (z : costaPhysicalHoleInteriorLift s) {O : Set T} (ho : IsOpen O)
    (hz : π₀ z.val ∈ O) (f : C(X s,F)) (g : T → F)
    (he : ∀ q : X s, q.val ∈ O → f q = g q.val) :
    openLiftReading (costaPhysicalHoleInteriorLift s) (costaPhysicalHoleInteriorReading s) f
      =ᶠ[𝓝 z.val] g ∘ π₀ := by
  filter_upwards [(costaPhysicalHoleInteriorLift_isOpen s).mem_nhds z.property,
    (ho.preimage isCoveringMap_costaTorusProjection.continuous).mem_nhds
      (show z.val ∈ π₀ ⁻¹' O from hz)] with w hw hw'
  exact (openLiftReading_mem _ _ f ⟨w,hw⟩).trans
    (he (costaPhysicalHoleInteriorReading s ⟨w,hw⟩) hw')

theorem costaArticle_glue_local_sources
    (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (hn : s < costaBoundaryNormalRadius H) (α : ℝ≥0)
    (v : Lp ℝ 2 (costaPhysicalHoleFlatAreaMeasure s))
    (hl : ∀ p : X s, ∃ O : Set T, IsOpen O ∧ p.val ∈ O ∧
      ∃ u : costaCompactC2ScalarDomain, MemHolder α (D₂ u) ∧
        ∀ᵐ q ∂costaPhysicalHoleFlatAreaMeasure s, q.val ∈ O → v q = u.val q.val) :
    ∃ a : CostaPhysicalHoleWeightedSource H s hs α,
      costaPhysicalHoleValueL2 s (costaPhysicalHoleWeightedSourceValue H s hs α a) = v := by
  classical
  choose O ho hp u hu hv using hl
  have he (p q : X s) (hq : q.val ∈ O p) :=
    costaArticle_local_jet_unique H s hs hn ((ho q).inter (ho p)) (u q) (u p)
      (by
        filter_upwards [hv q,hv p] with x hx hy
        exact fun h => (hx h.1).symm.trans (hy h.2)) q ⟨hp q,hq⟩
  let U := fun p => (Subtype.val : X s → T) ⁻¹' O p
  have hU (p) : IsOpen (U p) := (ho p).preimage continuous_subtype_val
  let f : C(X s,ℝ) := ⟨fun p => (u p).val p.val,by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply ((u p).property.continuous.comp continuous_subtype_val).continuousAt.congr
    filter_upwards [(hU p).mem_nhds (hp p)] with q hq
    exact (he p q hq).1.symm⟩
  let G : C(X s,ℂ →L[ℝ] ℝ) := ⟨fun p => D₁ (u p) p.val,by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply ((D₁ (u p)).continuous.comp continuous_subtype_val).continuousAt.congr
    filter_upwards [(hU p).mem_nhds (hp p)] with q hq
    exact (he p q hq).2.1.symm⟩
  let B : C(X s,ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) := ⟨fun p => D₂ (u p) p.val,by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply ((D₂ (u p)).continuous.comp continuous_subtype_val).continuousAt.congr
    filter_upwards [(hU p).mem_nhds (hp p)] with q hq
    exact (he p q hq).2.2.symm⟩
  have hb : MemHolder α B := by
    apply compact_memHolder_of_locally_holder
    intro p
    refine ⟨U p,hU p,hp p,nnHolderNorm α (D₂ (u p)),?_⟩
    intro x hx y hy
    rw [show B x = D₂ (u p) x.val from (he p x hx).2.2,
      show B y = D₂ (u p) y.val from (he p y hy).2.2]
    exact (hu p).holderWith x.val y.val
  let w := costaPhysicalHoleWeight H s
  let hw := costaPhysicalHoleWeight_pos H s hs
  let b : C(X s,ℝ) := ⟨fun q => f q / w q,
    f.continuous.div w.continuous (fun q => (hw q).ne')⟩
  let A := scaledLocalHolderOfMemHolder (F := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)) α w hw B hb
  have hbf : localWeightedHolderScalarMultiplier w b = f := by
    ext q
    exact mul_div_cancel₀ (f q) (hw q).ne'
  refine ⟨⟨(b,G,A),?_,?_⟩,?_⟩
  · intro z
    let p := costaPhysicalHoleInteriorReading s z
    change HasFDerivAt (openLiftReading _ _ (localWeightedHolderScalarMultiplier w b)) (G p) z.val
    rw [hbf]
    exact (costaCompactC2Gradient_hasFDerivAt (u p) z.val).congr_of_eventuallyEq
      (glue_lift s z (ho p) (hp p) f (u p).val fun q hq => (he p q hq).1)
  · intro z
    let p := costaPhysicalHoleInteriorReading s z
    change HasFDerivAt (openLiftReading _ _ G) (scaledLocalHolderToContinuous α w hw A p) z.val
    unfold A
    rw [scaledLocalHolderOfMemHolder_toContinuous]
    exact (costaCompactC2Hessian_hasFDerivAt (u p) z.val).congr_of_eventuallyEq
      (glue_lift s z (ho p) (hp p) G (D₁ (u p)) fun q hq => (he p q hq).2.1)
  · change costaPhysicalHoleValueL2 s (localWeightedHolderScalarMultiplier w b) = v
    rw [hbf]
    obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U hU
      (fun p _ => mem_iUnion.mpr ⟨p,hp p⟩)
    let μ := costaPhysicalHoleFlatAreaMeasure s
    let : IsFiniteMeasure μ := costaPhysicalHoleFlatAreaMeasure_isFinite s
    have hi : ∀ᵐ q ∂μ, ∀ i : I, q.val ∈ O i → v q = (u i).val q.val :=
      ae_all_iff.mpr fun i => hv i
    apply Lp.ext
    filter_upwards [hi,ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f] with q hq hf
    obtain ⟨p,hip,hqp⟩ := mem_iUnion₂.mp (hI (mem_univ q))
    exact hf.trans ((he p q hqp).1.trans (hq ⟨p,hip⟩ hqp).symm)

theorem costaArticle_representative_of_boundary_germs (H : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ (ha : s < costaBoundaryAtlasRadius H) (hn : s < costaBoundaryNormalRadius H)
        (α : ℝ≥0), 0 < α → α < 1 → ∀ (m : ℝ) (hm : 0 < m)
        (hf : ∀ q : CostaPhysicalHoleBoundary s, m ≤ Real.exp (costaConformalLogFactor
          (costaPhysicalBoundaryToRegular H s ha q)))
        (f : CostaPhysicalHoleHolderTarget H s α) (g : C(CostaPhysicalHoleBoundary s,ℝ))
        (U : costaArticlePhysicalHoleEnergyCompletion H s hs ha hn α),
      let V := costaArticlePhysicalHoleCompletedValueL2 H s hs ha hn α
      let F := costaPhysicalHoleHolderTargetToContinuous H s hs α f
      U ∈ costaArticleCharacterEnergySubmodule H s hs ha hn α →
      (∀ v, inner ℝ U v - (costaCompactifiedPotentialSup + 1) * inner ℝ (V U) (V v) =
        (costaArticlePhysicalHoleMixedForcing H s hs ha hn m hm hf α (-F) g).fromCompletion v) →
      (∀ p : CostaPhysicalHoleBoundary s, ∃ O : Set T, IsOpen O ∧ p.val ∈ O ∧
        ∃ u : costaCompactC2ScalarDomain, MemHolder α (D₂ u) ∧
          ∀ᵐ q ∂costaPhysicalHoleFlatAreaMeasure s, q.val ∈ O → V U q = u.val q.val) →
      ∃ a : CostaPhysicalHoleWeightedSource H s hs α,
        costaArticlePhysicalHoleEnergyCompletionEmbedding H s hs ha hn α ⟨a⟩ = U ∧
        a ∈ costaPhysicalHoleArticleWeightedSource H s hs α ∧
        costaWeightedHoleJacobiContinuousOperator H s hs α a = F ∧
        costaWeightedSourceBoundaryRobinContinuousOperator H s hs hn α a = g := by
  let A := costaArticle_interior_classical H
  let D := costaArticle_value_representative H
  refine ⟨min A.choose D.choose,lt_min A.choose_spec.1 D.choose_spec.1,?_⟩
  intro s hs hd ha hn α hp hl m hm hf f g U V F hU he hb
  have hloc : ∀ p : X s, ∃ O : Set T, IsOpen O ∧ p.val ∈ O ∧
      ∃ u : costaCompactC2ScalarDomain, MemHolder α (D₂ u) ∧
        ∀ᵐ q ∂costaPhysicalHoleFlatAreaMeasure s, q.val ∈ O → V U q = u.val q.val := by
    intro p
    by_cases hi : p.val ∈ interior (costaPhysicalHoleDomain s)
    · obtain ⟨O,ho,hpO,hiO⟩ := normal_exists_closure_subset isClosed_singleton
        isOpen_interior (singleton_subset_iff.mpr hi)
      obtain ⟨u,hu,hv,_⟩ := A.choose_spec.2 s hs (lt_min_iff.mp hd).1 ha hn α hp hl m hm hf
        f g U he (closure O) isClosed_closure.isCompact hiO
      refine ⟨O,ho,hpO (mem_singleton _),u,hu,?_⟩
      filter_upwards [hv] with q hq
      exact fun h => hq (subset_closure h)
    · exact hb ⟨p.val,subset_closure p.property,hi⟩
  obtain ⟨a,hv⟩ := costaArticle_glue_local_sources H s hs hn α (V U) hloc
  exact ⟨a,D.choose_spec.2 s hs (lt_min_iff.mp hd).2 ha hn α hl.le m hm hf F g U hU he a hv⟩

end SteklovLean.Costa

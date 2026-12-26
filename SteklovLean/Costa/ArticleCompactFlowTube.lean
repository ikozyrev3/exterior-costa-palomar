module

public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiffHolder.Pointwise
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.ArticleCutoffFlowHomeomorph
public import SteklovLean.Costa.EmbeddingInterfaces

@[expose] public section

/-! Compactness turns local transverse flow tubes into a uniform tube on a
compact embedded patch. The local tube hypothesis is deliberately stated as
local injectivity of the joint flow map; the geometric inverse-function step
that supplies it from transversality remains separate. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped ContDiff Topology

/-- A continuous injective map separates source points uniformly on a compact
set: image points sufficiently close have source points within any prescribed
positive distance. This supplies the base-separation hypothesis for compact
flow-tube arguments from the actual background embedding. -/
theorem exists_uniform_compact_embedding_source_separation
    {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    (K : Set X) (hK : IsCompact K) (e : X → Y)
    (he : Function.Injective e) (hecont : Continuous e) :
    ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧
      ∀ x ∈ K, ∀ y ∈ K, dist (e x) (e y) < η → dist x y < r := by
  intro r hr
  let P : Set (X × X) := K ×ˢ K
  let S : Set (X × X) := P ∩ {z | r ≤ dist z.1 z.2}
  have hP : IsCompact P := hK.prod hK
  have hdist : Continuous (fun z : X × X => dist z.1 z.2) := by fun_prop
  have hclosed : IsClosed {z : X × X | r ≤ dist z.1 z.2} :=
    isClosed_le continuous_const hdist
  have hS : IsCompact S := hP.inter_right hclosed
  let g : X × X → ℝ := fun z => dist (e z.1) (e z.2)
  have hg : Continuous g := by fun_prop
  have hpositive : ∀ z ∈ S, 0 < g z := by
    intro z hz
    rcases z with ⟨x, y⟩
    have hz' : r ≤ dist x y := hz.2
    have hdistpos : 0 < dist x y := lt_of_lt_of_le hr hz'
    have hneq : x ≠ y := by
      intro heq
      subst y
      simp at hdistpos
    have himageNe : e x ≠ e y := fun heq => hneq (he heq)
    simpa [g] using (dist_pos.mpr himageNe)
  obtain ⟨η, hη, hmin⟩ := hS.exists_forall_le' hg.continuousOn hpositive
  refine ⟨η, hη, ?_⟩
  intro x hx y hy hclose
  by_contra hnot
  have hfar : r ≤ dist x y := le_of_not_gt hnot
  have hSxy : (x, y) ∈ S := by
    change (x ∈ K ∧ y ∈ K) ∧ r ≤ dist x y
    exact ⟨⟨hx, hy⟩, hfar⟩
  have hminxy := hmin (x, y) hSxy
  simpa [g] using (not_lt_of_ge (by simpa [g] using hminxy) hclose)

/-- On a compact patch, local injectivity of the joint flow map gives a
uniformly injective flow tube, provided the base embedding separates distant
source points and small times move every point only a uniformly small amount.
The open neighborhoods and their time radii are local data, not the desired
global conclusion. -/
theorem exists_uniform_compact_flowTube_injOn
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (K : Set X) (hK : IsCompact K) (hKne : K.Nonempty)
    (e : X → Y) (F : X × ℝ → Y)
    (hlocal : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ a : ℝ, 0 < a ∧ ∀ p ∈ U, ∀ q ∈ U, ∀ s t : ℝ,
        |s| < a → |t| < a → F (p, s) = F (q, t) → p = q ∧ s = t)
    (hseparate : ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧
      ∀ x ∈ K, ∀ y ∈ K, dist (e x) (e y) < η → dist x y < r)
    (hclose : ∀ η : ℝ, 0 < η → ∃ b : ℝ, 0 < b ∧
      ∀ x ∈ K, ∀ t : ℝ, |t| < b → dist (F (x, t)) (e x) < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ s t : ℝ,
      |s| < a → |t| < a → F (x, s) = F (y, t) → x = y ∧ s = t := by
  classical
  let U : K → Set X := fun x => Classical.choose (hlocal x x.property)
  have hUopen (x : K) : IsOpen (U x) :=
    (Classical.choose_spec (hlocal x x.property)).1
  have hUself (x : K) : (x : X) ∈ U x :=
    (Classical.choose_spec (hlocal x x.property)).2.1
  let localRadius : K → ℝ := fun x =>
    Classical.choose ((Classical.choose_spec (hlocal x x.property)).2.2)
  have hlocalRadius (x : K) : 0 < localRadius x :=
    (Classical.choose_spec ((Classical.choose_spec
      (hlocal x x.property)).2.2)).1
  have hlocalInj (x : K) : ∀ p ∈ U x, ∀ q ∈ U x, ∀ s t : ℝ,
      |s| < localRadius x → |t| < localRadius x →
      F (p, s) = F (q, t) → p = q ∧ s = t :=
    (Classical.choose_spec ((Classical.choose_spec
      (hlocal x x.property)).2.2)).2

  obtain ⟨cover, hcover⟩ := hK.elim_finite_subcover U hUopen (by
    intro x hx
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hUself ⟨x, hx⟩⟩)
  have hcoverNonempty : cover.Nonempty := by
    rcases hKne with ⟨x, hx⟩
    rcases mem_iUnion₂.1 (hcover hx) with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  obtain ⟨i₀, hi₀, hmin⟩ := cover.exists_min_image localRadius hcoverNonempty
  let r := localRadius i₀
  have hr : 0 < r := hlocalRadius i₀
  obtain ⟨rLeb, hrLeb, hLeb⟩ :=
    lebesgue_number_lemma_of_metric hK
      (fun i : cover => hUopen i.val) (by
        intro x hx
        rcases mem_iUnion₂.1 (hcover hx) with ⟨i, hi, hxi⟩
        exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  obtain ⟨η, hη, hsep⟩ := hseparate rLeb hrLeb
  obtain ⟨b, hb, hsmallMove⟩ := hclose (η / 3) (by linarith)
  let a := min r b
  have ha : 0 < a := lt_min hr hb
  refine ⟨a, ha, ?_⟩
  intro x hx y hy s t hs ht hEq
  obtain ⟨i, hball⟩ := hLeb x hx
  have hxU : x ∈ U i.val := hball (Metric.mem_ball_self hrLeb)
  have hmoveX : dist (F (x, s)) (e x) < η / 3 :=
    hsmallMove x hx s (lt_of_lt_of_le hs (min_le_right _ _))
  have hmoveX' : dist (e x) (F (x, s)) < η / 3 := by
    rw [dist_comm]
    exact hmoveX
  have hmoveY : dist (e y) (F (y, t)) < η / 3 := by
    rw [dist_comm]
    exact hsmallMove y hy t (lt_of_lt_of_le ht (min_le_right _ _))
  have hmoveY' : dist (F (x, s)) (e y) < η / 3 := by
    rw [hEq, dist_comm]
    exact hmoveY
  have hbaseClose : dist (e x) (e y) < η := by
    have htri₁ := dist_triangle (e x) (F (x, s)) (e y)
    have htri₂ := dist_triangle (F (x, s)) (F (y, t)) (e y)
    calc
      dist (e x) (e y) ≤ dist (e x) (F (x, s)) + dist (F (x, s)) (e y) := htri₁
      _ ≤ dist (e x) (F (x, s)) +
          (dist (F (x, s)) (F (y, t)) + dist (F (y, t)) (e y)) := by
            exact add_le_add_right htri₂ (dist (e x) (F (x, s)))
      _ = dist (e x) (F (x, s)) + dist (F (x, s)) (e y) := by rw [hEq]; simp
      _ < η := by
        calc
          _ < η / 3 + η / 3 := add_lt_add hmoveX' hmoveY'
          _ < η := by linarith
  have hxy : dist x y < rLeb := hsep x hx y hy hbaseClose
  have hyU : y ∈ U i.val := hball (by simpa [Metric.mem_ball, dist_comm] using hxy)
  have hsLocal : |s| < localRadius i.val := by
    calc
      |s| < a := hs
      _ ≤ r := min_le_left _ _
      _ ≤ localRadius i.val := hmin i.val i.property
  have htLocal : |t| < localRadius i.val := by
    calc
      |t| < a := ht
      _ ≤ r := min_le_left _ _
      _ ≤ localRadius i.val := hmin i.val i.property
  exact hlocalInj i x hxU y hyU s t hsLocal htLocal hEq

/-- A regular level set is crossed at most once by a transverse flow orbit.
The proof uses monotonicity of the defining function along each orbit; it
does not require differentiability of the flow in its initial point. -/
theorem local_flowTube_injOn_of_regular_level_transversality
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : X → E) (U : Set X) (O : Set E)
    (g : E → ℝ) (W : E → E) (a : ℝ) (ha : 0 < a)
    (flow : E → ℝ → E)
    (hflowZero : ∀ x, flow x 0 = x)
    (hflowAdd : ∀ x s t, flow (flow x s) t = flow x (s + t))
    (hflowDeriv : ∀ p ∈ U, ∀ t,
      HasDerivAt (flow (e p)) (W (flow (e p) t)) t)
    (hlevelDeriv : ∀ z ∈ O, HasFDerivAt g (fderiv ℝ g z) z)
    (htransverse : ∀ z ∈ O, 0 < fderiv ℝ g z (W z))
    (hstay : ∀ p ∈ U, ∀ t ∈ Set.Icc (-2 * a) (2 * a),
      flow (e p) t ∈ O)
    (hlevel : ∀ p ∈ U, g (e p) = 0)
    (he : ∀ p ∈ U, ∀ q ∈ U, e p = e q → p = q) :
    ∀ p ∈ U, ∀ q ∈ U, ∀ s t : ℝ,
      |s| < a → |t| < a →
      flow (e p) s = flow (e q) t → p = q ∧ s = t := by
  intro p hp q hq s t hs ht hcollision
  let D : Set ℝ := Set.Icc (-2 * a) (2 * a)
  let γ : ℝ → ℝ := fun r => g (flow (e p) r)
  let r : ℝ := s - t
  have hrAbs : |r| < 2 * a := by
    dsimp [r]
    calc
      |s - t| ≤ |s| + |t| := abs_sub _ _
      _ < a + a := add_lt_add hs ht
      _ = 2 * a := by ring
  have hrD : r ∈ D := by
    rw [Set.mem_Icc]
    have hrBounds := abs_lt.mp hrAbs
    constructor <;> dsimp [r] at hrBounds ⊢ <;> linarith
  have hzeroD : (0 : ℝ) ∈ D := by
    rw [Set.mem_Icc]
    constructor <;> nlinarith [ha]
  have hγDeriv (v : ℝ) (hv : v ∈ D) :
      HasDerivAt γ
        (fderiv ℝ g (flow (e p) v) (W (flow (e p) v))) v := by
    have hzO := hstay p hp v hv
    have hcomp := (hlevelDeriv _ hzO).comp_hasDerivAt v
      (hflowDeriv p hp v)
    simpa [γ, Function.comp_def] using hcomp
  have hγContinuous : ContinuousOn γ D := by
    intro v hv
    exact (hγDeriv v hv).continuousAt.continuousWithinAt
  have hDconvex : Convex ℝ D := by
    simpa [D] using (convex_Icc (-2 * a) (2 * a))
  have hγStrict : StrictMonoOn γ D :=
    strictMonoOn_of_deriv_pos hDconvex hγContinuous (by
      intro v hv
      rw [(hγDeriv v (interior_subset hv)).deriv]
      exact htransverse (flow (e p) v) (hstay p hp v (interior_subset hv)))
  have hflowRelation : flow (e p) r = e q := by
    dsimp [r]
    calc
      flow (e p) (s - t) = flow (flow (e p) s) (-t) := by
        simpa [sub_eq_add_neg] using (hflowAdd (e p) s (-t)).symm
      _ = flow (flow (e q) t) (-t) := by rw [hcollision]
      _ = flow (e q) (t + -t) := hflowAdd (e q) t (-t)
      _ = e q := by rw [show t + -t = 0 by ring, hflowZero]
  have hγr : γ r = 0 := by
    dsimp [γ]
    rw [hflowRelation]
    exact hlevel q hq
  have hγ0 : γ 0 = 0 := by
    simp [γ, hflowZero, hlevel p hp]
  have hrZero : r = 0 := by
    rcases lt_trichotomy r 0 with hneg | heq | hpos
    · have hlt := hγStrict hrD hzeroD hneg
      rw [hγr, hγ0] at hlt
      exact (lt_irrefl 0 hlt).elim
    · exact heq
    · have hlt := hγStrict hzeroD hrD hpos
      rw [hγ0, hγr] at hlt
      exact (lt_irrefl 0 hlt).elim
  have hst : s = t := by
    dsimp [r] at hrZero
    exact sub_eq_zero.mp hrZero
  have hpq : e p = e q := by
    calc
      e p = flow (e p) 0 := (hflowZero (e p)).symm
      _ = flow (e p) (s - t) := by rw [hst]; simp
      _ = e q := hflowRelation
  exact ⟨he p hp q hq hpq, hst⟩

/-- Joint continuity of a flow supplies a source neighborhood and a closed
time interval whose trajectories stay in any prescribed open ambient set. -/
theorem exists_open_source_neighborhood_time_window_mapped_into_open
    {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E]
    (H : X × ℝ → E) (hH : Continuous H) (x₀ : X)
    (O : Set E) (hO : IsOpen O) (hpoint : H (x₀, 0) ∈ O) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∃ a : ℝ, 0 < a ∧ ∀ x ∈ U, ∀ t ∈ Set.Icc (-2 * a) (2 * a),
        H (x, t) ∈ O := by
  have hpre : H ⁻¹' O ∈ 𝓝 (x₀, (0 : ℝ)) :=
    hH.continuousAt.preimage_mem_nhds (hO.mem_nhds hpoint)
  obtain ⟨U₀, hU₀, V, hV, hprod⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp hU₀
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  let a : ℝ := δ / 4
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨U, hUopen, hxU, a, ha, ?_⟩
  intro x hx t ht
  have htBounds : -(2 * a) ≤ t ∧ t ≤ 2 * a := by
    simpa [mul_assoc] using Set.mem_Icc.mp ht
  have habs : |t| < δ := by
    calc
      |t| ≤ 2 * a := abs_le.mpr htBounds
      _ = δ / 2 := by dsimp [a]; ring
      _ < δ := by linarith
  have hdist : dist t 0 < δ := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using habs
  have htball : t ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball.mpr hdist
  exact hprod ⟨hUsub hx, hball htball⟩

/-- Transversality of a regular level set to a continuous flow yields a local
injective flow tube on the source surface. Openness and flow continuity provide
the neighborhood on which the defining function remains regular. -/
theorem exists_local_flowTube_injOn_of_regular_level_transversality
    {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (position : X → E) (x₀ : X) (U₀ : Set X)
    (hU₀ : IsOpen U₀) (hx₀ : x₀ ∈ U₀)
    (O : Set E) (hO : IsOpen O)
    (hpositionO : ∀ p ∈ U₀, position p ∈ O)
    (g : E → ℝ) (W : E → E) (flow : E → ℝ → E)
    (hflowJointContinuous : Continuous
      (fun z : X × ℝ => flow (position z.1) z.2))
    (hflowZero : ∀ x, flow x 0 = x)
    (hflowAdd : ∀ x s t, flow (flow x s) t = flow x (s + t))
    (hflowDeriv : ∀ p ∈ U₀, ∀ t,
      HasDerivAt (flow (position p))
        (W (flow (position p) t)) t)
    (hlevelDeriv : ∀ z ∈ O, HasFDerivAt g (fderiv ℝ g z) z)
    (htransverse : ∀ z ∈ O, 0 < fderiv ℝ g z (W z))
    (hlevel : ∀ p ∈ U₀, g (position p) = 0)
    (hpositionInj : ∀ p ∈ U₀, ∀ q ∈ U₀,
      position p = position q → p = q) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∃ a : ℝ, 0 < a ∧ ∀ p ∈ U, ∀ q ∈ U, ∀ s t : ℝ,
        |s| < a → |t| < a →
        flow (position p) s = flow (position q) t → p = q ∧ s = t := by
  have hpoint : flow (position x₀) 0 ∈ O := by
    rw [hflowZero]
    exact hpositionO x₀ hx₀
  obtain ⟨Utime, hUtime, hx₀time, a, ha, hstay⟩ :=
    exists_open_source_neighborhood_time_window_mapped_into_open
      (fun z : X × ℝ => flow (position z.1) z.2)
      hflowJointContinuous x₀ O hO hpoint
  let U := U₀ ∩ Utime
  have hUopen : IsOpen U := hU₀.inter hUtime
  have hx₀U : x₀ ∈ U := ⟨hx₀, hx₀time⟩
  refine ⟨U, hUopen, hx₀U, a, ha, ?_⟩
  apply local_flowTube_injOn_of_regular_level_transversality
    position U O g W a ha flow hflowZero hflowAdd ?_ hlevelDeriv htransverse ?_ ?_ ?_
  · intro p hp t
    exact hflowDeriv p hp.1 t
  · intro p hp t ht
    exact hstay p hp.2 t ht
  · intro p hp
    exact hlevel p hp.1
  · intro p hp q hq hpq
    exact hpositionInj p hp.1 q hq.1 hpq

/-- The derivative of the actual Costa normal chart's inverse at a surface
point is the inverse of its augmented tangent-normal differential. -/
lemma fderiv_costaNormalChart_symm_at_surface
    {z : ℂ} (hz : z ∈ costaRegularParameters)
    (B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient)
    (hB : ∀ v : ℂ, B (v, 0) = costaEuclideanDifferential z v)
    (e : OpenPartialHomeomorph (ℂ × ℝ) CostaAmbient)
    (he : (e : (ℂ × ℝ) → CostaAmbient) = costaNormalAugmentation B)
    (hesource : (z, 0) ∈ e.source)
    (hinverse : ContDiffOn ℝ ∞ e.symm e.target) :
    fderiv ℝ e.symm (costaEuclideanCover z) = B.symm.toContinuousLinearMap := by
  let x := costaEuclideanCover z
  have hmap : e (z, 0) = x := by
    rw [he]
    simp [costaNormalAugmentation, x]
  have hxTarget : x ∈ e.target := by
    rw [← hmap]
    exact e.map_source hesource
  have hread := costa_normal_chart_surface_readout B e he hesource
  have hsymmAt : ContDiffAt ℝ ∞ e.symm x :=
    (hinverse.contDiffWithinAt hxTarget).contDiffAt (e.open_target.mem_nhds hxTarget)
  have hsymmDeriv : HasFDerivAt e.symm (fderiv ℝ e.symm x) x :=
    (hsymmAt.differentiableAt (by simp)).hasFDerivAt
  have hforward : HasFDerivAt (e : (ℂ × ℝ) → CostaAmbient)
      B.toContinuousLinearMap (z, 0) := by
    rw [he]
    exact hasFDerivAt_costaNormalAugmentation hz B hB
  rw [← hread] at hforward
  have hcompose := hforward.comp x hsymmDeriv
  have hright : (fun y : CostaAmbient => e (e.symm y)) =ᶠ[𝓝 x]
      (fun y => y) := by
    filter_upwards [e.open_target.mem_nhds hxTarget] with y hy
    exact e.right_inv hy
  have hcomposeId := hcompose.congr_of_eventuallyEq hright.symm
  have hderiv : ContinuousLinearMap.id ℝ CostaAmbient =
      B.toContinuousLinearMap.comp (fderiv ℝ e.symm x) := by
    simpa using hcomposeId.fderiv
  have hleft := congrArg (fun D : CostaAmbient →L[ℝ] CostaAmbient =>
      B.symm.toContinuousLinearMap.comp D) hderiv
  have hleftEq : B.symm.toContinuousLinearMap =
      B.symm.toContinuousLinearMap.comp
        (B.toContinuousLinearMap.comp (fderiv ℝ e.symm x)) := by
    simpa using hleft
  have hleft' : B.symm.toContinuousLinearMap = fderiv ℝ e.symm x := by
    apply ContinuousLinearMap.ext
    intro v
    have hsymmValue := congrArg
      (fun D : CostaAmbient →L[ℝ] (ℂ × ℝ) => D v) hleftEq
    have hforwardValue : v = B (fderiv ℝ e.symm x v) := B.symm.injective hsymmValue
    have hbackwardValue : B.symm v = fderiv ℝ e.symm x v := by
      simpa using congrArg B.symm hforwardValue
    exact hbackwardValue
  simpa [x] using hleft'.symm

/-- The piecewise Costa cutoff flow starts at the identity at time zero. -/
theorem costaArticleCutoffFlowAmbientMap_zero
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (x : CostaAmbient) :
    costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF 0 x = x := by
  by_cases hx : x = 0
  · subst x
    simp [costaArticleCutoffFlowAmbientMap]
  · simp [costaArticleCutoffFlowAmbientMap, hx,
      costaArticleCutoffFlow_zero ρ R hρ hgap normalExtension hF x hx]

/-- The origin-fixed extension of the punctured Costa flow obeys the time
addition law on all of ambient space. At the origin both sides are fixed;
away from it the article flow preserves nonvanishing and has its usual group
law. -/
theorem costaArticleCutoffFlowAmbientMap_add
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (x : CostaAmbient) (s t : ℝ) :
    costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF t
        (costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF s x) =
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF (s + t) x := by
  by_cases hx : x = 0
  · subst x
    simp [costaArticleCutoffFlowAmbientMap]
  · have hflowne := costaArticleCutoffFlow_ne_zero
      ρ R hρ hgap normalExtension hF x hx s
    simpa [costaArticleCutoffFlowAmbientMap, hx, hflowne] using
      costaArticleCutoffFlow_add ρ R hρ hgap normalExtension hF x hx s t

/-- Along every nonzero initial point, the ambient extension has the exact
ODE derivative of the article cutoff field. -/
theorem costaArticleCutoffFlowAmbientMap_hasDerivAt
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) (x : CostaAmbient) (hx : x ≠ 0)
    (t : ℝ) :
    HasDerivAt (costaArticleCutoffFlowAmbientMap
      ρ R hρ hgap normalExtension hF · x)
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF t x)) t := by
  have hpath : (fun u : ℝ => costaArticleCutoffFlowAmbientMap
      ρ R hρ hgap normalExtension hF u x) =
      costaArticleCutoffFlow ρ R hρ hgap normalExtension hF x hx := by
    funext u
    simp [costaArticleCutoffFlowAmbientMap, hx]
  have hpoint := congrFun hpath t
  rw [hpath]
  rw [hpoint]
  exact costaArticleCutoffFlow_hasDerivAt ρ R hρ hgap normalExtension hF x hx t

/-- The actual article cutoff flow moves every ambient point by at most a
constant times time. The constant is independent of the initial point. -/
theorem costaArticleCutoffFlowAmbientMap_exists_uniform_small_time_displacement
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension) :
    ∀ η : ℝ, 0 < η → ∃ b : ℝ, 0 < b ∧
      ∀ x : CostaAmbient, ∀ t : ℝ, |t| < b →
        dist (costaArticleCutoffFlowAmbientMap
          ρ R hρ hgap normalExtension hF t x) x < η := by
  obtain ⟨B, hB, htime⟩ := costaArticleCutoffFlowAmbientMap_time_distance_bound
    ρ R hρ hgap normalExtension hF
  intro η hη
  let b := η / (B + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  have hBplus : 0 < B + 1 := by linarith
  refine ⟨b, hb, ?_⟩
  intro x t ht
  calc
    dist (costaArticleCutoffFlowAmbientMap
        ρ R hρ hgap normalExtension hF t x)
        x ≤ B * |t - 0| := by
          simpa only [costaArticleCutoffFlowAmbientMap_zero
            ρ R hρ hgap normalExtension hF x] using htime x t 0
    _ = B * |t| := by simp
    _ < B * b := mul_lt_mul_of_pos_left ht (by linarith)
    _ ≤ (B + 1) * b := mul_le_mul_of_nonneg_right (by linarith) hb.le
    _ = η := by dsimp [b]; field_simp [ne_of_gt hBplus]

/-- On a compact regular patch of the actual Costa immersion, local injective
flow tubes give one uniform tube radius. The background surface's source
separation is derived from the Hoffman--Meeks injectivity premise, and
small-time displacement comes from the actual article cutoff flow. -/
theorem exists_uniform_costaArticleCutoffFlow_tube_injOn_of_local_tubes
    (hHM : HoffmanMeeks1985CostaEmbeddedness)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (K : Set costaRegularTorusOpen) (hK : IsCompact K) (hKne : K.Nonempty)
    (hlocal : ∀ q ∈ K,
      ∃ U : Set costaRegularTorusOpen, IsOpen U ∧ q ∈ U ∧
        ∃ a : ℝ, 0 < a ∧ ∀ p ∈ U, ∀ q' ∈ U, ∀ s t : ℝ,
          |s| < a → |t| < a →
          costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
              s (costaEuclideanTorusMap p) =
            costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
              t (costaEuclideanTorusMap q') → p = q' ∧ s = t) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ K, ∀ q ∈ K, ∀ s t : ℝ,
      |s| < a → |t| < a →
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
          s (costaEuclideanTorusMap p) =
        costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
          t (costaEuclideanTorusMap q) → p = q ∧ s = t := by
  have hseparate := exists_uniform_compact_embedding_source_separation
    K hK costaEuclideanTorusMap hHM contMDiff_costaEuclideanTorusMap.continuous
  have hclose : ∀ η : ℝ, 0 < η → ∃ b : ℝ, 0 < b ∧
      ∀ p ∈ K, ∀ t : ℝ, |t| < b →
        dist (costaArticleCutoffFlowAmbientMap ρ R hρ hgap
          normalExtension hF t (costaEuclideanTorusMap p))
          (costaEuclideanTorusMap p) < η := by
    intro η hη
    obtain ⟨b, hb, hmove⟩ :=
      costaArticleCutoffFlowAmbientMap_exists_uniform_small_time_displacement
        ρ R hρ hgap normalExtension hF η hη
    exact ⟨b, hb, fun p hp t ht => hmove (costaEuclideanTorusMap p) t ht⟩
  exact exists_uniform_compact_flowTube_injOn
    K hK hKne costaEuclideanTorusMap
    (fun z => costaArticleCutoffFlowAmbientMap ρ R hρ hgap
      normalExtension hF z.2 (costaEuclideanTorusMap z.1))
    hlocal hseparate hclose


end SteklovLean.Costa

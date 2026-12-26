module

public import SteklovLean.Costa.EndGradientActual

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Topology Manifold
open scoped NNReal ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 3000000

/-- Assemble the standalone Challenge end configuration from actual open
identity-frame graph charts with common cutoff, their regularity and limits.
No global symmetry or target configuration is assumed. A limit of a map along
each end is carried over to the configuration. -/
theorem costaThreeEndConfiguration_of_graph_charts_tendsto
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M)
    {A : Type*} [TopologicalSpace A] (g : M → A) (e : Fin 3 → A)
    (Q a : ℝ) (hQ : 0 < Q) (ha : 0 < a)
    (ends : Fin 3 → Set M) (f : Fin 3 → Plane → ℝ) (ζ C : Fin 3 → ℝ)
    (hopen : ∀ i, IsOpen (ends i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (ends i) (ends j))
    (hcore : ∃ core : Set M, IsCompact core ∧ ∀ p, p ∉ core ↔ ∃ i, p ∈ ends i)
    (hchart : ∀ i, ∃ chart : {x : Plane | Q < ‖x‖} ≃ₜ ends i,
      (∀ x, X.toFun (chart x).val = graphPoint (f i) x.val) ∧
      Filter.Tendsto (fun x => g (chart x).val)
        (Filter.comap (fun x : {x : Plane | Q < ‖x‖} => ‖x.val‖) Filter.atTop) (𝓝 (e i)))
    (hreg : ∀ i, let μ : Fin 3 → ℝ := ![0,-a,a];
      0 ≤ C i ∧ ContDiffOn ℝ ∞ (f i) {x | Q < ‖x‖} ∧
      (∀ x : Plane, Q ≤ ‖x‖ → |f i x - (μ i * Real.log ‖x‖ + ζ i)| ≤ C i / ‖x‖) ∧
      IsMazetMendesRegularEndGraph (f i) (μ i) (ζ i) ∧ CostaGradientVanishes (f i)) :
    ∃ E : CostaThreeEndConfiguration X, ∀ i, Filter.Tendsto
      (fun x : PositiveExteriorBase (E.ends i).R => g ((E.ends i).chart x : M))
      (Filter.comap (fun x : PositiveExteriorBase (E.ends i).R => ‖(x : Plane)‖) Filter.atTop)
      (𝓝 (e i)) := by
  let μ : Fin 3 → ℝ := ![0,-a,a]
  let chart (i : Fin 3) := Classical.choose (hchart i)
  have hchart' (i : Fin 3) (x) : X.toFun (chart i x).val = graphPoint (f i) x.val :=
    (Classical.choose_spec (hchart i)).1 x
  let E : Fin 3 → ArticleRegularGraphEnd X := fun i => {
    R := Q
    hR := hQ
    f := f i
    smooth := (hreg i).2.1
    growth := μ i
    verticalConstant := ζ i
    remainderConstant := C i
    remainderConstant_nonneg := (hreg i).1
    value_asymptotic := (hreg i).2.2.1
    endSet := ends i
    endSet_open := hopen i
    chart := chart i
    frame := AffineIsometryEquiv.refl ℝ Space
    immersion_chart := hchart' i }
  have hEregular (i : Fin 3) : (E i).IsMazetMendesRegular := by
    have hr := (hreg i).2.2.2.1
    obtain ⟨S,K,hS,hK,hbound⟩ := hr.2.1
    obtain ⟨T,L,c,hT,hL,hdip⟩ := hr.2.2
    constructor
    · refine ⟨max Q S,K,le_max_left _ _,hK,?_⟩
      intro x hx
      exact hbound x ((le_max_right _ _).trans hx)
    · refine ⟨max Q T,c,L,le_max_left _ _,hL,?_⟩
      intro x hx
      exact hdip x ((le_max_right _ _).trans hx)
  have hEgradient (i : Fin 3) : (E i).HasHorizontalGradientLimit := (hreg i).2.2.2.2
  refine ⟨{
    ends := E
    pairwiseDisjoint := ?_
    exhaustive := hcore
    regular := hEregular
    catenoidalIndices := {1,2}
    catenoidalCount := by decide
    catenoidal_iff := ?_
    planarIndex := 0
    uniquePlanar := ?_
    planarGrowth := rfl
    parallel := ?_ }, fun i => (Classical.choose_spec (hchart i)).2⟩
  · intro i j hij
    exact hdisj i j hij
  · intro i
    fin_cases i <;> simp [IsCatenoidalArticleEnd,E,μ,ha.ne']
  · intro i
    fin_cases i <;> decide
  · refine ⟨hEgradient, ?_⟩
    let n : Space := WithLp.toLp 2 ![0,0,1]
    have hn : n ≠ 0 := by
      intro h
      have hh := congrArg (fun v : Space => v 2) h
      norm_num [n] at hh
    refine ⟨n,hn,?_⟩
    intro i
    refine ⟨1,one_ne_zero,?_⟩
    change (AffineIsometryEquiv.refl ℝ Space).linearIsometryEquiv.symm n = (1 : ℝ) • n
    simp only [one_smul]
    rfl

/-- Assemble the standalone Challenge end configuration from actual open
identity-frame graph charts with common cutoff, their regularity and limits.
No global symmetry or target configuration is assumed. -/
theorem costaThreeEndConfiguration_of_graph_charts
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold SurfaceModel ∞ M] (X : SurfaceImmersion M)
    (Q a : ℝ) (hQ : 0 < Q) (ha : 0 < a)
    (ends : Fin 3 → Set M) (f : Fin 3 → Plane → ℝ) (ζ C : Fin 3 → ℝ)
    (hopen : ∀ i, IsOpen (ends i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (ends i) (ends j))
    (hcore : ∃ core : Set M, IsCompact core ∧ ∀ p, p ∉ core ↔ ∃ i, p ∈ ends i)
    (hchart : ∀ i, ∃ chart : {x : Plane | Q < ‖x‖} ≃ₜ ends i,
      ∀ x, X.toFun (chart x).val = graphPoint (f i) x.val)
    (hreg : ∀ i, let μ : Fin 3 → ℝ := ![0,-a,a];
      0 ≤ C i ∧ ContDiffOn ℝ ∞ (f i) {x | Q < ‖x‖} ∧
      (∀ x : Plane, Q ≤ ‖x‖ → |f i x - (μ i * Real.log ‖x‖ + ζ i)| ≤ C i / ‖x‖) ∧
      IsMazetMendesRegularEndGraph (f i) (μ i) (ζ i) ∧ CostaGradientVanishes (f i)) :
    Nonempty (CostaThreeEndConfiguration X) := by
  obtain ⟨E, -⟩ := costaThreeEndConfiguration_of_graph_charts_tendsto X (fun _ => ()) (fun _ => ())
    Q a hQ ha ends f ζ C hopen hdisj hcore
    (fun i => (hchart i).imp fun _ h => ⟨h, tendsto_const_nhds⟩) hreg
  exact ⟨E⟩

end SteklovLean.Costa

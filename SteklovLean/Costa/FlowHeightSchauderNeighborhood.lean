module

public import SteklovLean.Costa.ConstantObliqueFirstOrder
public import SteklovLean.Costa.FlowHeightCutoffProblem

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

theorem costaMeridian_cutoff_hessian_holder (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x : costaPhysicalHoleInteriorLift ε, x.val ∈ costaRegularParameters →
        ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∃ C : ℝ≥0,
          ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
            let φ := costaHeightFlatChart (costaHeightFlatOrigin x.val r) r
            let f := costaTimeReading H ε hε α u
            let w := (h⁻¹ • ((fun y => f (y+a)) - f)) ∘ φ
            (∀ z ∈ closedBall ((0,-1/128) : CostaGTPlane) δ,
              ‖iteratedFDeriv ℝ 2 w z‖ ≤ C) ∧
            HolderOnWith C α (iteratedFDeriv ℝ 2 w)
              (closedBall ((0,-1/128) : CostaGTPlane) δ) := by
  obtain ⟨s,hs,he⟩ := costaMeridian_cutoff_oblique_problem D ha H α hα hα1
  refine ⟨s,hs,?_⟩
  intro ε hε u hu hres x hx
  obtain ⟨r,hr,K,hK,S,F,G,hP⟩ := he ε hε u hu hres x hx
  obtain ⟨C,hC,hest⟩ := costa_firstOrderObliqueSchauder_constant_boundary O K
  let z₀ : CostaGTPlane := (0,-1/128)
  have hinner : costaGTInnerHalfSquare ∈ 𝓝 z₀ := (costaHeightFlatOrigin_center x.val r).1
  have houter : costaGTOuterHalfSquareInterior ∈ 𝓝 z₀ := by
    change interior costaGTOuterHalfSquare ∈ 𝓝 z₀
    apply IsOpen.mem_nhds isOpen_interior
    apply mem_interior_iff_mem_nhds.mpr
    apply prod_mem_nhds <;> apply Icc_mem_nhds <;> norm_num [z₀,costaGTOuterHalfSquare]
  have hχ : ∀ᶠ z in 𝓝 z₀, costaHeightCutoff z = 1 := by
    have h := costaHeightCutoff_center (fun _ => 1)
    change (fun z => costaHeightCutoff z) =ᶠ[𝓝 z₀] (fun _ => 1)
    simpa using h
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hinner (inter_mem houter hχ))
  let d := δ/2
  have hball : closedBall z₀ d ⊆ closedBall z₀ δ :=
    closedBall_subset_closedBall (by dsimp [d]; linarith)
  refine ⟨r,d,hr,by dsimp [d]; positivity,C*(S+F+G),?_⟩
  intro a h ha' hh hn φ f w
  obtain ⟨P,hsol,hS,hF,hG,hb1,hb2,hb3,hβ1,hβ2⟩ := hP a h ha' hh hn
  have hceq : (fun z => costaHeightCutoff z * w z) =ᶠ[𝓝 z₀] w := costaHeightCutoff_center w
  have hdeq : ∀ z ∈ closedBall z₀ d, P.solutionHessian z = iteratedFDeriv ℝ 2 w z := by
    intro z hz
    have hp := (hsub (hball hz)).2.1
    rw [P.solution_hessian_eq_iteratedFDeriv z hp,hsol]
    have hlocal : (fun z => costaHeightCutoff z * w z) =ᶠ[𝓝 z] w := by
      have hzball : z ∈ ball z₀ δ := by
        rw [mem_ball]
        have hh := mem_closedBall.mp hz
        dsimp [d] at hh
        linarith
      filter_upwards [isOpen_ball.mem_nhds hzball] with y hy
      have hχy := (hsub (ball_subset_closedBall hy)).2.2
      change costaHeightCutoff y * w y = w y
      rw [hχy,one_mul]
    exact (hlocal.iteratedFDeriv ℝ 2).eq_of_nhds
  have hbound := (hest P ⟨0,1,hβ1,hβ2⟩).1
  have hholder := (hest P ⟨0,1,hβ1,hβ2⟩).2
  constructor
  · intro z hz
    rw [← hdeq z hz]
    have hb := (hbound z (hsub (hball hz)).1).2.2
    simpa [hS,hF,hG,hb1,hb2,hb3] using hb
  · intro y hy z hz
    rw [← hdeq y hy,← hdeq z hz]
    have hh' := hholder y (hsub (hball hy)).1 z (hsub (hball hz)).1
    simpa [hS,hF,hG,hb1,hb2,hb3,hK] using hh'

end SteklovLean.Costa

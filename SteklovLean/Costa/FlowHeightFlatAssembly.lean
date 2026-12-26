module

public import SteklovLean.Costa.C2HolderQuotient
public import SteklovLean.Costa.FlowHeightFlatData
public import SteklovLean.Costa.FlowHeightFlatWeighted
public import SteklovLean.Costa.TimeReadingHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

theorem costaMeridian_flat_equation_data (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x : costaPhysicalHoleInteriorLift ε, x.val ∈ costaRegularParameters →
        ∃ r M c C N J W L : ℝ, ∃ B : ℝ≥0,
          0 < r ∧ 0 < M ∧ 0 < c ∧ 0 < C ∧ 0 < N ∧ 0 ≤ J ∧ 0 < W ∧ 0 ≤ L ∧
          ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
            let φ := costaHeightFlatChart (costaHeightFlatOrigin x.val r) r
            let A := costaHeightFlatLinear r
            let f := costaTimeReading H ε hε α u
            let q := fun z => costaHeightCoefficients (costaArticleSectionKernel D) f (φ z+a)
            let F := fun z => r^2 * costaHeightForcing (costaArticleSectionKernel D) f a h (φ z)
            let w := (h⁻¹ • ((fun y => f (y+a)) - f)) ∘ φ
            (∀ z ∈ costaGTOuterHalfSquare,
              ContDiffAt ℝ 2 w z ∧
              costaGTFlatOperator (fun y => (q y).1) (fun y => (q y).2.1)
                (fun y => (q y).2.2) 0 0 0 w z = F z) ∧
            (∀ z ∈ costaGTOuterHalfSquare, ‖q z‖ ≤ M ∧ ∀ ξ : ℝ × ℝ,
              c * (ξ.1^2+ξ.2^2) ≤ (q z).1 * ξ.1^2 + 2*(q z).2.1*ξ.1*ξ.2 + (q z).2.2*ξ.2^2 ∧
              (q z).1 * ξ.1^2 + 2*(q z).2.1*ξ.1*ξ.2 + (q z).2.2*ξ.2^2 ≤ C * (ξ.1^2+ξ.2^2)) ∧
            (∀ y ∈ costaGTOuterHalfSquare, ∀ z ∈ costaGTOuterHalfSquare,
              dist (q y) (q z) ≤ (B:ℝ) * ‖A‖ * dist y z) ∧
            (∀ z ∈ costaGTOuterHalfSquare, ‖F z‖ ≤ r^2*N) ∧
            (∀ y ∈ costaGTOuterHalfSquare, ∀ z ∈ costaGTOuterHalfSquare,
              dist (F y) (F z) ≤ r^2 * J * ‖A‖ ^ (α:ℝ) * dist y z ^ (α:ℝ)) ∧
            (∀ z ∈ costaGTOuterHalfSquare, ‖w z‖ ≤ W ∧ ‖fderiv ℝ w z‖ ≤ W * ‖A‖) ∧
            (∀ y ∈ costaGTOuterHalfSquare, ∀ z ∈ costaGTOuterHalfSquare,
              dist (w y) (w z) ≤ W * ‖A‖ * dist y z) ∧
            (∀ y ∈ costaGTOuterHalfSquare, ∀ z ∈ costaGTOuterHalfSquare,
              dist (fderiv ℝ w y) (fderiv ℝ w z) ≤
                (L * ‖A‖ ^ (α:ℝ) * ‖A‖) * dist y z ^ (α:ℝ)) ∧
            C2Holder α w costaGTOuterHalfSquare := by
  obtain ⟨s,hs,heq⟩ := costaMeridian_height_flat D ha H α
  refine ⟨s,hs,?_⟩
  intro ε hε u hu hres x hx
  obtain ⟨R,hR,hflat⟩ := heq ε hε u hu hres x.val x.property hx
  obtain ⟨T,M,c,C,N,J,B,hT,hM,hc,hC,hN,hJ,hdata⟩ :=
    costaArticle_flat_height_data D ha H ε hε α hα u x hx
  obtain ⟨U,W,L,hU,hW,hL,hjet⟩ :=
    costaArticle_flat_quotient_first_jet H ε hε α u x
  obtain ⟨V,hV,hquot⟩ := (costaTimeReading_c2Germ H ε hε α u x).flat_quotient (by exact_mod_cast hα)
  let r := min (min R V) (min T U)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hrV : r ≤ V := (min_le_left _ _).trans (min_le_right _ _)
  have hrT : r ≤ T := (min_le_right _ _).trans (min_le_left _ _)
  have hrU : r ≤ U := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,M,c,C,N,J,W,L,B,hr,hM,hc,hC,hN,hJ,hW,hL,?_⟩
  intro a h ha' hh hn φ A f q F w
  have h1 := hflat r hr hrR a (ha'.trans hrR) h
  have h2 := hdata r hr hrT a h (ha'.trans hrT) hh hn
  have h3 := hjet r hr hrU a h (ha'.trans hrU) hh hn
  exact ⟨h1,h2.1,h2.2.1,h2.2.2.1,h2.2.2.2,h3.1,h3.2.1,h3.2.2,hquot r hr hrV a (ha'.trans hrV) h⁻¹⟩

end SteklovLean.Costa

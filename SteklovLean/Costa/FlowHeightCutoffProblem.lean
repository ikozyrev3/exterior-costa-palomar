module

public import SteklovLean.Costa.FlowHeightCutoffCosta
public import SteklovLean.Costa.FlowHeightObliqueProblem

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1200000

theorem costaHeightCoefficient_components (α K : ℝ≥0) (q : CostaGTPlane → ℝ × ℝ × ℝ)
    (h : HolderOnWith K α q costaGTOuterHalfSquare) :
    HolderOnWith K α (fun z => (q z).1) costaGTOuterHalfSquare ∧
    HolderOnWith K α (fun z => (q z).2.1) costaGTOuterHalfSquare ∧
    HolderOnWith K α (fun z => (q z).2.2) costaGTOuterHalfSquare := by
  refine ⟨?_,?_,?_⟩ <;> intro x hx y hy
  · have h1 : edist (q x).1 (q y).1 ≤ edist (q x) (q y) := by
      rw [Prod.edist_eq]
      exact le_max_left _ _
    exact h1.trans (h x hx y hy)
  · have h1 : edist (q x).2.1 (q y).2.1 ≤ edist (q x).2 (q y).2 := by
      rw [Prod.edist_eq]
      exact le_max_left _ _
    have h2 : edist (q x).2 (q y).2 ≤ edist (q x) (q y) := by
      rw [Prod.edist_eq]
      exact le_max_right _ _
    exact (h1.trans h2).trans (h x hx y hy)
  · have h1 : edist (q x).2.2 (q y).2.2 ≤ edist (q x).2 (q y).2 := by
      rw [Prod.edist_eq]
      exact le_max_right _ _
    have h2 : edist (q x).2 (q y).2 ≤ edist (q x) (q y) := by
      rw [Prod.edist_eq]
      exact le_max_right _ _
    exact (h1.trans h2).trans (h x hx y hy)

theorem costaMeridian_cutoff_oblique_problem (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x : costaPhysicalHoleInteriorLift ε, x.val ∈ costaRegularParameters →
        ∃ r : ℝ, 0 < r ∧ ∃ K : CostaGTFlatObliqueControls, K.alpha = α ∧ ∃ S F G : ℝ≥0,
          ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
            ∃ P : CostaGTFlatObliqueProblem K,
              P.solution = (fun z => costaHeightCutoff z *
                ((h⁻¹ • ((fun y => costaTimeReading H ε hε α u (y+a)) -
                  costaTimeReading H ε hε α u)) ∘
                    costaHeightFlatChart (costaHeightFlatOrigin x.val r) r) z) ∧
              P.solutionSup = S ∧ P.sourceSup = F ∧ P.sourceHolder = G ∧
              P.boundarySup = 0 ∧ P.boundaryDerivativeSup = 0 ∧ P.boundaryDerivativeHolder = 0 ∧
              P.beta1 = 0 ∧ P.beta2 = 1 := by
  have hαle : α ≤ 1 := by exact_mod_cast hα1.le
  obtain ⟨s,hs,he⟩ := costaMeridian_cutoff_source D ha H α hαle
  refine ⟨s,hs,?_⟩
  intro ε hε u hu hres x hx
  obtain ⟨r,m,c,C,W,k,hr,hm,hc,hC,hW,F,G,hdata⟩ := he ε hε u hu hres x hx
  let K := costaHeightObliqueControls α hα hα1 c C hc hC m.toNNReal k
  refine ⟨r,hr,K,rfl,W.toNNReal,F,G,?_⟩
  intro a h ha' hh hn
  have hd := hdata a h ha' hh hn
  let φ := costaHeightFlatChart (costaHeightFlatOrigin x.val r) r
  let f := costaTimeReading H ε hε α u
  let q := fun z => costaHeightCoefficients (costaArticleSectionKernel D) f (φ z+a)
  let w := (h⁻¹ • ((fun y => f (y+a)) - f)) ∘ φ
  let v := fun z => costaHeightCutoff z * w z
  have hq : HolderOnWith k α q costaGTOuterHalfSquare := hd.2.1
  obtain ⟨hq1,hq2,hq3⟩ := costaHeightCoefficient_components α k q hq
  have hval (z) (hz : z ∈ costaGTOuterHalfSquare) : ‖q z‖ ≤ m := (hd.1 z hz).2.2.1
  have hm' : (m.toNNReal:ℝ) = m := Real.coe_toNNReal m hm.le
  have hW' : (W.toNNReal:ℝ) = W := Real.coe_toNNReal W hW.le
  let P := costaHeightObliqueProblem α hα hα1 c C hc hC m.toNNReal k q v
    W.toNNReal F G
    hd.2.2.2.2.2.2
    (fun z hz => by rw [hm']; exact (norm_fst_le (q z)).trans (hval z hz))
    (fun z hz => by rw [hm']; exact (norm_fst_le (q z).2).trans ((norm_snd_le (q z)).trans (hval z hz)))
    (fun z hz => by rw [hm']; exact (norm_snd_le (q z).2).trans ((norm_snd_le (q z)).trans (hval z hz)))
    hq1 hq2 hq3 (fun z hz => (hd.1 z hz).2.2.2)
    (fun z hz => by rw [hW']; exact (hd.1 z hz).2.1)
    hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
  exact ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SteklovLean.Costa

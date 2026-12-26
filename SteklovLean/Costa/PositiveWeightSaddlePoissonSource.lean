module

public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import SteklovLean.Costa.FullHolderJacobiInverse
public import SteklovLean.Costa.PositiveWeightSaddleHolder
public import SteklovLean.Costa.PuncturedWeightContinuousExtension
public import SteklovLean.HarmonicInteriorGradientEstimate
public import SteklovLean.HarmonicPunctureGradient

@[expose] public section

/-! Holder control of the actual compactified Jacobi right-hand side. -/
noncomputable section
namespace SteklovLean.Costa
open InnerProductSpace Laplacian MeasureTheory
open scoped Laplacian Topology NNReal

set_option maxHeartbeats 1500000

theorem costa_positive_weight_global_limit_jacobi_laplacian_source_memHolder_half
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) :
    MemHolder (1 / 2 : ℝ≥0)
      (fun q : CostaParameterTorus => -(costaCompactifiedPotential q *
        costaActualSaddleAwayLimitValueOnTorus D q)) := by
  have hcontinuous : Continuous (costaActualSaddleAwayLimitValueOnTorus D) :=
    costaActualSaddleAwayLimitValueOnTorus_continuous hu D
  let v : C(CostaParameterTorus, ℝ) :=
    ⟨costaCompactifiedPotential, continuous_costaCompactifiedPotential⟩
  let w : C(CostaParameterTorus, ℝ) :=
    ⟨costaActualSaddleAwayLimitValueOnTorus D, hcontinuous⟩
  let f : C(CostaParameterTorus, ℝ) := v * w
  let g : C(CostaParameterTorus, ℝ) := -f
  have hwHolder : MemHolder 1 w := by
    simpa [w] using costa_positive_weight_global_limit_torus_value_memHolder_one
      hHM α ε hε u hu D
  have hvHolder : MemHolder 1 v := by
    simpa [v] using costaCompactifiedPotential_memHolder 1 (by norm_num)
  have hfHolder : MemHolder 1 (f : CostaParameterTorus → ℝ) := by
    change MemHolder 1 (fun q : CostaParameterTorus => v q * w q)
    exact compactHolder_mul_memHolder 1 v w hvHolder hwHolder
  have hgHolder : MemHolder 1 (g : CostaParameterTorus → ℝ) := by
    obtain ⟨K, hK⟩ := hfHolder
    refine ⟨K, ?_⟩
    simpa [g, smul_eq_mul] using (HolderWith.smul (-1 : ℝ) hK)
  obtain ⟨K, hK⟩ := hgHolder
  have hgLipschitz : LipschitzWith K (g : CostaParameterTorus → ℝ) :=
    holderWith_one.mp hK
  let K' : ℝ≥0 := K + ‖g‖₊
  have hfLipschitz' : LipschitzWith K' (g : CostaParameterTorus → ℝ) :=
    hgLipschitz.weaken (by dsimp [K']; exact le_add_of_nonneg_right (by positivity))
  have hgBound (q : CostaParameterTorus) : ‖g q‖ ≤ (K' : ℝ) := by
    calc
      ‖g q‖ ≤ ‖g‖ := g.norm_coe_le_norm q
      _ ≤ (K' : ℝ) := by dsimp [K']; exact le_add_of_nonneg_left (by positivity)
  have hgHolderHalf : HolderWith (2 * K') (1 / 2 : ℝ≥0) g :=
    compactLipschitz_holderWith (g : CostaParameterTorus → ℝ) K'
      hfLipschitz' hgBound (1 / 2 : ℝ≥0) (by norm_num)
  change MemHolder (1 / 2 : ℝ≥0) (g : CostaParameterTorus → ℝ)
  exact hgHolderHalf.memHolder

def costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) :
    CostaCompactHolderTarget (1 / 2 : ℝ≥0) :=
  let v : C(CostaParameterTorus, ℝ) :=
    ⟨costaCompactifiedPotential, continuous_costaCompactifiedPotential⟩
  let w : C(CostaParameterTorus, ℝ) :=
    ⟨costaActualSaddleAwayLimitValueOnTorus D,
      costaActualSaddleAwayLimitValueOnTorus_continuous hu D⟩
  let f : C(CostaParameterTorus, ℝ) := -(v * w)
  compactHolderOfMemHolder (1 / 2 : ℝ≥0) f
    (costa_positive_weight_global_limit_jacobi_laplacian_source_memHolder_half
      hHM α ε hε u hu D)

lemma costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget_apply
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (q : CostaParameterTorus) :
    costaHolderTargetToContinuous (1 / 2 : ℝ≥0)
      (costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget hHM α ε hε u hu D) q =
        -(costaCompactifiedPotential q * costaActualSaddleAwayLimitValueOnTorus D q) := rfl

lemma costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget_article_action
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (hequiv : ∀ n, u n ∈ costaPhysicalHoleArticleWeightedSource hHM
      (ε n) (hε n) α)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (e : costaArticleSymmetryGroup) (q : CostaParameterTorus) :
    costaHolderTargetToContinuous (1 / 2 : ℝ≥0)
        (costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget
          hHM α ε hε u hu D) (costaArticleFullTorusAction e q) =
      costaArticleCharacter e * costaHolderTargetToContinuous (1 / 2 : ℝ≥0)
        (costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget
          hHM α ε hε u hu D) q := by
  rw [costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget_apply,
    costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget_apply,
    costaCompactifiedPotential_article_action,
    costaActualSaddleAwayLimitValueOnTorus_article_action hequiv D]
  ring

lemma costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget_integral_zero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (hequiv : ∀ n, u n ∈ costaPhysicalHoleArticleWeightedSource hHM
      (ε n) (hε n) α)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) :
    ∫ q, costaHolderTargetToContinuous (1 / 2 : ℝ≥0)
      (costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget
        hHM α ε hε u hu D) q ∂costaTorusHaarProbability = 0 := by
  let f : C(CostaParameterTorus, ℝ) := costaHolderTargetToContinuous
    (1 / 2 : ℝ≥0)
    (costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget hHM α ε hε u hu D)
  have hf (e : costaArticleSymmetryGroup) (q : CostaParameterTorus) :
      f (costaArticleFullTorusAction e q) = costaArticleCharacter e * f q := by
    exact costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget_article_action
      hHM α ε hε u hu hequiv D e q
  let e : costaArticleSymmetryGroup := costaArticleDihedralEquiv (.sr 3)
  have he : costaArticleCharacter e = -1 := costaDihedralCharacter_named_generators.2.2
  have hi := (measurePreserving_costaArticleFullTorusAction e).integral_comp
    (costaArticleFullTorusAction e).toHomeomorph.measurableEmbedding f
  have hfun : (fun q ↦ f (costaArticleFullTorusAction e q)) = fun q ↦ -f q := by
    funext q
    rw [hf e q, he, neg_one_mul]
  rw [hfun, integral_neg] at hi
  change ∫ q, f q ∂costaTorusHaarProbability = 0
  linarith

lemma costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget_poisson_inverse_solves
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (hequiv : ∀ n, u n ∈ costaPhysicalHoleArticleWeightedSource hHM
      (ε n) (hε n) α)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) :
    costaHolderLaplacian (1 / 2 : ℝ≥0)
      (costaHolderPoissonInverse (1 / 2 : ℝ≥0) (by norm_num) (by norm_num)
        (costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget
          hHM α ε hε u hu D)) =
      costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget
        hHM α ε hε u hu D := by
  apply costaHolderPoissonInverse_solves (1 / 2 : ℝ≥0) (by norm_num) (by norm_num)
  exact costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget_integral_zero
    hHM α ε hε u hu hequiv D

lemma costaPositiveWeightGlobalLimitJacobiPoissonDifference_harmonicOn_regular
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (hequiv : ∀ n, u n ∈ costaPhysicalHoleArticleWeightedSource hHM
      (ε n) (hε n) α)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (hjacobi : ∀ z ∈ costaSaddleAwayLiftDomain,
      laplacian (costaActualSaddleAwayLimitValue D) z +
        costaCompactifiedPotential (costaTorusProjection z) *
          costaActualSaddleAwayLimitValue D z = 0) :
    HarmonicOnNhd
      (fun z : ℂ => costaActualSaddleAwayLimitValue D z -
        ((costaHolderSourceToCompactC2 (1 / 2 : ℝ≥0)
          (costaHolderPoissonInverse (1 / 2 : ℝ≥0) (by norm_num) (by norm_num)
            (costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget
              hHM α ε hε u hu D))).val ∘ costaTorusProjection) z)
      costaSaddleAwayLiftDomain := by
  let p : CostaCompactHolderSource (1 / 2 : ℝ≥0) :=
    costaHolderPoissonInverse (1 / 2 : ℝ≥0) (by norm_num) (by norm_num)
      (costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget hHM α ε hε u hu D)
  let pC2 : costaCompactC2ScalarDomain :=
    costaHolderSourceToCompactC2 (1 / 2 : ℝ≥0) p
  have hsolves := costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget_poisson_inverse_solves
    hHM α ε hε u hu hequiv D
  have hcontinuous := congrArg
    (costaHolderTargetToContinuous (1 / 2 : ℝ≥0)) hsolves
  have hlapEq (z : ℂ) (hz : z ∈ costaSaddleAwayLiftDomain) :
      laplacian (costaActualSaddleAwayLimitValue D) z =
        laplacian (pC2.val ∘ costaTorusProjection) z := by
    have hread := congrArg (fun f : C(CostaParameterTorus, ℝ) =>
      f (costaTorusProjection z)) hcontinuous
    change costaHolderTargetToContinuous (1 / 2 : ℝ≥0)
        (costaHolderLaplacian (1 / 2 : ℝ≥0) p) (costaTorusProjection z) = _ at hread
    rw [costaHolderLaplacian_actual,
      costaCompactScalarLaplacian_lift (costaHolderSourceToCompactC2
        (1 / 2 : ℝ≥0) p) z,
      costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget_apply,
      costaActualSaddleAwayLimitValueOnTorus_lift D] at hread
    have hread' : laplacian (pC2.val ∘ costaTorusProjection) z =
        -(costaCompactifiedPotential (costaTorusProjection z) *
          costaActualSaddleAwayLimitValue D z) := by
      change laplacian ((costaHolderSourceToCompactC2 (1 / 2 : ℝ≥0) p).val ∘
        costaTorusProjection) z = _
      exact hread
    rw [hread']
    linarith [hjacobi z hz]
  intro z hz
  have hcandidate : ContDiffAt ℝ 2 (costaActualSaddleAwayLimitValue D) z :=
    costaActualSaddleAwayLimitValue_contDiffAt_regular D z hz
  have hpoisson : ContDiffAt ℝ 2 (pC2.val ∘ costaTorusProjection) z := by
    change ContDiffAt ℝ 2 (fun w : ℂ => p.val.1 (costaTorusProjection w)) z
    exact (costaCompactHolderSource_contDiff_cover (1 / 2 : ℝ≥0) p).contDiffAt
      (x := z)
  have hLaplacianSub (w : ℂ) (hw : w ∈ costaSaddleAwayLiftDomain) :
      laplacian (fun v : ℂ => costaActualSaddleAwayLimitValue D v -
        (pC2.val ∘ costaTorusProjection) v) w =
      laplacian (costaActualSaddleAwayLimitValue D) w -
        laplacian (pC2.val ∘ costaTorusProjection) w := by
    have hc := costaActualSaddleAwayLimitValue_contDiffAt_regular D w hw
    have hp : ContDiffAt ℝ 2 (pC2.val ∘ costaTorusProjection) w := by
      change ContDiffAt ℝ 2 (fun v : ℂ => p.val.1 (costaTorusProjection v)) w
      exact (costaCompactHolderSource_contDiff_cover (1 / 2 : ℝ≥0) p).contDiffAt
        (x := w)
    exact hc.laplacian_sub hp
  refine ⟨hcandidate.sub hpoisson, ?_⟩
  filter_upwards [costaSaddleAwayLiftDomain_isOpen.mem_nhds hz] with w hw
  rw [hLaplacianSub w hw, hlapEq w hw]
  simp

lemma costaPositiveWeightGlobalLimitJacobiPoissonDifference_exists_harmonic_extension_at_saddle
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (hequiv : ∀ n, u n ∈ costaPhysicalHoleArticleWeightedSource hHM
      (ε n) (hε n) α)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (hjacobi : ∀ z ∈ costaSaddleAwayLiftDomain,
      laplacian (costaActualSaddleAwayLimitValue D) z +
        costaCompactifiedPotential (costaTorusProjection z) *
          costaActualSaddleAwayLimitValue D z = 0) :
    ∃ R : ℝ, 0 < R ∧ ∃ H : ℂ → ℝ,
      HarmonicOnNhd H (Metric.ball omega R) ∧
      (Metric.ball omega R \ {omega}).EqOn H
        (fun z : ℂ => costaActualSaddleAwayLimitValue D z -
          ((costaHolderSourceToCompactC2 (1 / 2 : ℝ≥0)
            (costaHolderPoissonInverse (1 / 2 : ℝ≥0) (by norm_num) (by norm_num)
              (costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget
                hHM α ε hε u hu D))).val ∘ costaTorusProjection) z) := by
  let p : CostaCompactHolderSource (1 / 2 : ℝ≥0) :=
    costaHolderPoissonInverse (1 / 2 : ℝ≥0) (by norm_num) (by norm_num)
      (costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget hHM α ε hε u hu D)
  let pC2 : costaCompactC2ScalarDomain := costaHolderSourceToCompactC2 (1 / 2 : ℝ≥0) p
  let difference : ℂ → ℝ := fun z => costaActualSaddleAwayLimitValue D z -
    (pC2.val ∘ costaTorusProjection) z
  obtain ⟨U, hU, hωU, hinj⟩ := isLocalHomeomorph_costaTorusProjection.isLocallyInjective omega
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hωU)
  have hpuncturedBall (z : ℂ) (hz : z ∈ Metric.ball omega R \ {omega}) :
      z ∈ costaSaddleAwayLiftDomain := by
    change costaTorusProjection z ≠ costaTorusProjection omega
    intro hproj
    have hzU : z ∈ U := hball hz.1
    have heq := hinj hzU hωU hproj
    exact hz.2 heq
  have hregularHarmonic :=
    costaPositiveWeightGlobalLimitJacobiPoissonDifference_harmonicOn_regular
      hHM α ε hε u hu hequiv D hjacobi
  let translate : ℂ → ℂ := fun z => omega + z
  let differenceAtSaddle : ℂ → ℝ := fun z => difference (translate z)
  have htranslatedHarmonic :
      HarmonicOnNhd differenceAtSaddle (Metric.ball (0 : ℂ) R \ {0}) := by
    intro z hz
    have hzshift : translate z ∈ Metric.ball omega R \ {omega} := by
      refine ⟨?_, ?_⟩
      · simpa [translate, Metric.mem_ball, Complex.dist_eq] using hz.1
      · intro heq
        have heq' : omega + z = omega := Set.mem_singleton_iff.mp heq
        have hz0 : z = 0 := by
          have hzero : omega + z = omega + 0 := by simpa using heq'
          exact add_left_cancel hzero
        exact hz.2 hz0
    have hreg := hpuncturedBall (translate z) hzshift
    have hh := hregularHarmonic (translate z) hreg
    have ha : AnalyticAt ℂ translate z := by
      dsimp [translate]
      fun_prop
    exact HarmonicPunctureGradient.harmonicAt_comp_analytic hh ha
  let torusCandidate : C(CostaParameterTorus, ℝ) :=
    ⟨costaActualSaddleAwayLimitValueOnTorus D,
      costaActualSaddleAwayLimitValueOnTorus_continuous hu D⟩
  let torusPoisson : C(CostaParameterTorus, ℝ) := costaHolderSourceToContinuous
    (1 / 2 : ℝ≥0) p
  let torusDifference : C(CostaParameterTorus, ℝ) := torusCandidate - torusPoisson
  let M : ℝ := ‖torusDifference‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hbounded (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R \ {0}) :
      |differenceAtSaddle z| ≤ M := by
    have hvalue : differenceAtSaddle z = torusDifference (costaTorusProjection (translate z)) := by
      dsimp [differenceAtSaddle, difference, torusDifference, torusCandidate,
        torusPoisson, torusCandidate]
      rw [costaActualSaddleAwayLimitValueOnTorus_lift D]
      rfl
    rw [hvalue]
    change ‖torusDifference (costaTorusProjection (translate z))‖ ≤ M
    calc
      ‖torusDifference (costaTorusProjection (translate z))‖ ≤ ‖torusDifference‖ :=
          torusDifference.norm_coe_le_norm _
      _ ≤ M := by dsimp [M]; linarith
  obtain ⟨H₀, hH₀, hH₀eq⟩ :=
    HarmonicInteriorGradientEstimate.exists_harmonic_extension_full hR hM
      htranslatedHarmonic hbounded
  let H : ℂ → ℝ := fun z => H₀ (z - omega)
  have hH : HarmonicOnNhd H (Metric.ball omega R) := by
    intro z hz
    have hz' : z - omega ∈ Metric.ball (0 : ℂ) R := by
      simpa [Metric.mem_ball, Complex.dist_eq] using hz
    have hh := hH₀ (z - omega) hz'
    have ha : AnalyticAt ℂ (fun w : ℂ => w - omega) z := by fun_prop
    exact HarmonicPunctureGradient.harmonicAt_comp_analytic hh ha
  refine ⟨R, hR, H, hH, ?_⟩
  intro z hz
  let w := z - omega
  have hw : w ∈ Metric.ball (0 : ℂ) R \ {0} := by
    refine ⟨?_, ?_⟩
    · simpa [w, Metric.mem_ball, Complex.dist_eq] using hz.1
    · intro hw0
      apply hz.2
      apply Set.mem_singleton_iff.mpr
      exact sub_eq_zero.mp (Set.mem_singleton_iff.mp hw0)
  have heq := hH₀eq hw
  have htranslate : translate w = z := by dsimp [translate, w]; ring
  change H₀ w = difference z
  simpa [differenceAtSaddle, htranslate] using heq

/-- The exact Poisson comparison difference vanishes globally once the actual
candidate satisfies its Jacobi equation on the punctured cover. Removability
first makes the existing continuous torus difference harmonic at the saddle;
periodicity then makes it harmonic on the whole plane, where bounded harmonic
Liouville and the two exact zero-mean identities force it to be zero. -/
lemma costaPositiveWeightGlobalLimitJacobiPoissonDifference_eq_zero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (hequiv : ∀ n, u n ∈ costaPhysicalHoleArticleWeightedSource hHM
      (ε n) (hε n) α)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (hjacobi : ∀ z ∈ costaSaddleAwayLiftDomain,
      laplacian (costaActualSaddleAwayLimitValue D) z +
        costaCompactifiedPotential (costaTorusProjection z) *
          costaActualSaddleAwayLimitValue D z = 0) :
    ∀ z : ℂ, costaActualSaddleAwayLimitValue D z =
      ((costaHolderSourceToCompactC2 (1 / 2 : ℝ≥0)
        (costaHolderPoissonInverse (1 / 2 : ℝ≥0) (by norm_num) (by norm_num)
          (costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget
            hHM α ε hε u hu D))).val ∘ costaTorusProjection) z := by
  let target : CostaCompactHolderTarget (1 / 2 : ℝ≥0) :=
    costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget hHM α ε hε u hu D
  let p : CostaCompactHolderSource (1 / 2 : ℝ≥0) :=
    costaHolderPoissonInverse (1 / 2 : ℝ≥0) (by norm_num) (by norm_num) target
  let pC2 : costaCompactC2ScalarDomain :=
    costaHolderSourceToCompactC2 (1 / 2 : ℝ≥0) p
  let torusCandidate : C(CostaParameterTorus, ℝ) :=
    ⟨costaActualSaddleAwayLimitValueOnTorus D,
      costaActualSaddleAwayLimitValueOnTorus_continuous hu D⟩
  let torusPoisson : C(CostaParameterTorus, ℝ) := costaHolderSourceToContinuous
    (1 / 2 : ℝ≥0) p
  let torusDifference : C(CostaParameterTorus, ℝ) := torusCandidate - torusPoisson
  let f : ℂ → ℝ := fun z => torusDifference (costaTorusProjection z)
  have hfEq (z : ℂ) : f z = costaActualSaddleAwayLimitValue D z -
      (pC2.val ∘ costaTorusProjection) z := by
    dsimp [f, torusDifference, torusCandidate, torusPoisson]
    rw [costaActualSaddleAwayLimitValueOnTorus_lift D]
    rfl
  have hregular := costaPositiveWeightGlobalLimitJacobiPoissonDifference_harmonicOn_regular
    hHM α ε hε u hu hequiv D hjacobi
  obtain ⟨R, hR, H, hH, hEq⟩ :=
    costaPositiveWeightGlobalLimitJacobiPoissonDifference_exists_harmonic_extension_at_saddle
      hHM α ε hε u hu hequiv D hjacobi
  have hEqF : (Metric.ball omega R \ {omega}).EqOn H f := by
    intro z hz
    rw [hfEq]
    exact hEq hz
  have hpuncturedDense : Metric.ball omega R ⊆
      closure (Metric.ball omega R \ {omega}) := by
    have hdense : Dense ({omega}ᶜ : Set ℂ) := dense_compl_singleton omega
    simpa [Set.sdiff_eq] using hdense.open_subset_closure_inter Metric.isOpen_ball
  have hHcontinuous : ContinuousOn H (Metric.ball omega R) :=
    hH.contDiffOn.continuousOn
  have hfcontinuous : Continuous f := by
    dsimp [f]
    exact torusDifference.continuous.comp isCoveringMap_costaTorusProjection.continuous
  have hEqBall : (Metric.ball omega R).EqOn H f :=
    Set.EqOn.of_subset_closure hEqF hHcontinuous hfcontinuous.continuousOn
      (by intro z hz; exact hz.1) hpuncturedDense
  have hbase : HarmonicOnNhd f (Metric.ball omega R) := by
    intro z hz
    have hevent : H =ᶠ[𝓝 z] f := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact hEqBall hw
    exact (harmonicAt_congr_nhds hevent).mp (hH z hz)
  have hperiod (z : ℂ) (l : squareLattice) : f (z + l) = f z := by
    change torusDifference (costaTorusProjection (z + l)) = _
    rw [costaTorusProjection_add_period]
  have hglobal : HarmonicOnNhd f Set.univ := by
    intro z _
    by_cases hz : z ∈ costaSaddleAwayLiftDomain
    · have hactual := hregular z hz
      have hevent : (fun w : ℂ => costaActualSaddleAwayLimitValue D w -
          (pC2.val ∘ costaTorusProjection) w) =ᶠ[𝓝 z] f :=
        Filter.Eventually.of_forall fun w => (hfEq w).symm
      exact (harmonicAt_congr_nhds hevent).mp hactual
    · have hproj : costaTorusProjection z = costaTorusProjection omega := by
        change ¬(costaTorusProjection z ≠ costaTorusProjection omega) at hz
        exact not_ne_iff.mp hz
      have hmem : z - omega ∈ squareLattice :=
        QuotientAddGroup.eq_iff_sub_mem.mp hproj
      let l : squareLattice := ⟨z - omega, hmem⟩
      have hzEq : z = omega + (l : ℂ) := by dsimp [l]; ring
      have hωball : omega ∈ Metric.ball omega R := Metric.mem_ball_self hR
      have hωharm : HarmonicAt f omega := hbase omega hωball
      have hTz : z - (l : ℂ) = omega := by rw [hzEq]; ring
      have hbasePoint : HarmonicAt f (z - (l : ℂ)) := by rw [hTz]; exact hωharm
      have hanalytic : AnalyticAt ℂ (fun w : ℂ => w - (l : ℂ)) z := by fun_prop
      have hcomp : HarmonicAt (fun w : ℂ => f (w - (l : ℂ))) z :=
        HarmonicPunctureGradient.harmonicAt_comp_analytic
          (f := f) (g := fun w : ℂ => w - (l : ℂ)) (z := z) hbasePoint hanalytic
      have hevent : (fun w : ℂ => f (w - (l : ℂ))) =ᶠ[𝓝 z] f := by
        filter_upwards with w
        simpa using (hperiod (w - (l : ℂ)) l).symm
      exact (harmonicAt_congr_nhds hevent).mp hcomp
  have hbounded : Bornology.IsBounded (Set.range f) := by
    have hcompact : IsCompact (Set.range (torusDifference : CostaParameterTorus → ℝ)) :=
      isCompact_range torusDifference.continuous
    apply hcompact.isBounded.subset
    rintro x ⟨z, rfl⟩
    exact ⟨costaTorusProjection z, rfl⟩
  have hconstant := InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant
    f hglobal hbounded
  have hcandidateEquivariant : ∀ e : costaArticleSymmetryGroup, ∀ q,
      torusCandidate (costaArticleFullTorusAction e q) =
        costaArticleCharacter e * torusCandidate q := by
    intro e q
    exact costaActualSaddleAwayLimitValueOnTorus_article_action hequiv D e q
  have hcandidateMean :
      ∫ q, torusCandidate q ∂costaTorusHaarProbability = 0 :=
    costaArticle_equivariant_integral_zero torusCandidate hcandidateEquivariant
  have hpoissonMean :
      ∫ q, torusPoisson q ∂costaTorusHaarProbability = 0 := by
    dsimp [torusPoisson, p, target]
    exact costaHolderPoissonInverse_mean_zero (1 / 2 : ℝ≥0) (by norm_num) (by norm_num)
      (costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget hHM α ε hε u hu D)
  have hcandidateIntegrable : Integrable torusCandidate costaTorusHaarProbability :=
    torusCandidate.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoissonIntegrable : Integrable torusPoisson costaTorusHaarProbability :=
    torusPoisson.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : ∫ q, torusDifference q ∂costaTorusHaarProbability = 0 := by
    change ∫ q, (torusCandidate q - torusPoisson q) ∂costaTorusHaarProbability = 0
    rw [integral_sub hcandidateIntegrable hpoissonIntegrable, hcandidateMean, hpoissonMean]
    simp
  have hconstantOnTorus (q : CostaParameterTorus) : torusDifference q = torusDifference 0 := by
    let z : ℂ := Quotient.out q
    have hq : costaTorusProjection z = q := Quotient.out_eq q
    have hc := hconstant z 0
    change torusDifference (costaTorusProjection z) =
      torusDifference (costaTorusProjection 0) at hc
    rw [hq] at hc
    simpa [costaTorusProjection] using hc
  have hconstantZero : torusDifference 0 = 0 := by
    calc
      torusDifference 0 = ∫ _q, torusDifference 0 ∂costaTorusHaarProbability := by simp
      _ = ∫ q, torusDifference q ∂costaTorusHaarProbability := by
        congr 1
        funext q
        exact (hconstantOnTorus q).symm
      _ = 0 := hmean
  intro z
  have hz0 : f z = 0 := by
    simpa [f] using hconstantZero ▸ hconstantOnTorus (costaTorusProjection z)
  rw [hfEq z] at hz0
  exact sub_eq_zero.mp hz0

/-- The canonical zero extension of an actual positive-weight Jacobi diagonal
is a genuine compact `C²` Costa scalar. The proof identifies it with the
actual mean-zero Holder-Poisson solution; the removable harmonic difference
is controlled on the punctured cover and then extended by bounded harmonic
removability. -/
theorem costaPositiveWeightGlobalLimit_has_compact_C2_extension
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (hequiv : ∀ n, u n ∈ costaPhysicalHoleArticleWeightedSource hHM
      (ε n) (hε n) α)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (hjacobi : ∀ z ∈ costaSaddleAwayLiftDomain,
      laplacian (costaActualSaddleAwayLimitValue D) z +
        costaCompactifiedPotential (costaTorusProjection z) *
          costaActualSaddleAwayLimitValue D z = 0) :
    ∃ v : costaCompactC2ScalarDomain,
      costaSaddleZeroExtension (costaActualSaddleAwayLimitValueOnTorus D) = v.val := by
  let target : CostaCompactHolderTarget (1 / 2 : ℝ≥0) :=
    costaPositiveWeightGlobalLimitJacobiLaplacianSourceTarget hHM α ε hε u hu D
  let p : CostaCompactHolderSource (1 / 2 : ℝ≥0) :=
    costaHolderPoissonInverse (1 / 2 : ℝ≥0) (by norm_num) (by norm_num) target
  let pC2 : costaCompactC2ScalarDomain :=
    costaHolderSourceToCompactC2 (1 / 2 : ℝ≥0) p
  have hcoverEq := costaPositiveWeightGlobalLimitJacobiPoissonDifference_eq_zero
    hHM α ε hε u hu hequiv D hjacobi
  have htorusEq (q : CostaParameterTorus) :
      costaActualSaddleAwayLimitValueOnTorus D q = pC2.val q := by
    let z : ℂ := Quotient.out q
    have hz : costaTorusProjection z = q := Quotient.out_eq q
    have h := hcoverEq z
    rw [← costaActualSaddleAwayLimitValueOnTorus_lift D z] at h
    simpa [target, p, pC2, hz] using h
  have hzero : costaActualSaddleAwayLimitValueOnTorus D
      (costaTorusProjection omega) = 0 := by
    change costaActualSaddleAwayLimitValue D
      (Quotient.out (costaTorusProjection omega)) = 0
    exact costa_actual_saddle_away_diagonal_global_value_eq_zero_at_saddle
      hHM α ε hε u hu D (Quotient.out (costaTorusProjection omega))
      (Quotient.out_eq (costaTorusProjection omega))
  have hcanonical : costaSaddleZeroExtension
      (costaActualSaddleAwayLimitValueOnTorus D) =
        costaActualSaddleAwayLimitValueOnTorus D := by
    funext q
    by_cases hq : q = costaTorusProjection omega
    · subst q
      simp [costaSaddleZeroExtension, hzero]
    · simp [costaSaddleZeroExtension, hq]
  refine ⟨pC2, ?_⟩
  rw [hcanonical]
  exact funext htorusEq

/-- The compact C² extension theorem needs only decay of the actual Holder
Jacobi targets along the diagonal sequence.  The punctured Jacobi equation is
derived from the local C² diagonal and target readback, so it is not an
independent assumption on the limit. -/
theorem costaPositiveWeightGlobalLimit_has_compact_C2_extension_of_target_decay
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (hequiv : ∀ n, u n ∈ costaPhysicalHoleArticleWeightedSource hHM
      (ε n) (hε n) α)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (jacobiTarget : ∀ n, CostaPhysicalHoleHolderTarget hHM (ε n) α)
    (hjacobiNorm : Filter.Tendsto (fun n => ‖jacobiTarget n‖)
      Filter.atTop (𝓝 0))
    (hjacobiRead : ∀ n, costaPhysicalHoleHolderTargetToContinuous hHM
      (ε n) (hε n) α (jacobiTarget n) =
        costaWeightedHoleJacobiContinuousOperator hHM (ε n) (hε n) α (u n)) :
    ∃ v : costaCompactC2ScalarDomain,
      costaSaddleZeroExtension (costaActualSaddleAwayLimitValueOnTorus D) = v.val := by
  have hjacobi := costa_actual_saddle_away_diagonal_global_jacobi
    hHM α ε hε u D jacobiTarget hjacobiNorm hjacobiRead
  exact costaPositiveWeightGlobalLimit_has_compact_C2_extension
    hHM α ε hε u hu hequiv D hjacobi


end SteklovLean.Costa

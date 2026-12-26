module

public import SteklovLean.Costa.ArticleVariableTimeProperness
public import SteklovLean.Costa.WeightedOpenLiftSource

@[expose] public section

/-! The article's weighted source controls the actual variable time `u/θ` on
the whole punctured physical exterior, and hence preserves properness of the
actual Costa position under the cutoff flow. -/
noncomputable section
namespace SteklovLean.Costa

open Set
open scoped Topology ContDiff RealInnerProductSpace NNReal

/-- The regular Costa surface outside the physical hole. Its image includes
the boundary level and excludes the three punctures that represent ends. -/
abbrev CostaArticleExteriorDomain (ε : ℝ) :=
  {q : costaRegularTorusOpen // ε ≤ ‖costaEuclideanTorusMap q‖}

theorem costaArticleExteriorPosition_isProperMap (ε : ℝ) :
    IsProperMap (fun q : CostaArticleExteriorDomain ε =>
      costaEuclideanTorusMap q.val) := by
  have hclosed : IsClosed
      {q : costaRegularTorusOpen | ε ≤ ‖costaEuclideanTorusMap q‖} :=
    isClosed_le continuous_const
      (continuous_norm.comp contMDiff_costaEuclideanTorusMap.continuous)
  have hinclusion : IsProperMap
      (fun q : CostaArticleExteriorDomain ε => q.val) :=
    hclosed.isProperMap_subtypeVal
  change IsProperMap
    (costaEuclideanTorusMap ∘ fun q : CostaArticleExteriorDomain ε => q.val)
  exact isProperMap_costaEuclideanTorusMap.comp hinclusion

/-- The actual exterior immersion supplies the corresponding point of the
compact physical-hole carrier, without filling or identifying its three ends
in the source domain. -/
def costaArticleExteriorSourceCarrierPoint
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hεscale : ε < costaArticleScaleRadius hHM)
    (q : CostaArticleExteriorDomain ε) : CostaPhysicalHoleCarrier ε :=
  ⟨q.val.val, (costaPhysicalHoleDomain_regular_iff hHM ε hεscale q.val).mpr q.property⟩

theorem costaArticleExteriorSourceCarrierPoint_continuous
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ)
    (hεscale : ε < costaArticleScaleRadius hHM) :
    Continuous (costaArticleExteriorSourceCarrierPoint hHM ε hεscale) := by
  exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    (fun q => (costaPhysicalHoleDomain_regular_iff hHM ε hεscale q.val).mpr q.property)

/-- The article's variable flow time evaluated on the actual weighted source
and the actual normal-speed denominator. -/
def costaArticleWeightedSourceTime
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (ρ R : ℝ)
    (normalExtension : CostaAmbient → CostaAmbient)
    (q : CostaArticleExteriorDomain ε) : ℝ :=
  costaPhysicalHoleWeightedSourceValue hHM ε hε α u
      (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) /
    inner ℝ
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaEuclideanTorusMap q.val))
      (costaUnitNormal q.val)

lemma costaArticleWeightedSource_value_norm_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (q : CostaPhysicalHoleCarrier ε) :
    ‖costaPhysicalHoleWeightedSourceValue hHM ε hε α u q‖ ≤
      costaPhysicalHoleWeight hHM ε q * ‖u‖ :=
  costaPhysicalHoleWeightedSourceValue_norm_le hHM ε hε α u q

/-- Continuity of the article time on the full regular physical exterior.
The actual smooth cutoff field, source carrier, and immersion are composed
before taking the quotient; the speed lower bound supplies nonvanishing. -/
theorem costaArticleWeightedSourceTime_continuous
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (ρ R : ℝ)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hspeed : ∀ q : costaRegularTorusOpen,
      (1 / 2 : ℝ) ≤ inner ℝ
        (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaEuclideanTorusMap q)) (costaUnitNormal q)) :
    Continuous (costaArticleWeightedSourceTime hHM ε hε hεscale α u
      ρ R normalExtension) := by
  let X := CostaArticleExteriorDomain ε
  let pos : X → CostaAmbient := fun q => costaEuclideanTorusMap q.val
  have hpos : Continuous pos :=
    contMDiff_costaEuclideanTorusMap.continuous.comp continuous_subtype_val
  have hposNe (q : X) : pos q ≠ 0 := by
    intro hz
    have hnorm : ‖pos q‖ = 0 := by rw [hz, norm_zero]
    have hεle : ε ≤ 0 := by simpa [pos, hnorm] using q.property
    exact (not_le_of_gt hε) hεle
  have hFOn : ContDiffOn ℝ ∞ normalExtension {x : CostaAmbient | x ≠ 0} := by
    intro x hx
    exact hF.contDiffAt.contDiffWithinAt
  have hfield : ContDiffOn ℝ ∞
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel)
      {x : CostaAmbient | x ≠ 0} :=
    costaArticleCutoffField_actualLabel_contDiffOn ρ R normalExtension hFOn
  have hfieldCompOn : ContinuousOn
      (fun q : X => costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (pos q)) Set.univ :=
    hfield.continuousOn.comp hpos.continuousOn
      (by intro q hq; exact hposNe q)
  have hfieldComp : Continuous
      (fun q : X => costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (pos q)) := continuousOn_univ.mp hfieldCompOn
  have hnormal : Continuous (fun q : X => costaUnitNormal q.val) :=
    continuous_costaUnitNormal.comp continuous_subtype_val
  have htheta : Continuous (fun q : X => inner ℝ
      (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel (pos q))
      (costaUnitNormal q.val)) := hfieldComp.inner hnormal
  have hsource : Continuous (fun q : X =>
      costaPhysicalHoleWeightedSourceValue hHM ε hε α u
        (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q)) :=
    (costaPhysicalHoleWeightedSourceValue_continuous hHM ε hε α u).comp
      (costaArticleExteriorSourceCarrierPoint_continuous hHM ε hεscale)
  change Continuous (fun q : X =>
    costaPhysicalHoleWeightedSourceValue hHM ε hε α u
        (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) /
      inner ℝ (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
        (costaEuclideanTorusMap q.val)) (costaUnitNormal q.val))
  exact hsource.div htheta (by
    intro q
    have hq := hspeed q.val
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hq))

/-- A weighted source norm bound gives a uniform bound for the actual article
time `u/θ`. The global geometric estimate `θ ≥ 1/2` is used at each point. -/
theorem costaArticleWeightedSourceTime_abs_le
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (ρ R : ℝ)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hspeed : ∀ q : costaRegularTorusOpen,
      (1 / 2 : ℝ) ≤ inner ℝ
        (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaEuclideanTorusMap q)) (costaUnitNormal q))
    (C : ℝ) (hC : 0 ≤ C) (hnorm : ‖u‖ ≤ C * ε)
    (q : CostaArticleExteriorDomain ε) :
    |costaArticleWeightedSourceTime hHM ε hε hεscale α u
      ρ R normalExtension q| ≤
        2 * (costaPhysicalHoleWeight hHM ε
          (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) * (C * ε)) := by
  let v := costaPhysicalHoleWeightedSourceValue hHM ε hε α u
    (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q)
  let d := inner ℝ
    (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
      (costaEuclideanTorusMap q.val)) (costaUnitNormal q.val)
  have hv : 0 ≤ costaPhysicalHoleWeight hHM ε
      (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) := by
    simpa [costaPhysicalHoleWeight] using
      (costaArticleSaddleWeight_bounds hHM
        (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q).val).1
  have ha : |v| ≤ costaPhysicalHoleWeight hHM ε
      (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) * (C * ε) := by
    dsimp [v]
    calc
      |costaPhysicalHoleWeightedSourceValue hHM ε hε α u
          (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q)| =
        ‖costaPhysicalHoleWeightedSourceValue hHM ε hε α u
          (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q)‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ costaPhysicalHoleWeight hHM ε
          (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) * ‖u‖ :=
        costaArticleWeightedSource_value_norm_le hHM ε hε α u _
      _ ≤ costaPhysicalHoleWeight hHM ε
          (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) * (C * ε) :=
        mul_le_mul_of_nonneg_left hnorm hv
  have hd : (1 / 2 : ℝ) ≤ d := hspeed q.val
  have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hCε : 0 ≤ C * ε := mul_nonneg hC hε.le
  have hweighted : 0 ≤ costaPhysicalHoleWeight hHM ε
      (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) * (C * ε) :=
    mul_nonneg hv hCε
  have hfactor : costaPhysicalHoleWeight hHM ε
      (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) * (C * ε) ≤
      (2 * (costaPhysicalHoleWeight hHM ε
        (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) * (C * ε))) * d := by
    have hmul := mul_le_mul_of_nonneg_left hd
      (show 0 ≤ 2 * (costaPhysicalHoleWeight hHM ε
        (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) * (C * ε)) by positivity)
    nlinarith [hmul]
  rw [costaArticleWeightedSourceTime, abs_div, abs_of_pos hdpos]
  dsimp [v, d]
  exact (div_le_iff₀ hdpos).2 (ha.trans hfactor)


/-- For an actual weighted source with the article's `C ε` norm estimate,
the variable-time cutoff-flow image of the punctured physical exterior is
proper. All carriers, the actual Costa position and the normal-speed
denominator remain explicit. -/
theorem costaArticleWeightedSourceFlow_isProper
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (hεscale : ε < costaArticleScaleRadius hHM) (α : ℝ≥0)
    (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (ρ R : ℝ) (hρ : 0 < ρ) (hgap : 3 * ρ < R)
    (normalExtension : CostaAmbient → CostaAmbient)
    (hF : ContDiff ℝ ∞ normalExtension)
    (hspeed : ∀ q : costaRegularTorusOpen,
      (1 / 2 : ℝ) ≤ inner ℝ
        (costaArticleCutoffField ρ R normalExtension costaArticleEndLabel
          (costaEuclideanTorusMap q)) (costaUnitNormal q))
    (C : ℝ) (hC : 0 ≤ C) (hnorm : ‖u‖ ≤ C * ε) :
    IsProperMap (fun q : CostaArticleExteriorDomain ε =>
      costaArticleCutoffFlowAmbientMap ρ R hρ hgap normalExtension hF
        (costaArticleWeightedSourceTime hHM ε hε hεscale α u
          ρ R normalExtension q)
        (costaEuclideanTorusMap q.val)) := by
  have htimeBound (q : CostaArticleExteriorDomain ε) :
      |costaArticleWeightedSourceTime hHM ε hε hεscale α u
          ρ R normalExtension q| ≤
        2 * (3 * costaArticleScaleRadius hHM * (C * ε)) := by
    have hlocal := costaArticleWeightedSourceTime_abs_le hHM ε hε hεscale α u
      ρ R normalExtension hspeed C hC hnorm q
    have hw := costaPhysicalHoleWeight_upper_bound hHM ε
      (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q)
    have hCε : 0 ≤ C * ε := mul_nonneg hC hε.le
    calc
      _ ≤ 2 * (costaPhysicalHoleWeight hHM ε
          (costaArticleExteriorSourceCarrierPoint hHM ε hεscale q) * (C * ε)) := hlocal
      _ ≤ 2 * (3 * costaArticleScaleRadius hHM * (C * ε)) := by
        nlinarith [mul_le_mul_of_nonneg_right hw hCε]
  exact costaArticleCutoffFlowAmbientMap_isProper_of_bounded_time
    ρ R hρ hgap normalExtension hF
    (fun q : CostaArticleExteriorDomain ε => costaEuclideanTorusMap q.val)
    (costaArticleWeightedSourceTime hHM ε hε hεscale α u
      ρ R normalExtension)
    (contMDiff_costaEuclideanTorusMap.continuous.comp continuous_subtype_val)
    (costaArticleWeightedSourceTime_continuous hHM ε hε hεscale α u
      ρ R normalExtension hF hspeed)
    (costaArticleExteriorPosition_isProperMap ε)
    (2 * (3 * costaArticleScaleRadius hHM * (C * ε))) htimeBound


end SteklovLean.Costa

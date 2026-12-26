module

public import SteklovLean.EuclideanClosable

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The weak derivative

`HasWeakLineDerivAt` is the weak derivative along a fixed vector `v`, on a finite-dimensional real vector space.
A `C¹` function is weakly differentiable with its classical derivative (`integral_fderiv_mul_test` in
`SteklovLean.EuclideanClosable`), and the weak derivative is unique almost everywhere. The definition uses integrals which are zero for
a non-integrable function; every theorem which needs integrability has it as a hypothesis.
-/

open MeasureTheory Filter Set Function
open scoped Topology ContDiff BigOperators ENNReal

noncomputable section

namespace SteklovLean.WeakDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **`g` is the weak derivative of `f` in the direction `v`**: integration by parts holds against
every smooth compactly supported test function. -/
def HasWeakLineDerivAt (μ : Measure E) (f g : E → ℝ) (v : E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, f x * (fderiv ℝ φ x v) ∂μ = - ∫ x, g x * φ x ∂μ

/-- A weak directional derivative tested only against smooth compact functions whose topological
support stays in `U`.  This is the local form appropriate for an honest chart overlap: it keeps
the same raw-Haar integration-by-parts convention as `HasWeakLineDerivAt`, while making the
admissible test domain explicit instead of falsely asserting a global derivative. -/
def HasWeakLineDerivAtOn (μ : Measure E) (f g : E → ℝ) (v : E) (U : Set E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ x, f x * (fderiv ℝ φ x v) ∂μ = - ∫ x, g x * φ x ∂μ

/-- A local weak derivative together with explicit `L²` control of both displayed functions on
every compact subset of its test domain.  The compact measures are restrictions of the same
measure used in integration by parts, so this records local integrability without silently
promoting it to a global statement. -/
def HasWeakLineDerivAtOnLocallyL2 (μ : Measure E) (f g : E → ℝ) (v : E) (U : Set E) : Prop :=
  HasWeakLineDerivAtOn μ f g v U ∧
    ∀ K : Set E, IsCompact K → K ⊆ U →
      MemLp f 2 (μ.restrict K) ∧ MemLp g 2 (μ.restrict K)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A local weak identity is unchanged when its two representatives agree on the displayed test
domain.  Unlike global a.e. congruence, this uses the test-support inclusion explicitly, so it
does not assert equality outside `U`. -/
theorem HasWeakLineDerivAtOn.congr_on {f f' g g' : E → ℝ} {v : E} {U : Set E}
    (h : HasWeakLineDerivAtOn μ f g v U)
    (hf : ∀ x ∈ U, f x = f' x) (hg : ∀ x ∈ U, g x = g' x) :
    HasWeakLineDerivAtOn μ f' g' v U := by
  intro φ hφ hφc hφU
  have e1 : ∫ x, f' x * fderiv ℝ φ x v ∂μ =
      ∫ x, f x * fderiv ℝ φ x v ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change f' x * fderiv ℝ φ x v = f x * fderiv ℝ φ x v
    by_cases hderiv : fderiv ℝ φ x v = 0
    · simp [hderiv]
    · rw [← hf x (hφU (EuclideanClosable.tsupport_fderiv_apply_subset v
        (subset_tsupport _ hderiv)))]
  have e2 : ∫ x, g' x * φ x ∂μ = ∫ x, g x * φ x ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change g' x * φ x = g x * φ x
    by_cases hphi : φ x = 0
    · simp [hphi]
    · rw [← hg x (hφU (subset_tsupport _ hphi))]
  rw [e1, e2]
  exact h φ hφ hφc hφU

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Local weak Leibniz rule against a smooth multiplier.**  The test function is multiplied
by the coefficient before using the local weak identity; `tsupport_mul_subset_right` is the
reason that this remains an admissible test on `U`.  The three pairing-integrability hypotheses
remain explicit, so this theorem does not obtain a second derivative or an `L²` bound merely
from the bare local integral identity. -/
theorem HasWeakLineDerivAtOn.mul_smooth {f g psi : E → ℝ} {v : E} {U : Set E}
    (h : HasWeakLineDerivAtOn μ f g v U) (hpsi : ContDiff ℝ ∞ psi)
    (hint1 : ∀ phi : E → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ U →
      Integrable (fun x ↦ psi x * f x * fderiv ℝ phi x v) μ)
    (hint2 : ∀ phi : E → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ U →
      Integrable (fun x ↦ f x * fderiv ℝ psi x v * phi x) μ)
    (hint3 : ∀ phi : E → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi → tsupport phi ⊆ U →
      Integrable (fun x ↦ psi x * g x * phi x) μ) :
    HasWeakLineDerivAtOn μ (fun x ↦ psi x * f x)
      (fun x ↦ psi x * g x + f x * fderiv ℝ psi x v) v U := by
  intro phi hphi hphic hphiU
  have htest : ContDiff ℝ ∞ (fun x ↦ psi x * phi x) := hpsi.mul hphi
  have htestc : HasCompactSupport (fun x ↦ psi x * phi x) := hphic.mul_left
  have htestU : tsupport (fun x ↦ psi x * phi x) ⊆ U :=
    tsupport_mul_subset_right.trans hphiU
  have hprodDeriv (x : E) :
      fderiv ℝ (fun y ↦ psi y * phi y) x v =
        psi x * fderiv ℝ phi x v + fderiv ℝ psi x v * phi x := by
    have hmul :=
      ((hpsi.differentiable (by simp) x).hasFDerivAt.mul
        (hphi.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (psi * phi) x v = _
    simpa [mul_comm] using congrArg (fun A : E →L[ℝ] ℝ ↦ A v) hmul
  have hleft :
      ∫ x, f x * fderiv ℝ (fun y ↦ psi y * phi y) x v ∂μ =
        ∫ x, psi x * f x * fderiv ℝ phi x v ∂μ +
          ∫ x, f x * fderiv ℝ psi x v * phi x ∂μ := by
    rw [← integral_add (hint1 phi hphi hphic hphiU) (hint2 phi hphi hphic hphiU)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change f x * (fderiv ℝ (fun y ↦ psi y * phi y) x v) = _
    rw [hprodDeriv]
    ring
  have hweak := h (fun x ↦ psi x * phi x) htest htestc htestU
  rw [hleft] at hweak
  have hweak' :
      ∫ x, psi x * f x * fderiv ℝ phi x v ∂μ +
          ∫ x, f x * fderiv ℝ psi x v * phi x ∂μ =
        -∫ x, psi x * g x * phi x ∂μ := by
    calc
      ∫ x, psi x * f x * fderiv ℝ phi x v ∂μ +
          ∫ x, f x * fderiv ℝ psi x v * phi x ∂μ =
          -∫ x, g x * (psi x * phi x) ∂μ := hweak
      _ = -∫ x, psi x * g x * phi x ∂μ := by
        congr 1
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        ring
  have htargetleft :
      ∫ x, (psi x * f x) * fderiv ℝ phi x v ∂μ =
        ∫ x, psi x * f x * fderiv ℝ phi x v ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have htargetright :
      ∫ x, (psi x * g x + f x * fderiv ℝ psi x v) * phi x ∂μ =
        ∫ x, psi x * g x * phi x ∂μ +
          ∫ x, f x * fderiv ℝ psi x v * phi x ∂μ := by
    rw [← integral_add (hint3 phi hphi hphic hphiU) (hint2 phi hphi hphic hphiU)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [htargetleft, htargetright]
  linarith [hweak']

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Local weak derivatives are additive once all four compact-test pairings are genuinely
integrable on the stated domain.  The hypotheses are not redundant: without them Lean's bare
integrals can take their zero junk value, so this does not silently create an identity for an
arbitrary pair of functions. -/
theorem HasWeakLineDerivAtOn.add {f₁ f₂ g₁ g₂ : E → ℝ} {v : E} {U : Set E}
    (h₁ : HasWeakLineDerivAtOn μ f₁ g₁ v U) (h₂ : HasWeakLineDerivAtOn μ f₂ g₂ v U)
    (hf₁ : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ f₁ x * (fderiv ℝ φ x v)) μ)
    (hf₂ : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ f₂ x * (fderiv ℝ φ x v)) μ)
    (hg₁ : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ g₁ x * φ x) μ)
    (hg₂ : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      Integrable (fun x ↦ g₂ x * φ x) μ) :
    HasWeakLineDerivAtOn μ (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) v U := by
  intro φ hφ hφc hφU
  have hsplitf : ∫ x, (f₁ x + f₂ x) * (fderiv ℝ φ x v) ∂μ
      = ∫ x, f₁ x * (fderiv ℝ φ x v) ∂μ + ∫ x, f₂ x * (fderiv ℝ φ x v) ∂μ := by
    rw [← integral_add (hf₁ φ hφ hφc hφU) (hf₂ φ hφ hφc hφU)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  have hsplitg : ∫ x, (g₁ x + g₂ x) * φ x ∂μ
      = ∫ x, g₁ x * φ x ∂μ + ∫ x, g₂ x * φ x ∂μ := by
    rw [← integral_add (hg₁ φ hφ hφc hφU) (hg₂ φ hφ hφc hφU)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [hsplitf, hsplitg, h₁ φ hφ hφc hφU, h₂ φ hφ hφc hφU]
  ring


omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A function whose topological support lies in a measurable set has the same integral for the
raw measure and for its restriction to that set.  This is the elementary measure seam needed to
compare chart-local weak identities on an overlap; it does not move a derivative through a chart
map or infer integrability. -/
theorem integral_restrict_eq_integral_of_tsupport_subset {F : E → ℝ} {K : Set E}
    (hK : MeasurableSet K) (hFK : tsupport F ⊆ K) :
    ∫ x, F x ∂(μ.restrict K) = ∫ x, F x ∂μ := by
  rw [← integral_indicator hK]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hxK : x ∈ K
  · simp [hxK]
  · have hzero : F x = 0 := by
      by_contra hFx
      exact hxK (hFK (subset_tsupport _ hFx))
    simp [hxK, hzero]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A local weak identity may be read against a measurable restricted measure when its whole
test domain lies in the restriction set.  The proof changes only the two compact-test integrals;
in particular it neither extends the test domain nor supplies a global weak derivative. -/
theorem HasWeakLineDerivAtOn.restrict_measure {f g : E → ℝ} {v : E} {U K : Set E}
    (H : HasWeakLineDerivAtOn μ f g v U) (hK : MeasurableSet K) (hUK : U ⊆ K) :
    HasWeakLineDerivAtOn (μ.restrict K) f g v U := by
  intro φ hφ hφc hφU
  rw [integral_restrict_eq_integral_of_tsupport_subset hK
      ((tsupport_mul_subset_right.trans
        (EuclideanClosable.tsupport_fderiv_apply_subset v)).trans (hφU.trans hUK)),
    integral_restrict_eq_integral_of_tsupport_subset hK
      (tsupport_mul_subset_right.trans (hφU.trans hUK))]
  exact H φ hφ hφc hφU

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A compact-local weak `L²` witness restricts to a smaller explicit test domain.  Both the
weak identity and every compact `L²` pair are reused only through the displayed inclusion; this
does not extend the witness or its estimates beyond the original domain. -/
theorem HasWeakLineDerivAtOnLocallyL2.restrict {f g : E → ℝ} {v : E} {U V : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (hVU : V ⊆ U) :
    HasWeakLineDerivAtOnLocallyL2 μ f g v V := by
  refine ⟨?_, ?_⟩
  · intro φ hφ hφc hφV
    exact H.1 φ hφ hφc (hφV.trans hVU)
  · intro K hK hKV
    exact H.2 K hK (hKV.trans hVU)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A compact-local weak `L²` witness may be compared on a measurable restricted measure when
its test domain lies in that set.  Every compact `L²` slot is transferred by the literal iterated
restriction equality, so this makes no weighted estimate or atlas-gluing claim. -/
theorem HasWeakLineDerivAtOnLocallyL2.restrict_measure {f g : E → ℝ} {v : E} {U K : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (hK : MeasurableSet K) (hUK : U ⊆ K) :
    HasWeakLineDerivAtOnLocallyL2 (μ.restrict K) f g v U := by
  refine ⟨H.1.restrict_measure hK hUK, ?_⟩
  intro L hL hLU
  rcases H.2 L hL hLU with ⟨hf, hg⟩
  rw [Measure.restrict_restrict_of_subset (hLU.trans hUK)]
  exact ⟨hf, hg⟩


omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A global weak derivative restricts to every explicit local test domain. -/
theorem HasWeakLineDerivAt.toOn {f g : E → ℝ} {v : E} {U : Set E}
    (h : HasWeakLineDerivAt μ f g v) : HasWeakLineDerivAtOn μ f g v U := by
  intro φ hφ hφc _
  exact h φ hφ hφc


/-! ## 0. Compact local `L²` pairings -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A raw-Haar `L²` bound on a compact piece makes its product with a continuous compactly
supported test globally integrable whenever the test support lies in that piece.  The conclusion
is deliberately about the pairing only: it neither restricts nor transports a weak-derivative
identity. -/
theorem integrable_mul_test_of_memLp_restrict [IsFiniteMeasureOnCompacts μ]
    {f φ : E → ℝ} {K : Set E}
    (hf : MemLp f 2 (μ.restrict K)) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφK : tsupport φ ⊆ K) :
    Integrable (fun x ↦ f x * φ x) μ := by
  have hφlp : MemLp φ 2 (μ.restrict K) :=
    (hφ.memLp_of_hasCompactSupport hφc).restrict K
  have hprod : Integrable (fun x ↦ f x * φ x) (μ.restrict K) :=
    MemLp.integrable_mul (p := 2) (q := 2) hf hφlp
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp
  · exact hprod
  · intro x hx
    by_contra hxK
    have hφzero : φ x = 0 := by
      by_contra hφx
      exact hxK (hφK (subset_tsupport _ hφx))
    exact hx (mul_eq_zero_of_right _ hφzero)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The derivative side of the compact test pairing is integrable as well.  Its support stays
inside the original test support, so this applies the preceding local `L²` pairing lemma without
assuming any global `L²` bound on `f`. -/
theorem integrable_mul_fderiv_test_of_memLp_restrict [IsFiniteMeasureOnCompacts μ]
    {f φ : E → ℝ} {K : Set E} (v : E)
    (hf : MemLp f 2 (μ.restrict K)) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφK : tsupport φ ⊆ K) :
    Integrable (fun x ↦ f x * (fderiv ℝ φ x v)) μ := by
  apply integrable_mul_test_of_memLp_restrict hf
  · exact (EuclideanClosable.contDiff_fderiv_apply hφ v).continuous
  · exact EuclideanClosable.hasCompactSupport_fderiv_apply hφc v
  · exact (EuclideanClosable.tsupport_fderiv_apply_subset v).trans hφK


omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Multiplication by a continuous scalar preserves `L²` on a compact restriction.  The scalar
is bounded only on `K` and is therefore placed in `L∞(μ|K)` before applying Hölder; no compact
support or global bound on that scalar is assumed. -/
theorem memLp_mul_continuous_restrict_compact {f psi : E → ℝ} {K : Set E}
    (hf : MemLp f 2 (μ.restrict K)) (hK : IsCompact K) (hpsi : Continuous psi) :
    MemLp (fun x ↦ psi x * f x) 2 (μ.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hpsi.continuousOn
  have hpsiTop : MemLp psi (⊤ : ℝ≥0∞) (μ.restrict K) :=
    memLp_top_of_bound hpsi.aestronglyMeasurable.restrict C (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hC x hx)
  have hmul := hpsiTop.mul hf (p := (⊤ : ℝ≥0∞)) (q := 2) (r := 2)
  exact hmul


omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A compact-local `L²` weak derivative satisfies the three genuine pairing hypotheses of the
local weak Leibniz rule for every smooth multiplier.  Each is proved on the actual compact
support of the test, so no global `L²` control of either factor is introduced.  The conclusion
is only the localized weak identity; local `L²` stability of the product is a separate estimate.
-/
theorem HasWeakLineDerivAtOnLocallyL2.mul_smooth [IsFiniteMeasureOnCompacts μ]
    {f g psi : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (hpsi : ContDiff ℝ ∞ psi) :
    HasWeakLineDerivAtOn μ (fun x ↦ psi x * f x)
      (fun x ↦ psi x * g x + f x * fderiv ℝ psi x v) v U := by
  apply H.1.mul_smooth hpsi
  · intro phi hphi hphic hphiU
    rcases H.2 (tsupport phi) hphic hphiU with ⟨hfK, _⟩
    have hI := integrable_mul_test_of_memLp_restrict hfK
      (hpsi.continuous.mul (EuclideanClosable.contDiff_fderiv_apply hphi v).continuous)
      (EuclideanClosable.hasCompactSupport_fderiv_apply hphic v).mul_left
      (tsupport_mul_subset_right.trans (EuclideanClosable.tsupport_fderiv_apply_subset v))
    simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI
  · intro phi hphi hphic hphiU
    rcases H.2 (tsupport phi) hphic hphiU with ⟨hfK, _⟩
    let dpsi : E → ℝ := fun x ↦ fderiv ℝ psi x v
    have hdpsi : Continuous dpsi := by
      simpa only [dpsi] using
        ((hpsi.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hI := integrable_mul_test_of_memLp_restrict hfK (hdpsi.mul hphi.continuous)
      hphic.mul_left tsupport_mul_subset_right
    simpa only [dpsi, Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI
  · intro phi hphi hphic hphiU
    rcases H.2 (tsupport phi) hphic hphiU with ⟨_, hgK⟩
    have hI := integrable_mul_test_of_memLp_restrict hgK
      (hpsi.continuous.mul hphi.continuous) hphic.mul_left tsupport_mul_subset_right
    simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hI

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The local weak Leibniz construction preserves both compact-local `L²` slots.  On every
compact `K ⊆ U`, the smooth coefficient and its directional derivative are only bounded on
`K`; `memLp_mul_continuous_restrict_compact` records precisely that local estimate.  This is
still Euclidean local calculus and does not identify the resulting witness across chart maps.
-/
theorem HasWeakLineDerivAtOnLocallyL2.mul_smooth_locallyL2 [IsFiniteMeasureOnCompacts μ]
    {f g psi : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (hpsi : ContDiff ℝ ∞ psi) :
    HasWeakLineDerivAtOnLocallyL2 μ (fun x ↦ psi x * f x)
      (fun x ↦ psi x * g x + f x * fderiv ℝ psi x v) v U := by
  refine ⟨H.mul_smooth hpsi, ?_⟩
  intro K hK hKU
  rcases H.2 K hK hKU with ⟨hfK, hgK⟩
  refine ⟨memLp_mul_continuous_restrict_compact hfK hK hpsi.continuous, ?_⟩
  have hdpsi : Continuous (fun x ↦ fderiv ℝ psi x v) :=
    (hpsi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hleft := memLp_mul_continuous_restrict_compact hgK hK hpsi.continuous
  have hright := memLp_mul_continuous_restrict_compact hfK hK hdpsi
  refine hleft.add ?_
  simpa only [mul_comm] using hright

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Compact-local weak `L²` derivatives are additive.  The four pairings needed to combine the
two local weak identities are recovered separately from the corresponding compact `L²` slots,
and the conclusion keeps the same explicit test domain `U`. -/
theorem HasWeakLineDerivAtOnLocallyL2.add [IsFiniteMeasureOnCompacts μ]
    {f₁ f₂ g₁ g₂ : E → ℝ} {v : E} {U : Set E}
    (H₁ : HasWeakLineDerivAtOnLocallyL2 μ f₁ g₁ v U)
    (H₂ : HasWeakLineDerivAtOnLocallyL2 μ f₂ g₂ v U) :
    HasWeakLineDerivAtOnLocallyL2 μ (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) v U := by
  refine ⟨?_, ?_⟩
  · apply H₁.1.add H₂.1
    · intro phi hphi hphic hphiU
      exact integrable_mul_fderiv_test_of_memLp_restrict v
        (H₁.2 (tsupport phi) hphic hphiU).1 hphi hphic Subset.rfl
    · intro phi hphi hphic hphiU
      exact integrable_mul_fderiv_test_of_memLp_restrict v
        (H₂.2 (tsupport phi) hphic hphiU).1 hphi hphic Subset.rfl
    · intro phi hphi hphic hphiU
      exact integrable_mul_test_of_memLp_restrict
        (H₁.2 (tsupport phi) hphic hphiU).2 hphi.continuous hphic Subset.rfl
    · intro phi hphi hphic hphiU
      exact integrable_mul_test_of_memLp_restrict
        (H₂.2 (tsupport phi) hphic hphiU).2 hphi.continuous hphic Subset.rfl
  · intro K hK hKU
    rcases H₁.2 K hK hKU with ⟨hf₁, hg₁⟩
    rcases H₂.2 K hK hKU with ⟨hf₂, hg₂⟩
    exact ⟨hf₁.add hf₂, hg₁.add hg₂⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A compact-local weak derivative is linear in its function and representative at a fixed
direction.  This is the constant-multiplier specialization of the proved compact smooth product
rule, so the local `L²` slots are rescaled rather than inferred from bare integrals. -/
theorem HasWeakLineDerivAtOnLocallyL2.const_smul [IsFiniteMeasureOnCompacts μ]
    {f g : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U) (c : ℝ) :
    HasWeakLineDerivAtOnLocallyL2 μ (fun x ↦ c * f x) (fun x ↦ c * g x) v U := by
  simpa using H.mul_smooth_locallyL2 (contDiff_const : ContDiff ℝ ∞ (fun _ : E ↦ c))


/-! ## 1. A `C¹` function is weakly differentiable -/


/-- **A classical derivative is a local weak derivative on an open Euclidean domain.**
The regularity assumptions are made only on `U`, and the conclusion tests only functions whose
topological support is contained in `U`.  Thus this is suitable for a chart-local representative,
but does not identify derivatives across charts or supply any local `L²` bounds. -/
theorem hasWeakLineDerivAtOn_of_differentiableOn {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (v : E) (hfd : ∀ x ∈ U, DifferentiableAt ℝ f x) (hfc : ContinuousOn f U)
    (hdfc : ContinuousOn (fun x ↦ fderiv ℝ f x v) U) :
    HasWeakLineDerivAtOn μ f (fun x ↦ fderiv ℝ f x v) v U := by
  intro φ hφ hφc hφU
  have h := EuclideanClosable.integral_fderiv_mul_test (μ := μ) v hU hfd hfc hdfc hφ hφc hφU
  linarith [h]


/-! ## 2. Uniqueness -/


omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A local weak identity is unchanged by almost-everywhere replacement on its explicit test
domain.  The domain implication is essential: the supplied a.e. equality is used only where the
test or its derivative can be nonzero. -/
theorem HasWeakLineDerivAtOn.congr_ae_on {f f' g g' : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOn μ f g v U)
    (hf : ∀ᵐ x ∂μ, x ∈ U → f x = f' x)
    (hg : ∀ᵐ x ∂μ, x ∈ U → g x = g' x) :
    HasWeakLineDerivAtOn μ f' g' v U := by
  intro φ hφ hφc hφU
  have e₁ : ∫ x, f' x * fderiv ℝ φ x v ∂μ =
      ∫ x, f x * fderiv ℝ φ x v ∂μ := by
    refine integral_congr_ae (hf.mono fun x hx ↦ ?_)
    change f' x * fderiv ℝ φ x v = f x * fderiv ℝ φ x v
    by_cases hderiv : fderiv ℝ φ x v = 0
    · simp [hderiv]
    · rw [← hx (hφU (EuclideanClosable.tsupport_fderiv_apply_subset v
        (subset_tsupport _ hderiv)))]
  have e₂ : ∫ x, g' x * φ x ∂μ = ∫ x, g x * φ x ∂μ := by
    refine integral_congr_ae (hg.mono fun x hx ↦ ?_)
    change g' x * φ x = g x * φ x
    by_cases hphi : φ x = 0
    · simp [hphi]
    · rw [← hx (hφU (subset_tsupport _ hphi))]
  rw [e₁, e₂]
  exact H φ hφ hφc hφU

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The compact-local `L²` interface is stable under the preceding almost-everywhere replacement
on its explicit test domain.  Each `L²` slot is changed only after restricting to a compact
subset of that domain. -/
theorem HasWeakLineDerivAtOnLocallyL2.congr_ae_on {f f' g g' : E → ℝ} {v : E} {U : Set E}
    (H : HasWeakLineDerivAtOnLocallyL2 μ f g v U)
    (hf : ∀ᵐ x ∂μ, x ∈ U → f x = f' x)
    (hg : ∀ᵐ x ∂μ, x ∈ U → g x = g' x) :
    HasWeakLineDerivAtOnLocallyL2 μ f' g' v U := by
  refine ⟨H.1.congr_ae_on hf hg, ?_⟩
  intro K hK hKU
  rcases H.2 K hK hKU with ⟨hfK, hgK⟩
  refine ⟨hfK.ae_eq ?_, hgK.ae_eq ?_⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae hf] with x hxK hx
    exact hx (hKU hxK)
  · filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae hg] with x hxK hx
    exact hx (hKU hxK)


/-! ## 3. The calculus -/


/-! ## 4. The weak derivative commutes with convolution

Mathlib differentiates a convolution by differentiating the *smooth* factor
(`HasCompactSupport.hasFDerivAt_convolution_right`); there is no statement anywhere relating
`f ⋆ ∂φ` to `(∂f) ⋆ φ` for a merely weakly differentiable `f`, because there is no weak derivative
to relate it to.  That identity is the engine of Meyers–Serrin: it is what makes the mollification
of a Sobolev function converge *in the Sobolev norm* and not merely in `L^p`.

It costs nothing beyond the definition: reflecting a test function about a point is again a test
function, and the chain rule contributes the sign. -/

section Reflect

variable (x : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- the reflection `y ↦ φ (x - y)` of a test function is a test function -/
theorem contDiff_reflect {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun y ↦ φ (x - y)) :=
  hφ.comp ((contDiff_const (c := x)).sub contDiff_id)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_reflect {φ : E → ℝ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (fun y ↦ φ (x - y)) :=
  hφc.comp_homeomorph (Homeomorph.subLeft x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- and the chain rule turns the derivative around -/
theorem fderiv_reflect {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (y v : E) :
    fderiv ℝ (fun z ↦ φ (x - z)) y v = -(fderiv ℝ φ (x - y) v) := by
  have hinner : HasFDerivAt (fun z : E ↦ x - z) (-ContinuousLinearMap.id ℝ E) y := by
    have h : HasFDerivAt (fun z : E ↦ x - z) (0 - ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
    refine h.congr_fderiv ?_
    rw [zero_sub]
  have houter : HasFDerivAt φ (fderiv ℝ φ (x - y)) (x - y) :=
    (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun z ↦ φ (x - z))
      ((fderiv ℝ φ (x - y)).comp (-ContinuousLinearMap.id ℝ E)) y := houter.comp y hinner
  rw [hcomp.fderiv]
  simp

end Reflect


end SteklovLean.WeakDeriv

section AxiomCheck


end AxiomCheck

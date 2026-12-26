module

public import SteklovLean.Costa.PlanarExteriorRobinModes
public import SteklovLean.Costa.RescaledBoundaryTraceLimit

@[expose] public section

/-! The glued exterior limit, its canonical radial traces, and the exact
article actions feed the one-sided planar Robin classifier. -/

noncomputable section
open Filter Topology Set
open Complex
open InnerProductSpace
open scoped ComplexConjugate
open scoped NNReal BoundedContinuousFunction
open scoped Laplacian

namespace SteklovLean.Costa

def costaRescaledExteriorCircleDirection (θ : AddCircle (1 : ℝ)) :
    {z : ℂ // ‖z‖ = 1} := costaRescaledExteriorUnitDirection θ

noncomputable def costaRescaledExteriorClosedLimitValue
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (Cgrad : ℝ) (hCgrad : 0 ≤ Cgrad)
    (hgradientBound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ Cgrad)
    (z : ℂ) : ℝ :=
  if hz : 1 < ‖z‖ then costaRescaledExteriorLimitValue Lv ⟨z, hz⟩
  else if hz : ‖z‖ = 1 then
    costaRescaledExteriorBoundaryValueTrace Lv Lg hderivExterior
      Cgrad hCgrad hgradientBound ⟨z, hz⟩
  else 0

/-- Assemble the exterior harmonic Robin classifier from the actual glued
field and its canonical radial value/gradient traces. The conclusion covers
the closed exterior disk; no interior regularity or ambient boundary extension
is assumed. -/
theorem costaRescaledExteriorClosedLimitValue_eq_zero_of_planar_traces
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hderivExterior : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitGradient Lg ⟨z, hz⟩) z)
    (hderivGradient : ∀ z (hz : 1 < ‖z‖),
      HasFDerivAt
        (fun w : ℂ => if hw : 1 < ‖w‖ then
          costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0)
        (costaRescaledExteriorLimitHessian Lh ⟨z, hz⟩) z)
    (Cvalue : ℝ)
    (hvalueGrowth : ∀ z,
      |costaRescaledExteriorLimitValue Lv z| ≤ Cvalue * ‖z.1‖)
    (Cgrad : ℝ) (hCgrad : 0 ≤ Cgrad)
    (hgradientBound : ∀ z,
      ‖costaRescaledExteriorLimitGradient Lg z‖ ≤ Cgrad)
    (Chessian : ℝ) (hChessian : 0 ≤ Chessian)
    (hhessianBound : ∀ z,
      ‖costaRescaledExteriorLimitHessian Lh z‖ ≤ Chessian)
    (hHarmonic : ∀ z, 1 < ‖z‖ → HarmonicAt
      (fun w : ℂ => if hw : 1 < ‖w‖ then
        costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0) z)
    (harticle : ∀ e z, costaRescaledExteriorLimitValue Lv
      ⟨costaPhysicalHolePlaneIsometry e z.1, by
        rw [(costaPhysicalHolePlaneIsometry e).norm_map]
        exact z.2⟩ = costaArticleCharacter e *
          costaRescaledExteriorLimitValue Lv z)
    (hrobin : ∀ θ,
      costaRescaledExteriorBoundaryValueTrace
        Lv Lg hderivExterior Cgrad hCgrad hgradientBound
          (costaRescaledExteriorCircleDirection θ) =
      costaRescaledExteriorBoundaryGradientTrace
        Lg Lh hderivGradient Chessian hChessian hhessianBound
          (costaRescaledExteriorCircleDirection θ)
          (costaRescaledExteriorCircleDirection θ).val) :
    ∀ z, 1 ≤ ‖z‖ → costaRescaledExteriorClosedLimitValue
      Lv Lg hderivExterior Cgrad hCgrad hgradientBound z = 0 := by
  let f := costaRescaledExteriorClosedLimitValue
    Lv Lg hderivExterior Cgrad hCgrad hgradientBound
  let g : ℂ → ℝ := fun w => if hw : 1 < ‖w‖ then
    costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0
  let F : ℝ → AddCircle (1 : ℝ) → ℝ := fun s θ =>
    costaRescaledExteriorPlanarReadout
      Lv Lg hderivExterior Cgrad hCgrad hgradientBound s θ
  let ft : ℝ → AddCircle (1 : ℝ) → ℂ := fun s θ =>
    ((costaRescaledExteriorPlanarRadialJet
      Lg Lh hderivGradient Chessian hChessian hhessianBound s θ : ℝ) : ℂ)
  have hreadoutEq (s : ℝ) (θ : AddCircle (1 : ℝ)) (hs : 0 ≤ s) :
      f (planeCirclePoint (Real.exp s) θ) = F s θ := by
    let y := costaRescaledExteriorCircleDirection θ
    have hpoint : planeCirclePoint (Real.exp s) θ =
        (Real.exp s) • y.val := by
      simp [y, costaRescaledExteriorCircleDirection,
        costaRescaledExteriorUnitDirection, planeCirclePoint]
    by_cases hspos : 0 < s
    · have hexp : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hspos
      have hnorm : ‖planeCirclePoint (Real.exp s) θ‖ = Real.exp s := by
        rw [norm_planeCirclePoint]
        exact abs_of_pos (Real.exp_pos s)
      have houter : 1 < ‖planeCirclePoint (Real.exp s) θ‖ := by
        rw [hnorm]
        exact hexp
      simp only [f, costaRescaledExteriorClosedLimitValue, dif_pos houter]
      simp only [F, costaRescaledExteriorPlanarReadout,
        costaRescaledExteriorPolarBoundaryValue,
        costaRescaledExteriorBoundaryValueRadialExtension,
        dif_pos hexp, costaRescaledExteriorValueAtRadius,
        costaRescaledExteriorUnitDirection,
        costaRescaledExteriorCircleDirection]
      exact congrArg (costaRescaledExteriorLimitValue Lv) (Subtype.ext hpoint)
    · have hs0 : s = 0 := le_antisymm (not_lt.mp hspos) hs
      subst s
      simp [f, F, costaRescaledExteriorClosedLimitValue,
        costaRescaledExteriorPlanarReadout,
        costaRescaledExteriorPolarBoundaryValue,
        costaRescaledExteriorBoundaryValueRadialExtension,
        y, hpoint, costaRescaledExteriorUnitDirection,
        costaRescaledExteriorCircleDirection, norm_planeCirclePoint]
  have hreadoutBoundary : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) =>
        ((f (planeCirclePoint (Real.exp p.1) p.2) : ℝ) : ℂ))
      (Ici 0 ×ˢ Set.univ) := by
    have hcont := costaRescaledExteriorPlanarReadout_continuousOn
      Lv Lg hderivExterior Cgrad hCgrad hgradientBound
    apply hcont.congr
    intro p hp
    exact congrArg (fun x : ℝ => (x : ℂ)) (hreadoutEq p.1 p.2 hp.1)
  have hftBoundary : ContinuousOn
      (fun p : ℝ × AddCircle (1 : ℝ) => ft p.1 p.2)
      (Ici 0 ×ˢ Set.univ) := by
    simpa [ft] using costaRescaledExteriorPlanarRadialJet_continuousOn
      Lg Lh hderivGradient Chessian hChessian hhessianBound
  have hderivBoundary : ∀ θ s, 0 ≤ s → HasDerivWithinAt
      (fun t : ℝ => ((f (planeCirclePoint (Real.exp t) θ) : ℝ) : ℂ))
      (ft s θ) (Ici 0) s := by
    intro θ s hs
    have hreadoutDeriv := costaRescaledExteriorPlanarReadout_hasDerivWithinAt
      Lv Lg Lh hderivExterior hderivGradient Cgrad Chessian hCgrad hChessian
      hgradientBound hhessianBound s hs θ
    have hevent : (fun t : ℝ =>
        ((f (planeCirclePoint (Real.exp t) θ) : ℝ) : ℂ)) =ᶠ[𝓝[Ici 0] s]
        (fun t => ((F t θ : ℝ) : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact congrArg (fun x : ℝ => (x : ℂ)) (hreadoutEq t θ ht)
    have hvalue := congrArg (fun x : ℝ => (x : ℂ)) (hreadoutEq s θ hs)
    simpa [ft, F] using hreadoutDeriv.congr_of_eventuallyEq hevent hvalue
  have hboundaryReadout (θ : AddCircle (1 : ℝ)) :
      F 0 θ = costaRescaledExteriorBoundaryValueTrace
        Lv Lg hderivExterior Cgrad hCgrad hgradientBound
          (costaRescaledExteriorCircleDirection θ) := by
    simp [F, costaRescaledExteriorPlanarReadout,
      costaRescaledExteriorPolarBoundaryValue,
      costaRescaledExteriorBoundaryValueRadialExtension,
      costaRescaledExteriorUnitDirection,
      costaRescaledExteriorCircleDirection]
  have hboundaryValue (θ : AddCircle (1 : ℝ)) :
      f (planeCirclePoint 1 θ) =
        costaRescaledExteriorBoundaryValueTrace
          Lv Lg hderivExterior Cgrad hCgrad hgradientBound
            (costaRescaledExteriorCircleDirection θ) := by
    have h := hreadoutEq 0 θ (le_rfl)
    simpa [F, costaRescaledExteriorPlanarReadout,
      costaRescaledExteriorPolarBoundaryValue,
      costaRescaledExteriorBoundaryValueRadialExtension,
      costaRescaledExteriorUnitDirection,
      costaRescaledExteriorCircleDirection] using h
  have hRobinBoundary (θ : AddCircle (1 : ℝ)) :
      -ft 0 θ +
        ((f (planeCirclePoint 1 θ) : ℝ) : ℂ) = 0 := by
    have hjet := hrobin θ
    have hjet' : ft 0 θ =
        ((costaRescaledExteriorBoundaryValueTrace
          Lv Lg hderivExterior Cgrad hCgrad hgradientBound
          (costaRescaledExteriorCircleDirection θ) : ℝ) : ℂ) := by
      simpa [ft, costaRescaledExteriorPlanarRadialJet,
        costaRescaledExteriorPolarBoundaryGradient,
        costaRescaledExteriorUnitDirection,
        costaRescaledExteriorCircleDirection] using
          congrArg (fun x : ℝ => (x : ℂ)) hjet.symm
    have hfield := congrArg (fun x : ℝ => (x : ℂ)) (hboundaryValue θ)
    rw [hjet', hfield]
    ring
  have htraceGrowth := costaRescaledExteriorBoundaryValueTrace_abs_le
    Lv Lg hderivExterior Cgrad hCgrad hgradientBound Cvalue hvalueGrowth
  have hbound : ∀ z, 1 ≤ ‖z‖ → |f z| ≤ Cvalue * ‖z‖ := by
    intro z hz
    by_cases hzext : 1 < ‖z‖
    · simpa [f, costaRescaledExteriorClosedLimitValue, hzext] using
        hvalueGrowth ⟨z, hzext⟩
    · have hzeq : ‖z‖ = 1 := le_antisymm (le_of_not_gt hzext) hz
      have h := htraceGrowth ⟨z, hzeq⟩
      simpa [f, costaRescaledExteriorClosedLimitValue, hzext, hzeq] using h
  have hclosedAction : ∀ e z, 1 ≤ ‖z‖ →
      f (costaPhysicalHolePlaneIsometry e z) = costaArticleCharacter e * f z := by
    intro e z hz
    by_cases hzext : 1 < ‖z‖
    · have hzA : 1 < ‖costaPhysicalHolePlaneIsometry e z‖ := by
        simpa only [(costaPhysicalHolePlaneIsometry e).norm_map] using hzext
      have h := harticle e ⟨z, hzext⟩
      simpa [f, costaRescaledExteriorClosedLimitValue, hzext, hzA] using h
    · have hzeq : ‖z‖ = 1 := le_antisymm (le_of_not_gt hzext) hz
      let y : {w : ℂ // ‖w‖ = 1} := ⟨z, hzeq⟩
      have hyA : ‖costaPhysicalHolePlaneIsometry e z‖ = 1 := by
        rw [(costaPhysicalHolePlaneIsometry e).norm_map, hzeq]
      have h := costaRescaledExteriorBoundaryValueTrace_article_action
        Lv Lg hderivExterior Cgrad hCgrad hgradientBound harticle e y
      simpa [f, costaRescaledExteriorClosedLimitValue, hzext, hzeq, hyA, y] using h
  let eConj : costaArticleSymmetryGroup := costaArticleDihedralEquiv (.sr 0)
  let eDiag : costaArticleSymmetryGroup := costaArticleDihedralEquiv (.sr 3)
  have harticleCharacter (e : costaArticleSymmetryGroup) :
      costaDihedralCharacter (costaArticleDihedralEquiv.symm e) =
        costaArticleCharacter e := by
    unfold costaDihedralCharacter costaArticleCharacter
    rw [costaArticleDihedralEquiv_symm_rep]
  have hmapConj (z : ℂ) : costaPhysicalHolePlaneIsometry eConj z = conj z := by
    have he : costaArticleDihedralEquiv.symm eConj = .sr 0 := by
      simp [eConj]
    rw [costaPhysicalHolePlaneIsometry_apply]
    rw [he]
    simp [costaPlaneDihedralMap]
  have hmapDiag (z : ℂ) : costaPhysicalHolePlaneIsometry eDiag z = I * conj z := by
    have he : costaArticleDihedralEquiv.symm eDiag = .sr 3 := by
      simp [eDiag]
    rw [costaPhysicalHolePlaneIsometry_apply]
    rw [he]
    change conj (I ^ (3 : ZMod 4).val * z) = I * conj z
    have hi : (3 : ZMod 4).val = 3 := by rfl
    rw [hi]
    calc
      conj (I ^ 3 * z) = conj ((-I) * z) := by norm_num
      _ = conj (-I) * conj z := map_mul _ _ _
      _ = I * conj z := by simp
  have hcharConj : costaArticleCharacter eConj = 1 := by
    have h := costaDihedralCharacter_named_generators.2.1
    calc
      costaArticleCharacter eConj =
          costaDihedralCharacter (costaArticleDihedralEquiv.symm eConj) :=
        (harticleCharacter eConj).symm
      _ = costaDihedralCharacter (.sr 0) := by rw [show
          costaArticleDihedralEquiv.symm eConj = .sr 0 from by simp [eConj]]
      _ = 1 := h
  have hcharDiag : costaArticleCharacter eDiag = -1 := by
    have h := costaDihedralCharacter_named_generators.2.2
    calc
      costaArticleCharacter eDiag =
          costaDihedralCharacter (costaArticleDihedralEquiv.symm eDiag) :=
        (harticleCharacter eDiag).symm
      _ = costaDihedralCharacter (.sr 3) := by rw [show
          costaArticleDihedralEquiv.symm eDiag = .sr 3 from by simp [eDiag]]
      _ = -1 := h
  have hconj : ∀ z, 1 ≤ ‖z‖ → f (conj z) = f z := by
    intro z hz
    have h := hclosedAction eConj z hz
    simpa only [hmapConj, hcharConj, one_mul] using h
  have hdiag : ∀ z, 1 ≤ ‖z‖ → f (I * conj z) = -f z := by
    intro z hz
    have h := hclosedAction eDiag z hz
    simpa only [hmapDiag, hcharDiag, neg_one_mul] using h
  have hHarmonicClosed : ∀ z, 1 < ‖z‖ → HarmonicAt f z := by
    intro z hz
    have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hEq : f =ᶠ[𝓝 z] g := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      simp [f, g, costaRescaledExteriorClosedLimitValue, hw]
    exact (harmonicAt_congr_nhds hEq).2 (hHarmonic z hz)
  have hzero := planarExterior_harmonic_zero_of_growth_robin_and_symmetry_of_oneSidedC1Trace
    hHarmonicClosed hreadoutBoundary hftBoundary hderivBoundary hbound
    hRobinBoundary hconj hdiag
  simpa [f] using hzero

/-- A diagonal Laplacian identity is a harmonicity statement in Mathlib's
`HarmonicAt` sense once the actual exterior jets and locally continuous
annular Hessian limits are supplied. -/
theorem costaRescaledExteriorLimit_harmonicAt_of_laplacian
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hcompatH : ∀ i j (hij : i ≤ j) y,
      Lh i y = Lh j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (jet : CostaRescaledExteriorBoundaryJetCertificate Lv Lg Lh)
    (hlap : ∀ z, 1 < ‖z‖ → Δ
      (fun w : ℂ => if hw : 1 < ‖w‖ then
        costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0) z = 0) :
    ∀ z, 1 < ‖z‖ → HarmonicAt
      (fun w : ℂ => if hw : 1 < ‖w‖ then
        costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0) z := by
  intro x hx
  let f : ℂ → ℝ := fun w => if hw : 1 < ‖w‖ then
    costaRescaledExteriorLimitValue Lv ⟨w, hw⟩ else 0
  let g : ℂ → CostaRescaledGradientCLM := fun w => if hw : 1 < ‖w‖ then
    costaRescaledExteriorLimitGradient Lg ⟨w, hw⟩ else 0
  let H : ℂ → CostaRescaledHessianCLM := fun w => if hw : 1 < ‖w‖ then
    costaRescaledExteriorLimitHessian Lh ⟨w, hw⟩ else 0
  let xext : CostaRescaledExteriorPoint := ⟨x, hx⟩
  let i := costaRescaledExteriorAnnulusIndex xext
  let a := costaRescaledExteriorAnnulusInner i
  let b := costaRescaledExteriorAnnulusOuter i
  let U : Set ℂ := {w | a < ‖w‖ ∧ ‖w‖ < b}
  have hindex := costaRescaledExteriorAnnulusIndex_bounds xext
  have hxU : x ∈ U := hindex
  have hai : 1 < a := by
    dsimp [a, costaRescaledExteriorAnnulusInner]
    have hrecip : 0 < 1 / ((i : ℝ) + 1) := by positivity
    linarith
  have hUopen : IsOpen U := by
    dsimp [U]
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  let ψ : U → CostaRescaledAnnulus a b := fun w =>
    ⟨w.val, ⟨le_of_lt w.property.1, le_of_lt w.property.2⟩⟩
  have hψ : Continuous ψ := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  have hlocalEq (w : U) : H w.val = Lh i (ψ w) := by
    have hwext : 1 < ‖w.val‖ :=
      lt_trans hai w.property.1
    dsimp only [H]
    rw [dif_pos hwext]
    simpa [ψ] using costaRescaledExteriorLimitHessian_eq_on_annulus Lh hcompatH
      ⟨w.val, hwext⟩ i w.property
  have hHcontinuousOn : ContinuousOn H U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont := (Lh i).continuous.comp hψ
    exact hcont.congr (fun w => (hlocalEq w).symm)
  have hHcontinuous : ContinuousAt H x :=
    hHcontinuousOn.continuousAt (hUopen.mem_nhds hxU)
  have hgradC1 : ContDiffAt ℝ 1 g x := by
    rw [contDiffAt_one_iff]
    refine ⟨H, U, hUopen.mem_nhds hxU, hHcontinuousOn, ?_⟩
    intro w hw
    have hwext : 1 < ‖w‖ :=
      lt_trans hai hw.1
    simpa [g, H, hwext] using jet.gradientDerivative w hwext
  have hfC2 : ContDiffAt ℝ 2 f x := by
    apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).2
    refine ⟨g, ?_, hgradC1⟩
    refine ⟨U, hUopen.mem_nhds hxU, ?_⟩
    intro w hw
    have hwext : 1 < ‖w‖ :=
      lt_trans hai hw.1
    simpa [f, g, hwext] using jet.valueDerivative w hwext
  have hΔ : Δ f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hUopen.mem_nhds hxU] with w hw
    have hwext : 1 < ‖w‖ :=
      lt_trans hai hw.1
    exact hlap w hwext
  exact ⟨hfC2, hΔ⟩

/-- The Costa diagonal Robin identity yields the Robin condition for the
canonical radial value and gradient traces from convergence of the actual
continuous physical Robin residual. -/
theorem costaPhysicalHoleRescaledExteriorBoundaryRobin_eq_of_diagonal_of_continuous_residual
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fv : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Fg : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Fh : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hlimV : ∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i)))
    (hlimG : ∀ i, Tendsto (fun n => Fg i (φ n)) atTop (𝓝 (Lg i)))
    (hlimH : ∀ i, Tendsto (fun n => Fh i (φ n)) atTop (𝓝 (Lh i)))
    (hactualV : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fv i (φ n) y = costaRescaledValueFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hactualG : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fg i (φ n) y = costaRescaledGradientFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hactualH : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fh i (φ n) y = costaRescaledHessianFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hcompatV : ∀ i j (hij : i ≤ j) y,
      Lv i y = Lv j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hcompatG : ∀ i j (hij : i ≤ j) y,
      Lg i y = Lg j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hcompatH : ∀ i j (hij : i ≤ j) y,
      Lh i y = Lh j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hRobinRadius : ∀ n,
      (sequence n).ε < costaBoundaryNormalRadius hHM)
    (hRobinNorm : Tendsto (fun n =>
      ‖costaWeightedSourceBoundaryRobinContinuousOperator hHM
        (sequence n).ε (sequence n).hε (hRobinRadius n) α (sequence n).u‖)
      atTop (𝓝 0))
    (jet : CostaRescaledExteriorBoundaryJetCertificate Lv Lg Lh) :
    ∀ θ,
      costaRescaledExteriorBoundaryValueTrace Lv Lg jet.valueDerivative
        (1 / Real.pi) (by positivity) jet.gradientBound
          (costaRescaledExteriorCircleDirection θ) =
      (costaRescaledExteriorBoundaryGradientTrace Lg Lh
        jet.gradientDerivative (1 / Real.pi ^ 2) (by positivity)
        jet.hessianBound (costaRescaledExteriorCircleDirection θ))
        (costaRescaledExteriorCircleDirection θ).val := by
  intro θ
  let y := costaRescaledExteriorCircleDirection θ
  obtain ⟨trace, gradientTrace, χ, hχ, t, q, hfront, hboundaryRadius,
      ⟨hcross, hvalue, hnormal, hconormal, hgradient, htraceEq,
        htraceCanonical, hgradientCanonical⟩⟩ :=
    costaPhysicalHoleRescaledExteriorLimit_robin_trace_of_diagonal
      hHM α hαpos εcap sequence hε φ hφ Fv Fg Fh Lv Lg Lh
      hlimV hlimG hlimH hactualV hactualG hactualH
      hcompatV hcompatG hcompatH hRobinRadius hRobinNorm jet
      y.val y.property
  calc
    costaRescaledExteriorBoundaryValueTrace Lv Lg jet.valueDerivative
        (1 / Real.pi) (by positivity) jet.gradientBound y = trace :=
      htraceCanonical.symm
    _ = gradientTrace := htraceEq
    _ = (costaRescaledExteriorBoundaryGradientTrace Lg Lh
        jet.gradientDerivative (1 / Real.pi ^ 2) (by positivity)
        jet.hessianBound y) y.val := hgradientCanonical

/-- The actual normalized Costa diagonal satisfies the closed-exterior
vanishing conclusion once its true weighted Jacobi residual tends to zero,
its sources lie in the article's symmetry class, and its continuous physical
Robin residual tends to zero. Harmonicity, growth, article symmetry, and the canonical
boundary Robin identity are all derived from those source hypotheses. -/
theorem costaPhysicalHoleRescaledExteriorClosedLimitValue_eq_zero_of_diagonal
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (hαpos : 0 < (α : ℝ)) (hα : α ≤ 1)
    (εcap : ℝ) (hcap : εcap ≤ costaWeightedSourceValueHolderRadius hHM)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (hY : Tendsto (fun n => ‖costaWeightedHoleJacobi hHM
      (sequence n).ε (sequence n).hε
      ((sequence n).hε₀.trans_le hcap) α hα ((sequence n).u)‖)
      atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fv : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Fg : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Fh : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lg : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledGradientCLM)
    (Lh : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ CostaRescaledHessianCLM)
    (hlimV : ∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i)))
    (hlimG : ∀ i, Tendsto (fun n => Fg i (φ n)) atTop (𝓝 (Lg i)))
    (hlimH : ∀ i, Tendsto (fun n => Fh i (φ n)) atTop (𝓝 (Lh i)))
    (hactualV : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fv i (φ n) y = costaRescaledValueFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hactualG : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fg i (φ n) y = costaRescaledGradientFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hactualH : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fh i (φ n) y = costaRescaledHessianFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap (sequence (φ n)) y)
    (hcompatV : ∀ i j (hij : i ≤ j) y,
      Lv i y = Lv j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hcompatG : ∀ i j (hij : i ≤ j) y,
      Lg i y = Lg j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hcompatH : ∀ i j (hij : i ≤ j) y,
      Lh i y = Lh j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hequiv : ∀ n, (sequence n).u ∈
      costaPhysicalHoleArticleWeightedSource hHM (sequence n).ε
        (sequence n).hε α)
    (hRobinRadius : ∀ n,
      (sequence n).ε < costaBoundaryNormalRadius hHM)
    (hRobinNorm : Tendsto (fun n =>
      ‖costaWeightedSourceBoundaryRobinContinuousOperator hHM
        (sequence n).ε (sequence n).hε (hRobinRadius n) α (sequence n).u‖)
      atTop (𝓝 0))
    (jet : CostaRescaledExteriorBoundaryJetCertificate Lv Lg Lh) :
    ∀ z, 1 ≤ ‖z‖ → costaRescaledExteriorClosedLimitValue
      Lv Lg jet.valueDerivative (1 / Real.pi) (by positivity)
      jet.gradientBound z = 0 := by
  have hlap := costaPhysicalHoleRescaledExteriorLimit_harmonic_of_diagonal
    hHM α hαpos hα εcap hcap sequence hε hY φ hφ
    Fv Fg Fh Lv Lg Lh hlimV hlimG hlimH
    hactualV hactualG hactualH hcompatV
  have hHarmonic := costaRescaledExteriorLimit_harmonicAt_of_laplacian
    Lv Lg Lh hcompatH jet hlap
  have hgrowth := costaPhysicalHoleRescaledExteriorLimit_value_norm_le_of_diagonal
    hHM α εcap sequence hε φ hφ Fv Lv hlimV hactualV
  have harticle := costaPhysicalHoleRescaledExteriorLimit_article_action_of_diagonal
    hHM α hαpos εcap sequence hε φ hφ Fv Lv hlimV hactualV hcompatV hequiv
  have hrobin :=
    costaPhysicalHoleRescaledExteriorBoundaryRobin_eq_of_diagonal_of_continuous_residual
      hHM α hαpos εcap sequence hε φ hφ Fv Fg Fh Lv Lg Lh
      hlimV hlimG hlimH hactualV hactualG hactualH
      hcompatV hcompatG hcompatH hRobinRadius hRobinNorm jet
  exact costaRescaledExteriorClosedLimitValue_eq_zero_of_planar_traces
    Lv Lg Lh jet.valueDerivative jet.gradientDerivative
    (3 / 2) hgrowth (1 / Real.pi) (by positivity) jet.gradientBound
    (1 / Real.pi ^ 2) (by positivity) jet.hessianBound
    hHarmonic harticle hrobin

/-- The classified exterior diagonal vanishing forces the actual rescaled
sources to tend uniformly to zero on every fixed closed annulus strictly
outside the unit circle. The estimate also applies at points whose direction
and radius vary with the sequence, which supplies the compact-annulus branch
of the contradiction argument for `prop:uniform`. -/
theorem costaPhysicalHoleRescaledValue_tendsto_zero_on_exterior_annulus_of_diagonal_zero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (φ : ℕ → ℕ)
    (Fv : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (hlimV : ∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i)))
    (hactualV : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fv i (φ n) y = costaRescaledValueFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap
        (sequence (φ n)) y)
    (hcompatV : ∀ i j (hij : i ≤ j) y,
      Lv i y = Lv j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hzero : ∀ z : CostaRescaledExteriorPoint,
      costaRescaledExteriorLimitValue Lv z = 0)
    (i : ℕ)
    (y : ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i)) :
    Tendsto (fun n => costaPhysicalHoleRescaledJacobiReadout hHM
      (sequence (φ n)).ε (sequence (φ n)).hε α (sequence (φ n)).u
        (y n).val) atTop (𝓝 0) := by
  have hzeroLocal : ∀ z : CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i), Lv i z = 0 := by
    intro z
    have hi : 1 < costaRescaledExteriorAnnulusInner i := by
      simp [costaRescaledExteriorAnnulusInner]
      positivity
    let x : CostaRescaledExteriorPoint :=
      ⟨z.1, lt_of_lt_of_le hi z.2.1⟩
    let j := costaRescaledExteriorAnnulusIndex x
    have hj := costaRescaledExteriorAnnulusIndex_bounds x
    let zj : CostaRescaledAnnulus
        (costaRescaledExteriorAnnulusInner j)
        (costaRescaledExteriorAnnulusOuter j) :=
      ⟨x.1, ⟨le_of_lt hj.1, le_of_lt hj.2⟩⟩
    have hglobal := costaRescaledExteriorLimitValue_eq_on_annulus
      Lv hcompatV x j hj
    let k := max i j
    have hik : i ≤ k := le_max_left _ _
    have hjk : j ≤ k := le_max_right _ _
    let zik := costaRescaledAnnulusInclusion
      (costaRescaledExteriorAnnulusInner_antitone hik)
      (costaRescaledExteriorAnnulusOuter_monotone hik) z
    let zjk := costaRescaledAnnulusInclusion
      (costaRescaledExteriorAnnulusInner_antitone hjk)
      (costaRescaledExteriorAnnulusOuter_monotone hjk) zj
    have hpoints : zik = zjk := by
      apply Subtype.ext
      rfl
    calc
      Lv i z = Lv k zik := hcompatV i k hik z
      _ = Lv k zjk := by rw [hpoints]
      _ = Lv j zj := (hcompatV j k hjk zj).symm
      _ = costaRescaledExteriorLimitValue Lv x := hglobal.symm
      _ = 0 := hzero x
  have hLv : Lv i = 0 := by
    ext z
    exact hzeroLocal z
  have hlimZero : Tendsto (fun n => Fv i (φ n)) atTop (𝓝 0) := by
    have hlimi := hlimV i
    rw [hLv] at hlimi
    exact hlimi
  have hnorm : Tendsto (fun n => ‖Fv i (φ n)‖) atTop (𝓝 0) := by
    have h := continuous_norm.continuousAt.tendsto.comp hlimZero
    simpa only [Function.comp_def, norm_zero] using h
  have hpoint : ∀ᶠ n in atTop,
      ‖costaPhysicalHoleRescaledJacobiReadout hHM
        (sequence (φ n)).ε (sequence (φ n)).hε α (sequence (φ n)).u
        (y n).val‖ ≤ ‖Fv i (φ n)‖ := by
    filter_upwards [hactualV i] with n hn
    change ‖costaRescaledValueFieldFamily hHM
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) α εcap
      (sequence (φ n)) (y n)‖ ≤ ‖Fv i (φ n)‖
    rw [← hn (y n)]
    exact (Fv i (φ n)).norm_coe_le_norm (y n)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero'
    (Filter.Eventually.of_forall fun n => norm_nonneg _)
    hpoint hnorm

/-! The annular classifier reaches the unit-radius boundary by radial source
transfer. -/

set_option maxHeartbeats 5000000

/-- The classified zero exterior field also forces actual rescaled source
values to vanish at moving interior points whose radii approach the unit
circle. Compare each such point with any fixed outer radius `a > 1`; the
source-level radial estimate controls the gap, and then `a` can approach one.
This still concerns values only, not the full `X` norm in `prop:uniform`. -/
theorem costaPhysicalHoleRescaledJacobiReadout_tendsto_zero_at_unit_radius_of_diagonal_zero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (φ : ℕ → ℕ)
    (Fv : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (hlimV : ∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i)))
    (hactualV : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fv i (φ n) y = costaRescaledValueFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap
        (sequence (φ n)) y)
    (hcompatV : ∀ i j (hij : i ≤ j) y,
      Lv i y = Lv j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hzero : ∀ z : CostaRescaledExteriorPoint,
      costaRescaledExteriorLimitValue Lv z = 0)
    (hεseq : Tendsto (fun n => (sequence (φ n)).ε) atTop (𝓝 0))
    (x : ℕ → ℂ)
    (hxnorm : Tendsto (fun n => ‖x n‖) atTop (𝓝 1))
    (hinside : ∀ᶠ n in atTop,
      omega + ((sequence (φ n)).ε / Real.pi) • x n ∈
        costaPhysicalHoleInteriorLift (sequence (φ n)).ε) :
    Tendsto (fun n => costaPhysicalHoleRescaledJacobiReadout hHM
      (sequence (φ n)).ε (sequence (φ n)).hε α (sequence (φ n)).u (x n))
      atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun n => ‖x n‖
  let direction : ℕ → ℂ := fun n =>
    if hr : r n = 0 then 1 else (r n)⁻¹ • x n
  have hdirectionNorm (n : ℕ) : ‖direction n‖ = 1 := by
    by_cases hrzero : r n = 0
    · simp [direction, hrzero]
    · have hrpos : 0 < r n :=
        lt_of_le_of_ne (norm_nonneg (x n)) (Ne.symm hrzero)
      calc
        ‖direction n‖ = |(r n)⁻¹| * ‖x n‖ := by
          simp [direction, hrzero, Real.norm_eq_abs]
        _ = (r n)⁻¹ * r n := by
          rw [abs_of_pos (inv_pos.mpr hrpos), show ‖x n‖ = r n by rfl]
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hrpos)
  let sourceValue : ℕ → ℝ := fun n =>
    costaPhysicalHoleRescaledJacobiReadout hHM
      (sequence (φ n)).ε (sequence (φ n)).hε α (sequence (φ n)).u (x n)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  rw [Metric.tendsto_nhds]
  intro η hη
  let a : ℝ := 1 + η * Real.pi / 4
  have ha : 1 < a := by dsimp [a]; nlinarith [hη, Real.pi_pos]
  have haPointNorm : ‖a • (1 : ℂ)‖ = a := by
    rw [norm_smul, norm_one, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < a)]
    ring
  let exteriorPoint : CostaRescaledExteriorPoint :=
    ⟨a • (1 : ℂ), by rw [haPointNorm]; exact ha⟩
  let i := costaRescaledExteriorAnnulusIndex exteriorPoint
  have hi : costaRescaledExteriorAnnulusInner i < a ∧
      a < costaRescaledExteriorAnnulusOuter i := by
    simpa [i, exteriorPoint, haPointNorm,
      abs_of_pos (by linarith : 0 < a)] using
      costaRescaledExteriorAnnulusIndex_bounds exteriorPoint
  have houterNorm (n : ℕ) : ‖a • direction n‖ = a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < a),
      hdirectionNorm, mul_one]
  let outerPoints : ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) := fun n =>
    ⟨a • direction n, by
      rw [houterNorm n]
      exact ⟨le_of_lt hi.1, le_of_lt hi.2⟩⟩
  let outerValue : ℕ → ℝ := fun n =>
    costaPhysicalHoleRescaledJacobiReadout hHM
      (sequence (φ n)).ε (sequence (φ n)).hε α (sequence (φ n)).u
      (outerPoints n).val
  have houterTendsto : Tendsto outerValue atTop (𝓝 0) := by
    simpa [outerValue] using
      (costaPhysicalHoleRescaledValue_tendsto_zero_on_exterior_annulus_of_diagonal_zero
        hHM α εcap sequence φ Fv Lv hlimV hactualV hcompatV hzero i outerPoints)
  have houterNormTendsto : Tendsto (fun n => ‖outerValue n‖) atTop (𝓝 0) := by
    have h := continuous_norm.continuousAt.tendsto.comp houterTendsto
    simpa only [Function.comp_def, norm_zero] using h
  have houterSmall : ∀ᶠ n in atTop, ‖outerValue n‖ < η / 2 :=
    houterNormTendsto.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨εrad, hεrad, hradial⟩ :=
    costaPhysicalHoleRescaledJacobiReadout_radial_close_to_outer_readout_of_interior_start
      hHM a ha
  have hεradial : ∀ᶠ n in atTop, (sequence (φ n)).ε < εrad :=
    hεseq.eventually (Iio_mem_nhds hεrad)
  have hrpos : ∀ᶠ n in atTop, 0 < r n :=
    hxnorm.eventually (Ioi_mem_nhds (by norm_num))
  have hrupper : ∀ᶠ n in atTop, r n < a :=
    hxnorm.eventually (Iio_mem_nhds ha)
  have hrlower : ∀ᶠ n in atTop, 1 - η * Real.pi / 4 < r n :=
    hxnorm.eventually (Ioi_mem_nhds (by nlinarith [hη, Real.pi_pos]))
  filter_upwards [houterSmall, hεradial, hinside, hrpos, hrupper, hrlower]
    with n houter hεradialN hstart hrposN hrupperN hrlowerN
  let d := sequence (φ n)
  let t : ℝ := d.ε * r n / Real.pi
  have ht : 0 < t := by
    dsimp [t]
    exact div_pos (mul_pos d.hε hrposN) Real.pi_pos
  have htouter : t < a * d.ε / Real.pi := by
    dsimp [t]
    rw [div_lt_div_iff_of_pos_right Real.pi_pos]
    nlinarith [mul_lt_mul_of_pos_left hrupperN d.hε]
  have hdirection (hn : 0 < r n) : direction n = (r n)⁻¹ • x n := by
    simp [direction, ne_of_gt hn]
  have hstartRay : omega + t • direction n ∈
      costaPhysicalHoleInteriorLift d.ε := by
    have hcoef : t * (r n)⁻¹ = d.ε / Real.pi := by
      dsimp [t]
      field_simp [ne_of_gt hrposN, Real.pi_ne_zero]
    rw [hdirection hrposN, smul_smul, hcoef]
    exact hstart
  have hrescaleScalar : Real.pi * t / d.ε = r n := by
    dsimp [t]
    field_simp [ne_of_gt d.hε, Real.pi_ne_zero]
  have hrescaledPoint : (Real.pi * t / d.ε) • direction n = x n := by
    rw [hrescaleScalar, hdirection hrposN, smul_smul,
      mul_inv_cancel₀ (ne_of_gt hrposN), one_smul]
  have hcoefficient : (a * d.ε / Real.pi - t) / d.ε =
      (a - r n) / Real.pi := by
    dsimp [t]
    field_simp [ne_of_gt d.hε, Real.pi_ne_zero]
  have hradialN := hradial d.ε d.hε hεradialN α d.u
    (direction n) (hdirectionNorm n) t ht htouter hstartRay
  have hvalueDifference : ‖sourceValue n - outerValue n‖ ≤
      (a - r n) / Real.pi := by
    have hraw : ‖sourceValue n - outerValue n‖ ≤
        ((a * d.ε / Real.pi - t) / d.ε) * ‖d.u‖ := by
      simpa [sourceValue, outerValue, outerPoints, hrescaledPoint] using hradialN
    calc
      ‖sourceValue n - outerValue n‖ ≤
          ((a * d.ε / Real.pi - t) / d.ε) * ‖d.u‖ := hraw
      _ = ((a - r n) / Real.pi) * ‖d.u‖ := by rw [hcoefficient]
      _ ≤ (a - r n) / Real.pi := by
        have hcoefNonneg : 0 ≤ (a - r n) / Real.pi :=
          div_nonneg (sub_nonneg.mpr hrupperN.le) Real.pi_pos.le
        calc
          ((a - r n) / Real.pi) * ‖d.u‖ ≤
              ((a - r n) / Real.pi) * 1 :=
            mul_le_mul_of_nonneg_left d.hu hcoefNonneg
          _ = (a - r n) / Real.pi := mul_one _
  have herror : (a - r n) / Real.pi < η / 2 := by
    apply (div_lt_iff₀ Real.pi_pos).2
    dsimp [a]
    nlinarith [hrlowerN]
  have htriangle : ‖sourceValue n‖ ≤
      ‖sourceValue n - outerValue n‖ + ‖outerValue n‖ := by
    calc
      ‖sourceValue n‖ = ‖(sourceValue n - outerValue n) + outerValue n‖ := by
        congr 1
        ring
      _ ≤ ‖sourceValue n - outerValue n‖ + ‖outerValue n‖ := norm_add_le _ _
  have hvalueSmall : ‖sourceValue n‖ < η := by
    have hdiffSmall : ‖sourceValue n - outerValue n‖ < η / 2 :=
      lt_of_le_of_lt hvalueDifference herror
    have hsum := add_lt_add hdiffSmall houter
    exact lt_of_le_of_lt htriangle (by linarith)
  simpa [Real.dist_eq] using hvalueSmall


/-- The classified diagonal forces uniform sequential value decay on every
bounded portion of the actual moving interior. A bounded evaluation sequence
has a radial cluster point; the physical domain geometry puts that radius at
or beyond one, and the two already proved limit cases cover the boundary and
the fixed exterior annuli. -/
theorem costaPhysicalHoleRescaledJacobiReadout_tendsto_zero_on_bounded_interior_of_diagonal_zero
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (εcap : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α εcap)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (Fv : ∀ i, ℕ → CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (Lv : ∀ i, CostaRescaledAnnulus
      (costaRescaledExteriorAnnulusInner i)
      (costaRescaledExteriorAnnulusOuter i) →ᵇ ℝ)
    (hlimV : ∀ i, Tendsto (fun n => Fv i (φ n)) atTop (𝓝 (Lv i)))
    (hactualV : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fv i (φ n) y = costaRescaledValueFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap
        (sequence (φ n)) y)
    (hcompatV : ∀ i j (hij : i ≤ j) y,
      Lv i y = Lv j (costaRescaledAnnulusInclusion
        (costaRescaledExteriorAnnulusInner_antitone hij)
        (costaRescaledExteriorAnnulusOuter_monotone hij) y))
    (hzero : ∀ z : CostaRescaledExteriorPoint,
      costaRescaledExteriorLimitValue Lv z = 0)
    (hε : Tendsto (fun n => (sequence (φ n)).ε) atTop (𝓝 0))
    (x : ℕ → ℂ) (B : ℝ) (hB : 0 < B)
    (hxBound : ∀ᶠ n in atTop, ‖x n‖ ≤ B)
    (hinside : ∀ᶠ n in atTop,
      omega + ((sequence (φ n)).ε / Real.pi) • x n ∈
        costaPhysicalHoleInteriorLift (sequence (φ n)).ε) :
    Tendsto (fun n => costaPhysicalHoleRescaledJacobiReadout hHM
      (sequence (φ n)).ε (sequence (φ n)).hε α (sequence (φ n)).u (x n))
      atTop (𝓝 0) := by
  let value : ℕ → ℝ := fun n => costaPhysicalHoleRescaledJacobiReadout hHM
    (sequence (φ n)).ε (sequence (φ n)).hε α (sequence (φ n)).u (x n)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  rw [Metric.tendsto_nhds]
  intro η hη
  by_contra hnot
  have hbad : ∃ᶠ n in atTop, η ≤ ‖value n‖ := by
    have hfreq := (Filter.not_eventually).mp hnot
    simpa [dist_eq_norm] using hfreq
  obtain ⟨badIndex, hbadMono, hbadAll⟩ :=
    Filter.extraction_of_frequently_atTop hbad
  have hboundBad : ∀ᶠ n in atTop, ‖x (badIndex n)‖ ≤ B :=
    hbadMono.tendsto_atTop.eventually hxBound
  have hinsideBad : ∀ᶠ n in atTop,
      omega + ((sequence (φ (badIndex n))).ε / Real.pi) • x (badIndex n) ∈
        costaPhysicalHoleInteriorLift (sequence (φ (badIndex n))).ε :=
    hbadMono.tendsto_atTop.eventually hinside
  have hfreqRadius : ∃ᶠ n in atTop,
      ‖x (badIndex n)‖ ∈ Set.Icc (0 : ℝ) B := by
    exact (hboundBad.mono fun n hn => ⟨norm_nonneg _, hn⟩).frequently
  obtain ⟨r₀, hr₀mem, κ, hκmono, hrκ⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) B)).tendsto_subseq' hfreqRadius
  let idx : ℕ → ℕ := fun n => badIndex (κ n)
  have hidx : StrictMono idx := hbadMono.comp hκmono
  have hidxTop : Tendsto idx atTop atTop := hidx.tendsto_atTop
  have hradiusTendsto : Tendsto (fun n => ‖x (idx n)‖) atTop (𝓝 r₀) := by
    simpa [idx, Function.comp_def] using hrκ
  have hboundIdx : ∀ᶠ n in atTop, ‖x (idx n)‖ ≤ B :=
    hκmono.tendsto_atTop.eventually hboundBad
  have hinsideIdx : ∀ᶠ n in atTop,
      omega + ((sequence (φ (idx n))).ε / Real.pi) • x (idx n) ∈
        costaPhysicalHoleInteriorLift (sequence (φ (idx n))).ε :=
    hκmono.tendsto_atTop.eventually hinsideBad
  have hεIdx : Tendsto (fun n => (sequence (φ (idx n))).ε) atTop (𝓝 0) :=
    hε.comp hidxTop
  have hradiusLower := costaPhysicalHoleInteriorLift_rescaled_radius_liminf_ge_one
    hHM B hB (fun n => (sequence (φ (idx n))).ε)
    (fun n => (sequence (φ (idx n))).hε) hεIdx
    (fun n => x (idx n)) hboundIdx hinsideIdx
  have hr₀ge : 1 ≤ r₀ := by
    by_contra h
    have hr₀lt : r₀ < 1 := lt_of_not_ge h
    let δ := (1 - r₀) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hlow := hradiusLower δ hδ
    have hhigh : ∀ᶠ n in atTop, ‖x (idx n)‖ < r₀ + δ :=
      hradiusTendsto.eventually (Iio_mem_nhds (by dsimp [δ]; linarith))
    obtain ⟨n, hnlow, hnhigh⟩ := (hlow.and hhigh).exists
    dsimp [δ] at hnlow hnhigh
    linarith
  let φidx : ℕ → ℕ := fun n => φ (idx n)
  have hφidx : StrictMono φidx := hφ.comp hidx
  have hlimVidx : ∀ i, Tendsto (fun n => Fv i (φidx n)) atTop (𝓝 (Lv i)) := by
    intro i
    simpa [φidx, Function.comp_def] using (hlimV i).comp hidxTop
  have hactualVidx : ∀ i, ∀ᶠ n in atTop, ∀ y,
      Fv i (φidx n) y = costaRescaledValueFieldFamily hHM
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) α εcap
        (sequence (φidx n)) y := by
    intro i
    simpa [φidx] using hidxTop.eventually (hactualV i)
  have hεidx : Tendsto (fun n => (sequence (φidx n)).ε) atTop (𝓝 0) := by
    simpa [φidx, Function.comp_def] using hε.comp hidxTop
  have hbadIdx : ∀ n, η ≤ ‖value (idx n)‖ := by
    intro n
    simpa [value, idx] using hbadAll (κ n)
  by_cases hunit : r₀ = 1
  · have hxnorm : Tendsto (fun n => ‖x (idx n)‖) atTop (𝓝 1) := by
      simpa [hunit] using hradiusTendsto
    have hvanish := costaPhysicalHoleRescaledJacobiReadout_tendsto_zero_at_unit_radius_of_diagonal_zero
      hHM α εcap sequence φidx Fv Lv hlimVidx hactualVidx hcompatV hzero
      hεidx (fun n => x (idx n)) hxnorm hinsideIdx
    have hnormVanish : Tendsto (fun n => ‖value (idx n)‖) atTop (𝓝 0) := by
      simpa [value, φidx, Function.comp_def, Real.norm_eq_abs] using
        (continuous_norm.continuousAt.tendsto.comp hvanish)
    have hsmall : ∀ᶠ n in atTop, ‖value (idx n)‖ < η :=
      hnormVanish.eventually (Iio_mem_nhds hη)
    obtain ⟨n, hsmallN, hbadN⟩ :=
      (hsmall.and (Filter.Eventually.of_forall hbadIdx)).exists
    exact (not_le_of_gt hsmallN) hbadN
  · have hr₀gt : 1 < r₀ := lt_of_le_of_ne hr₀ge (Ne.symm hunit)
    have hr₀nonneg : 0 ≤ r₀ := hr₀mem.1
    have hzNorm : ‖(r₀ : ℂ)‖ = r₀ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr₀nonneg]
    let z : CostaRescaledExteriorPoint :=
      ⟨(r₀ : ℂ), by rw [hzNorm]; exact hr₀gt⟩
    let i := costaRescaledExteriorAnnulusIndex z
    have hi : costaRescaledExteriorAnnulusInner i < r₀ ∧
        r₀ < costaRescaledExteriorAnnulusOuter i := by
      simpa [i, z, Complex.norm_real, Real.norm_of_nonneg hr₀nonneg,
        abs_of_nonneg hr₀nonneg] using
        costaRescaledExteriorAnnulusIndex_bounds z
    have hinner : ∀ᶠ n in atTop,
        costaRescaledExteriorAnnulusInner i < ‖x (idx n)‖ :=
      hradiusTendsto.eventually (Ioi_mem_nhds hi.1)
    have houter : ∀ᶠ n in atTop,
        ‖x (idx n)‖ < costaRescaledExteriorAnnulusOuter i :=
      hradiusTendsto.eventually (Iio_mem_nhds hi.2)
    have hbracket : ∀ᶠ n in atTop,
        costaRescaledExteriorAnnulusInner i ≤ ‖x (idx n)‖ ∧
          ‖x (idx n)‖ ≤ costaRescaledExteriorAnnulusOuter i := by
      filter_upwards [hinner, houter] with n hnlo hnhi
      exact ⟨hnlo.le, hnhi.le⟩
    let zAnn : CostaRescaledAnnulus
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) :=
      ⟨(r₀ : ℂ), by rw [hzNorm]; exact ⟨hi.1.le, hi.2.le⟩⟩
    let annulusPoints : ℕ → CostaRescaledAnnulus
        (costaRescaledExteriorAnnulusInner i)
        (costaRescaledExteriorAnnulusOuter i) := fun n =>
      if hn : costaRescaledExteriorAnnulusInner i ≤ ‖x (idx n)‖ ∧
          ‖x (idx n)‖ ≤ costaRescaledExteriorAnnulusOuter i then
        ⟨x (idx n), hn⟩
      else zAnn
    have hpointEq : ∀ᶠ n in atTop, (annulusPoints n).val = x (idx n) := by
      filter_upwards [hbracket] with n hn
      simp [annulusPoints, hn]
    have hannulus := costaPhysicalHoleRescaledValue_tendsto_zero_on_exterior_annulus_of_diagonal_zero
      hHM α εcap sequence φidx Fv Lv hlimVidx hactualVidx hcompatV hzero i annulusPoints
    have hvalueEq : (fun n => costaPhysicalHoleRescaledJacobiReadout hHM
        (sequence (φidx n)).ε (sequence (φidx n)).hε α
        (sequence (φidx n)).u (annulusPoints n).val) =ᶠ[atTop]
        (fun n => value (idx n)) := by
      filter_upwards [hpointEq] with n hn
      simp [value, hn, φidx]
    have hvanish : Tendsto (fun n => value (idx n)) atTop (𝓝 0) := by
      simpa [value, φidx, Function.comp_def] using hannulus.congr' hvalueEq
    have hnormVanish : Tendsto (fun n => ‖value (idx n)‖) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs, Function.comp_def] using
        continuous_norm.continuousAt.tendsto.comp hvanish
    have hsmall : ∀ᶠ n in atTop, ‖value (idx n)‖ < η :=
      hnormVanish.eventually (Iio_mem_nhds hη)
    obtain ⟨n, hsmallN, hbadN⟩ :=
      (hsmall.and (Filter.Eventually.of_forall hbadIdx)).exists
    exact (not_le_of_gt hsmallN) hbadN

end SteklovLean.Costa

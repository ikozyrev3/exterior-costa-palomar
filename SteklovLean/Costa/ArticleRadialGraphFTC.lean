module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import SteklovLean.Costa.IndexAreaIntegral

@[expose] public section

/-! Radial FTC and moving-boundary calculations for a periodic radial graph.
The physical-hole vector field and the global Green formula are treated in other files. -/

noncomputable section
namespace SteklovLean.Costa

open MeasureTheory Filter
open scoped Topology

/-- Affine parameterization of an interval integral by the compact unit
interval. This identity is useful when the two endpoints vary independently
with an angular parameter. -/
theorem costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
    (a b : ℝ) (F : ℝ → ℝ) :
    (b - a) * (∫ s : unitInterval, F (a + s.1 * (b - a))) =
      ∫ r in a..b, F r := by
  have hunit : (∫ s : unitInterval, F (a + s.1 * (b - a))) =
      ∫ s in (0 : ℝ)..1, F (a + s * (b - a)) := by
    rw [unitInterval.volume_def]
    calc
      (∫ s : Set.Icc (0 : ℝ) 1, F (a + s.1 * (b - a))) =
          ∫ s in Set.Icc (0 : ℝ) 1, F (a + s * (b - a)) := by
            exact integral_subtype_comap (α := ℝ) (G := ℝ) (μ := volume)
              (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
              (fun s : ℝ => F (a + s * (b - a)))
      _ = ∫ s in (0 : ℝ)..1, F (a + s * (b - a)) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          ← integral_Icc_eq_integral_Ioc]
  rw [hunit]
  simpa [smul_eq_mul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm,
    mul_comm] using
    (intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := (1 : ℝ))
      (c := b - a) (d := a) F)


/-- Leibniz' rule for an integral on the annulus between two moving radial
graphs. The field and its derivative are required only on the interpolating
annulus, so no extension through the inner hole is assumed. -/
theorem costaArticle_radialGraph_movingAnnulusIntegral_hasDerivAt
    (ρ R σ S : ℝ → ℝ) (B : ℝ × ℝ → ℝ)
    (DB : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    (hρ : ∀ t, HasDerivAt ρ (R t) t)
    (hσ : ∀ t, HasDerivAt σ (S t) t)
    (hRcont : Continuous R) (hScont : Continuous S)
    (hB : ∀ t (s : unitInterval),
      HasFDerivAt B
        (DB (t, ρ t + s.1 * (σ t - ρ t)))
        (t, ρ t + s.1 * (σ t - ρ t)))
    (hBcont : Continuous (fun p : ℝ × unitInterval =>
      B (p.1, ρ p.1 + p.2.1 * (σ p.1 - ρ p.1))))
    (hDBcont : Continuous (fun p : ℝ × unitInterval =>
      DB (p.1, ρ p.1 + p.2.1 * (σ p.1 - ρ p.1))))
    (θ : ℝ) :
    HasDerivAt
      (fun t => (σ t - ρ t) *
        (∫ s : unitInterval,
          B (t, ρ t + s.1 * (σ t - ρ t))))
      (S θ * B (θ, σ θ) - R θ * B (θ, ρ θ) +
        (σ θ - ρ θ) *
          (∫ s : unitInterval,
            DB (θ, ρ θ + s.1 * (σ θ - ρ θ)) (1, 0))) θ := by
  let point : ℝ × unitInterval → ℝ := fun p =>
    ρ p.1 + p.2.1 * (σ p.1 - ρ p.1)
  let velocity : ℝ × unitInterval → ℝ := fun p =>
    R p.1 + p.2.1 * (S p.1 - R p.1)
  let field : ℝ × unitInterval → ℝ := fun p => B (p.1, point p)
  let angular : ℝ × unitInterval → ℝ := fun p =>
    DB (p.1, point p) (1, 0)
  let movedDerivative : ℝ × unitInterval → ℝ := fun p =>
    DB (p.1, point p) (1, velocity p)
  let delta : ℝ → ℝ := fun t => σ t - ρ t
  let J : ℝ → ℝ := fun t => ∫ s : unitInterval, field (t, s)
  let H : ℝ → ℝ := fun t => delta t * J t
  have hρcont : Continuous ρ :=
    continuous_iff_continuousAt.mpr fun t => (hρ t).continuousAt
  have hσcont : Continuous σ :=
    continuous_iff_continuousAt.mpr fun t => (hσ t).continuousAt
  have hvelocity : Continuous velocity := by
    dsimp [velocity]
    exact (hRcont.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).mul
        ((hScont.sub hRcont).comp continuous_fst))
  have hfield : Continuous field := by
    dsimp [field]
    simpa only [point] using hBcont
  have hangular : Continuous angular := by
    dsimp [angular]
    exact hDBcont.clm_apply continuous_const
  have hmovedDerivative : Continuous movedDerivative := by
    dsimp [movedDerivative]
    exact hDBcont.clm_apply (continuous_const.prodMk hvelocity)
  have hdeltaCont : Continuous delta := hσcont.sub hρcont
  have hdelta' (t : ℝ) : HasDerivAt delta (S t - R t) t := by
    dsimp [delta]
    exact (hσ t).sub (hρ t)
  have hJderiv (t : ℝ) : HasDerivAt J
      (∫ s : unitInterval, movedDerivative (t, s)) t := by
    apply indexArea_hasDerivAt_integral
      (μ := (volume : Measure unitInterval))
      (fun t s => field (t, s)) (fun t s => movedDerivative (t, s))
    · exact hfield
    · exact hmovedDerivative
    · intro u s
      have hdelta := hdelta' u
      have hradial : HasDerivAt
          (fun x : ℝ => ρ x + s.1 * (σ x - ρ x))
          (R u + s.1 * (S u - R u)) u := by
        have hs := ((hσ u).sub (hρ u)).const_mul s.1
        change HasDerivAt (ρ + fun x => s.1 * (σ x - ρ x))
          (R u + s.1 * (S u - R u)) u
        exact (hρ u).add hs
      have hcurve : HasDerivAt
          (fun x : ℝ => (x, ρ x + s.1 * (σ x - ρ x)))
          (1, R u + s.1 * (S u - R u)) u :=
        HasDerivAtFilter.prodMk (hasDerivAt_id u) hradial
      have hcomp := (hB u s).comp_hasDerivAt u hcurve
      convert hcomp using 1 <;> rfl
  have hraw : HasDerivAt H
      ((S θ - R θ) * J θ + delta θ *
        (∫ s : unitInterval, movedDerivative (θ, s))) θ := by
    change HasDerivAt (fun t => delta t * J t) _ θ
    exact (hdelta' θ).mul (hJderiv θ)
  let radialSpeed : ℝ := S θ - R θ
  let radialWidth : ℝ := σ θ - ρ θ
  let Kprime : unitInterval → ℝ := fun s =>
    radialSpeed * B (θ, ρ θ + s.1 * radialWidth) +
      (R θ + s.1 * radialSpeed) *
        DB (θ, ρ θ + s.1 * radialWidth) (0, radialWidth)
  have hBθcont : Continuous (fun s : unitInterval =>
      B (θ, ρ θ + s.1 * radialWidth)) := by
    change Continuous (fun s : unitInterval => B (θ, point (θ, s)))
    exact hBcont.comp (continuous_const.prodMk continuous_id)
  have hDBθcont : Continuous (fun s : unitInterval =>
      DB (θ, ρ θ + s.1 * radialWidth)) := by
    change Continuous (fun s : unitInterval => DB (θ, point (θ, s)))
    exact hDBcont.comp (continuous_const.prodMk continuous_id)
  have hKprimeCont : Continuous Kprime := by
    dsimp [Kprime]
    exact (continuous_const.mul hBθcont).add
      ((continuous_const.add
        (continuous_subtype_val.mul continuous_const)).mul
          (hDBθcont.clm_apply continuous_const))
  let KprimeReal : ℝ → ℝ := fun s =>
    radialSpeed * B (θ, ρ θ + s * radialWidth) +
      (R θ + s * radialSpeed) *
        DB (θ, ρ θ + s * radialWidth) (0, radialWidth)
  have hKprimeOn : ContinuousOn KprimeReal (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e : Set.Icc (0 : ℝ) 1 → unitInterval := fun s => ⟨s.1, s.2⟩
    have he : Continuous e := by
      change Continuous (fun s : Set.Icc (0 : ℝ) 1 => (s : unitInterval))
      exact continuous_id
    change Continuous (fun s : Set.Icc (0 : ℝ) 1 => Kprime (e s))
    simpa [KprimeReal, Kprime, e, Function.comp_def, radialWidth, radialSpeed]
      using hKprimeCont.comp he
  have hKprimeInt : IntervalIntegrable KprimeReal volume 0 1 :=
    hKprimeOn.intervalIntegrable_of_Icc (by norm_num)
  have hKderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ =>
        (R θ + x * radialSpeed) * B (θ, ρ θ + x * radialWidth))
        (KprimeReal s) s := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs
    let si : unitInterval := ⟨s, hs'⟩
    have hcurve : HasDerivAt
        (fun x : ℝ => (θ, ρ θ + x * radialWidth)) (0, radialWidth) s := by
      exact HasDerivAtFilter.prodMk (hasDerivAt_const s θ)
        (by
          change HasDerivAt ((fun _ : ℝ => ρ θ) + fun x => x * radialWidth)
            radialWidth s
          simpa only [zero_add] using
            (hasDerivAt_const s (ρ θ)).add
              (hasDerivAt_mul_const (c := radialWidth) (x := s)))
    have hcomp := (hB θ si).comp_hasDerivAt s hcurve
    have hBline : HasDerivAt (fun x : ℝ => B (θ, ρ θ + x * radialWidth))
        (DB (θ, ρ θ + s * radialWidth) (0, radialWidth)) s := by
      convert hcomp using 1 <;> rfl
    have hscale : HasDerivAt (fun x : ℝ => R θ + x * radialSpeed)
        radialSpeed s := by
      change HasDerivAt ((fun _ : ℝ => R θ) + fun x => x * radialSpeed)
        radialSpeed s
      simpa only [zero_add] using
        (hasDerivAt_const s (R θ)).add
          (hasDerivAt_mul_const (c := radialSpeed) (x := s))
    have hprod := hscale.mul hBline
    change HasDerivAt
      ((fun x : ℝ => R θ + x * radialSpeed) *
        fun x => B (θ, ρ θ + x * radialWidth)) _ s
    exact hprod
  have hKFTC : (∫ s : unitInterval, Kprime s) =
      S θ * B (θ, σ θ) - R θ * B (θ, ρ θ) := by
    have hFTC : (∫ s in (0 : ℝ)..1, KprimeReal s) =
        (R θ + 1 * radialSpeed) * B (θ, ρ θ + 1 * radialWidth) -
          (R θ + 0 * radialSpeed) * B (θ, ρ θ + 0 * radialWidth) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hKderiv hKprimeInt
    have hconvert := costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
      (0 : ℝ) 1 KprimeReal
    calc
      (∫ s : unitInterval, Kprime s) = ∫ s : unitInterval, KprimeReal s.1 := by
        apply integral_congr_ae
        filter_upwards [] with s
        rfl
      _ = ∫ s in (0 : ℝ)..1, KprimeReal s := by
        simpa using hconvert
      _ = _ := by
        rw [hFTC]
        dsimp [radialSpeed, radialWidth]
        ring_nf
  have hBint : Integrable (fun s : unitInterval => field (θ, s)) volume :=
    (hfield.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hDBint : Integrable (fun s : unitInterval => angular (θ, s)) volume :=
    (hangular.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hMovedInt : Integrable
      (fun s : unitInterval => movedDerivative (θ, s)) volume :=
    (hmovedDerivative.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hKint : Integrable Kprime volume :=
    hKprimeCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (s : unitInterval) :
      (S θ - R θ) * B (θ, ρ θ + s.1 * (σ θ - ρ θ)) +
          (σ θ - ρ θ) *
            DB (θ, ρ θ + s.1 * (σ θ - ρ θ))
              (1, R θ + s.1 * (S θ - R θ)) =
        (σ θ - ρ θ) *
            DB (θ, ρ θ + s.1 * (σ θ - ρ θ)) (1, 0) + Kprime s := by
    let q := DB (θ, ρ θ + s.1 * (σ θ - ρ θ))
    have hvec : ((1 : ℝ), R θ + s.1 * (S θ - R θ)) =
        ((1 : ℝ), 0) + (R θ + s.1 * (S θ - R θ)) • ((0 : ℝ), 1) := by
      ext <;> simp
    have hlin : q (1, R θ + s.1 * (S θ - R θ)) =
        q (1, 0) + (R θ + s.1 * (S θ - R θ)) * q (0, 1) := by
      rw [hvec, map_add, map_smul]
      simp only [smul_eq_mul]
    have hrad : q (0, σ θ - ρ θ) =
        (σ θ - ρ θ) * q (0, 1) := by
      have hv : ((0 : ℝ), σ θ - ρ θ) =
          (σ θ - ρ θ) • ((0 : ℝ), 1) := by
        ext <;> simp
      rw [hv, map_smul]
      simp only [smul_eq_mul]
    dsimp [Kprime, radialSpeed, radialWidth]
    rw [hlin, hrad]
    dsimp [q]
    ring_nf
  have hcombine :
      (S θ - R θ) * J θ +
          (σ θ - ρ θ) *
            (∫ s : unitInterval, movedDerivative (θ, s)) =
        (σ θ - ρ θ) * (∫ s : unitInterval, angular (θ, s)) +
          (∫ s : unitInterval, Kprime s) := by
    calc
      _ = (∫ s : unitInterval, (S θ - R θ) * field (θ, s)) +
            ∫ s : unitInterval,
              (σ θ - ρ θ) * movedDerivative (θ, s) := by
        dsimp [J]
        rw [integral_const_mul, integral_const_mul]
      _ = ∫ s : unitInterval,
            ((S θ - R θ) * field (θ, s) +
              (σ θ - ρ θ) * movedDerivative (θ, s)) := by
        rw [← integral_add (hBint.const_mul _) (hMovedInt.const_mul _)]
      _ = ∫ s : unitInterval,
            ((σ θ - ρ θ) * angular (θ, s) + Kprime s) := by
        apply integral_congr_ae
        filter_upwards [] with s
        exact hpoint s
      _ = _ := by
        rw [integral_add (hDBint.const_mul _) hKint, integral_const_mul]
  have hfinal : (S θ - R θ) * J θ + delta θ *
      (∫ s : unitInterval, movedDerivative (θ, s)) =
      S θ * B (θ, σ θ) - R θ * B (θ, ρ θ) +
        (σ θ - ρ θ) * (∫ s : unitInterval,
          DB (θ, ρ θ + s.1 * (σ θ - ρ θ)) (1, 0)) := by
    calc
      _ = (σ θ - ρ θ) * (∫ s : unitInterval, angular (θ, s)) +
            (∫ s : unitInterval, Kprime s) := hcombine
      _ = _ := by
        rw [hKFTC]
        dsimp [angular, point]
        ring_nf
  exact hraw.congr_deriv hfinal

/-- Angular FTC on a radial annulus over an arbitrary angular sector. The two
sector-side fluxes remain explicit; adjacent sectors can later be glued by
their shared radial traces. No periodicity or field data inside the hole is
assumed. -/
theorem costaArticle_radialGraph_movingAnnulusAngularFluxFTC
    (a b : ℝ) (ρ R σ S : ℝ → ℝ)
    (B : ℝ × ℝ → ℝ)
    (DB : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    (hρ : ∀ t, HasDerivAt ρ (R t) t)
    (hσ : ∀ t, HasDerivAt σ (S t) t)
    (hRcont : Continuous R) (hScont : Continuous S)
    (hB : ∀ t (s : unitInterval),
      HasFDerivAt B
        (DB (t, ρ t + s.1 * (σ t - ρ t)))
        (t, ρ t + s.1 * (σ t - ρ t)))
    (hBcont : Continuous (fun p : ℝ × unitInterval =>
      B (p.1, ρ p.1 + p.2.1 * (σ p.1 - ρ p.1))))
    (hDBcont : Continuous (fun p : ℝ × unitInterval =>
      DB (p.1, ρ p.1 + p.2.1 * (σ p.1 - ρ p.1)))) :
    (∫ t in a..b, (σ t - ρ t) *
      (∫ s : unitInterval,
        DB (t, ρ t + s.1 * (σ t - ρ t)) (1, 0))) =
      (∫ r in ρ b..σ b, B (b, r)) -
      (∫ r in ρ a..σ a, B (a, r)) -
      ∫ t in a..b, (S t * B (t, σ t) - R t * B (t, ρ t)) := by
  let H : ℝ → ℝ := fun t => (σ t - ρ t) *
    (∫ s : unitInterval, B (t, ρ t + s.1 * (σ t - ρ t)))
  let A : ℝ → ℝ := fun t => S t * B (t, σ t) - R t * B (t, ρ t)
  let C : ℝ → ℝ := fun t => (σ t - ρ t) *
    (∫ s : unitInterval,
      DB (t, ρ t + s.1 * (σ t - ρ t)) (1, 0))
  have hρcont : Continuous ρ :=
    continuous_iff_continuousAt.mpr fun t => (hρ t).continuousAt
  have hσcont : Continuous σ :=
    continuous_iff_continuousAt.mpr fun t => (hσ t).continuousAt
  have hAcont : Continuous A := by
    have hρB : Continuous (fun t : ℝ => B (t, ρ t)) := by
      let s₀ : unitInterval := ⟨0, by norm_num⟩
      have hc := hBcont.comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => s₀))
      convert hc using 1
      ext t
      simp [s₀]
    have hσB : Continuous (fun t : ℝ => B (t, σ t)) := by
      let s₁ : unitInterval := ⟨1, by norm_num⟩
      have hc := hBcont.comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => s₁))
      convert hc using 1
      ext t
      simp [s₁]
    change Continuous (fun t => S t * B (t, σ t) - R t * B (t, ρ t))
    exact (hScont.mul hσB).sub (hRcont.mul hρB)
  have hDBangularCont : Continuous (fun p : ℝ × unitInterval =>
      DB (p.1, ρ p.1 + p.2.1 * (σ p.1 - ρ p.1)) (1, 0)) := by
    exact hDBcont.clm_apply
      (continuous_const : Continuous fun _ : ℝ × unitInterval =>
        ((1 : ℝ), (0 : ℝ)))
  have hangularInnerCont : Continuous (fun t : ℝ =>
      ∫ s : unitInterval,
        DB (t, ρ t + s.1 * (σ t - ρ t)) (1, 0)) := by
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous
        (μ := (volume : Measure unitInterval))
        (f := fun t s =>
          DB (t, ρ t + s.1 * (σ t - ρ t)) (1, 0))
        hDBangularCont isCompact_univ)
  have hCcont : Continuous C := by
    change Continuous (fun t => (σ t - ρ t) *
      (∫ s : unitInterval,
        DB (t, ρ t + s.1 * (σ t - ρ t)) (1, 0)))
    exact (hσcont.sub hρcont).mul hangularInnerCont
  have hAint : IntervalIntegrable A volume a b := hAcont.intervalIntegrable a b
  have hCint : IntervalIntegrable C volume a b := hCcont.intervalIntegrable a b
  have hderiv (t : ℝ) : HasDerivAt H (A t + C t) t := by
    simpa only [H, A, C] using
      costaArticle_radialGraph_movingAnnulusIntegral_hasDerivAt
        ρ R σ S B DB hρ hσ hRcont hScont hB hBcont hDBcont t
  have hFTC : (∫ t in a..b, A t + C t) = H b - H a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv t) (hAint.add hCint)
  rw [intervalIntegral.integral_add hAint hCint] at hFTC
  have hsector : (∫ t in a..b, C t) = H b - H a - ∫ t in a..b, A t := by
    linarith
  have hHb : H b = ∫ r in ρ b..σ b, B (b, r) := by
    dsimp [H]
    exact costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
      (ρ b) (σ b) (fun r => B (b, r))
  have hHa : H a = ∫ r in ρ a..σ a, B (a, r) := by
    dsimp [H]
    exact costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
      (ρ a) (σ a) (fun r => B (a, r))
  rw [hHb, hHa] at hsector
  exact hsector


/-- Radial FTC on just the interval between two radii, expressed on the
compact unit-interval carrier. Differentiability and continuity are required
only along that interval. -/
theorem costaArticle_annulusRadialFTC_unitInterval
    (a b : ℝ) (F F' : ℝ → ℝ)
    (hF : ∀ s : unitInterval,
      HasDerivAt F (F' (a + s.1 * (b - a))) (a + s.1 * (b - a)))
    (hFcont : Continuous (fun s : unitInterval => F (a + s.1 * (b - a))))
    (hF'cont : Continuous (fun s : unitInterval => F' (a + s.1 * (b - a)))) :
    (b - a) * (∫ s : unitInterval,
      F (a + s.1 * (b - a)) +
        (a + s.1 * (b - a)) * F' (a + s.1 * (b - a))) =
      b * F b - a * F a := by
  let δ : ℝ := b - a
  let K : ℝ → ℝ := (fun x => a + x * δ) * (fun x => F (a + x * δ))
  let K' : ℝ → ℝ := fun x =>
    δ * F (a + x * δ) + (a + x * δ) * (F' (a + x * δ) * δ)
  have hKderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt K (K' x) x := by
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx
    let sx : unitInterval := ⟨x, hx'⟩
    have hline : HasDerivAt (fun y : ℝ => a + y * δ) δ x := by
      change HasDerivAt ((fun _ : ℝ => a) + fun y => y * δ) δ x
      simpa only [zero_add] using
        (hasDerivAt_const x a).add (hasDerivAt_mul_const (c := δ) (x := x))
    have hcomp : HasDerivAt (fun y : ℝ => F (a + y * δ))
        (F' (a + x * δ) * δ) x := by
      convert (hF sx).comp x hline using 1 <;> rfl
    have hprod := hline.mul hcomp
    change HasDerivAt K (K' x) x
    dsimp [K, K']
    exact hprod
  have hK'cont : ContinuousOn K' (Set.Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e : Set.Icc (0 : ℝ) 1 → unitInterval := fun x => ⟨x.1, x.2⟩
    have he : Continuous e := by
      change Continuous (fun x : Set.Icc (0 : ℝ) 1 => (x : unitInterval))
      exact continuous_id
    have hFreal : Continuous (fun x : Set.Icc (0 : ℝ) 1 => F (a + x.1 * δ)) := by
      have hc := hFcont.comp he
      convert hc using 1
      ext x
      rfl
    have hF'real : Continuous (fun x : Set.Icc (0 : ℝ) 1 => F' (a + x.1 * δ)) := by
      have hc := hF'cont.comp he
      convert hc using 1
      ext x
      rfl
    change Continuous (fun x : Set.Icc (0 : ℝ) 1 => K' x.1)
    dsimp [K']
    exact continuous_const.mul hFreal |>.add
      ((continuous_const.add (continuous_subtype_val.mul continuous_const)).mul
        (hF'real.mul continuous_const))
  have hK'int : IntervalIntegrable K' volume 0 1 :=
    hK'cont.intervalIntegrable_of_Icc (by norm_num)
  have hFTC : (∫ x in (0 : ℝ)..1, K' x) = K 1 - K 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hKderiv hK'int
  have hunit : (∫ s : unitInterval, K' s.1) = b * F b - a * F a := by
    calc
      (∫ s : unitInterval, K' s.1) = ∫ x in (0 : ℝ)..1, K' x := by
        simpa using
          (costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
            (0 : ℝ) 1 K')
      _ = K 1 - K 0 := hFTC
      _ = b * F b - a * F a := by
        dsimp [K, δ]
        rw [show a + 1 * (b - a) = b by ring,
          show a + 0 * (b - a) = a by ring]
  have hscale : (∫ s : unitInterval, K' s.1) =
      (b - a) * (∫ s : unitInterval,
        F (a + s.1 * (b - a)) +
          (a + s.1 * (b - a)) * F' (a + s.1 * (b - a))) := by
    rw [show (fun s : unitInterval => K' s.1) = fun s =>
      (b - a) * (F (a + s.1 * (b - a)) +
        (a + s.1 * (b - a)) * F' (a + s.1 * (b - a))) from by
          funext s
          dsimp [K', δ]
          ring_nf]
    rw [integral_const_mul]
  rw [hscale] at hunit
  exact hunit

/-- Direct polar divergence identity on an angular sector of an annulus between
two radial graphs. When `0 ≤ ρ ≤ σ`, the radial interval is the physical
annulus. The two side fluxes remain explicit so neighboring sectors can be
glued. All field regularity is confined to the annulus. -/
theorem costaArticle_radialGraph_annulusDivergenceBoundaryFlux_direct
    (a b : ℝ) (ρ R σ S : ℝ → ℝ)
    (P DP B : ℝ × ℝ → ℝ)
    (DB : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    (_hρnonneg : ∀ t, 0 ≤ ρ t) (_hρleσ : ∀ t, ρ t ≤ σ t)
    (hρ : ∀ t, HasDerivAt ρ (R t) t)
    (hσ : ∀ t, HasDerivAt σ (S t) t)
    (hRcont : Continuous R) (hScont : Continuous S)
    (hP : ∀ t (s : unitInterval),
      HasDerivAt (fun r => P (t, r))
        (DP (t, ρ t + s.1 * (σ t - ρ t)))
        (ρ t + s.1 * (σ t - ρ t)))
    (hPcont : Continuous (fun p : ℝ × unitInterval =>
      P (p.1, ρ p.1 + p.2.1 * (σ p.1 - ρ p.1))))
    (hDPcont : Continuous (fun p : ℝ × unitInterval =>
      DP (p.1, ρ p.1 + p.2.1 * (σ p.1 - ρ p.1))))
    (hB : ∀ t (s : unitInterval),
      HasFDerivAt B
        (DB (t, ρ t + s.1 * (σ t - ρ t)))
        (t, ρ t + s.1 * (σ t - ρ t)))
    (hBcont : Continuous (fun p : ℝ × unitInterval =>
      B (p.1, ρ p.1 + p.2.1 * (σ p.1 - ρ p.1))))
    (hDBcont : Continuous (fun p : ℝ × unitInterval =>
      DB (p.1, ρ p.1 + p.2.1 * (σ p.1 - ρ p.1)))) :
    (∫ t in a..b,
      ∫ r in ρ t..σ t,
        P (t, r) + r * DP (t, r) + DB (t, r) (1, 0)) =
      (∫ t in a..b,
        (σ t * P (t, σ t) - S t * B (t, σ t)) -
          (ρ t * P (t, ρ t) - R t * B (t, ρ t))) +
        ((∫ r in ρ b..σ b, B (b, r)) -
          ∫ r in ρ a..σ a, B (a, r)) := by
  let radius : ℝ × unitInterval → ℝ := fun p =>
    ρ p.1 + p.2.1 * (σ p.1 - ρ p.1)
  let radialDensity : ℝ × unitInterval → ℝ := fun p =>
    P (p.1, radius p) + radius p * DP (p.1, radius p)
  let angularDensity : ℝ × unitInterval → ℝ := fun p =>
    DB (p.1, radius p) (1, 0)
  let Q : ℝ → ℝ := fun t => (σ t - ρ t) *
    (∫ s : unitInterval, radialDensity (t, s) + angularDensity (t, s))
  let D : ℝ → ℝ := fun t => (σ t - ρ t) *
    (∫ s : unitInterval, radialDensity (t, s))
  let C : ℝ → ℝ := fun t => (σ t - ρ t) *
    (∫ s : unitInterval, angularDensity (t, s))
  let A : ℝ → ℝ := fun t => σ t * P (t, σ t) - ρ t * P (t, ρ t)
  let J : ℝ → ℝ := fun t => S t * B (t, σ t) - R t * B (t, ρ t)
  let Hside : ℝ :=
    (∫ r in ρ b..σ b, B (b, r)) - ∫ r in ρ a..σ a, B (a, r)
  have hρcont : Continuous ρ :=
    continuous_iff_continuousAt.mpr fun t => (hρ t).continuousAt
  have hσcont : Continuous σ :=
    continuous_iff_continuousAt.mpr fun t => (hσ t).continuousAt
  have hρrange : Continuous radius := by
    dsimp [radius]
    exact (hρcont.comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).mul
        ((hσcont.sub hρcont).comp continuous_fst))
  have hradialDensityCont : Continuous radialDensity := by
    dsimp [radialDensity]
    exact hPcont.add (hρrange.mul hDPcont)
  have hDBangularCont : Continuous angularDensity := by
    dsimp [angularDensity]
    exact hDBcont.clm_apply
      (continuous_const : Continuous fun _ : ℝ × unitInterval =>
        ((1 : ℝ), (0 : ℝ)))
  have hradialInnerCont : Continuous (fun t : ℝ =>
      ∫ s : unitInterval, radialDensity (t, s)) := by
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous
        (μ := (volume : Measure unitInterval))
        (f := fun t s => radialDensity (t, s))
        hradialDensityCont isCompact_univ)
  have hangularInnerCont : Continuous (fun t : ℝ =>
      ∫ s : unitInterval, angularDensity (t, s)) := by
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous
        (μ := (volume : Measure unitInterval))
        (f := fun t s => angularDensity (t, s))
        hDBangularCont isCompact_univ)
  have hbulkInnerCont : Continuous (fun t : ℝ =>
      ∫ s : unitInterval, radialDensity (t, s) + angularDensity (t, s)) := by
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous
        (μ := (volume : Measure unitInterval))
        (f := fun t s => radialDensity (t, s) + angularDensity (t, s))
        (hradialDensityCont.add hDBangularCont) isCompact_univ)
  have hδcont : Continuous (fun t : ℝ => σ t - ρ t) := hσcont.sub hρcont
  have hQcont : Continuous Q := by
    change Continuous (fun t => (σ t - ρ t) *
      (∫ s : unitInterval, radialDensity (t, s) + angularDensity (t, s)))
    exact hδcont.mul hbulkInnerCont
  have hDcont : Continuous D := by
    change Continuous (fun t => (σ t - ρ t) *
      (∫ s : unitInterval, radialDensity (t, s)))
    exact hδcont.mul hradialInnerCont
  have hCcont : Continuous C := by
    change Continuous (fun t => (σ t - ρ t) *
      (∫ s : unitInterval, angularDensity (t, s)))
    exact hδcont.mul hangularInnerCont
  let s₀ : unitInterval := ⟨0, by norm_num⟩
  let s₁ : unitInterval := ⟨1, by norm_num⟩
  have hPinnerCont : Continuous (fun t : ℝ => P (t, ρ t)) := by
    have hc := hPcont.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => s₀))
    convert hc using 1
    ext t
    simp [s₀]
  have hPouterCont : Continuous (fun t : ℝ => P (t, σ t)) := by
    have hc := hPcont.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => s₁))
    convert hc using 1
    ext t
    simp [s₁]
  have hBinnerCont : Continuous (fun t : ℝ => B (t, ρ t)) := by
    have hc := hBcont.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => s₀))
    convert hc using 1
    ext t
    simp [s₀]
  have hBouterCont : Continuous (fun t : ℝ => B (t, σ t)) := by
    have hc := hBcont.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => s₁))
    convert hc using 1
    ext t
    simp [s₁]
  have hAcont : Continuous A := by
    change Continuous (fun t => σ t * P (t, σ t) - ρ t * P (t, ρ t))
    exact (hσcont.mul hPouterCont).sub (hρcont.mul hPinnerCont)
  have hJcont : Continuous J := by
    change Continuous (fun t => S t * B (t, σ t) - R t * B (t, ρ t))
    exact (hScont.mul hBouterCont).sub (hRcont.mul hBinnerCont)
  have hAint : IntervalIntegrable A volume a b := hAcont.intervalIntegrable a b
  have hJint : IntervalIntegrable J volume a b := hJcont.intervalIntegrable a b
  have hQint : IntervalIntegrable Q volume a b := hQcont.intervalIntegrable a b
  have hDint : IntervalIntegrable D volume a b := hDcont.intervalIntegrable a b
  have hCint : IntervalIntegrable C volume a b := hCcont.intervalIntegrable a b
  have hradialSectionInt (t : ℝ) :
      Integrable (fun s : unitInterval => radialDensity (t, s)) volume :=
    (hradialDensityCont.comp (continuous_const.prodMk continuous_id))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hangularSectionInt (t : ℝ) :
      Integrable (fun s : unitInterval => angularDensity (t, s)) volume :=
    (hDBangularCont.comp (continuous_const.prodMk continuous_id))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hradialFTC (t : ℝ) :
      (σ t - ρ t) * (∫ s : unitInterval, radialDensity (t, s)) = A t := by
    have hFcont : Continuous (fun s : unitInterval =>
        P (t, ρ t + s.1 * (σ t - ρ t))) := by
      have hc := hPcont.comp
        ((continuous_const : Continuous fun _ : unitInterval => t).prodMk continuous_id)
      convert hc using 1
      ext s
      rfl
    have hF'cont : Continuous (fun s : unitInterval =>
        DP (t, ρ t + s.1 * (σ t - ρ t))) := by
      have hc := hDPcont.comp
        ((continuous_const : Continuous fun _ : unitInterval => t).prodMk continuous_id)
      convert hc using 1
      ext s
      rfl
    have hFTC := costaArticle_annulusRadialFTC_unitInterval
      (ρ t) (σ t) (fun r => P (t, r)) (fun r => DP (t, r))
      (by intro s; exact hP t s) hFcont hF'cont
    simpa only [radialDensity, radius, A] using hFTC
  have hpoint (t : ℝ) : Q t = D t + C t := by
    change (σ t - ρ t) *
        (∫ s : unitInterval,
          radialDensity (t, s) + angularDensity (t, s)) = _
    rw [integral_add (hradialSectionInt t) (hangularSectionInt t)]
    rw [mul_add]
  have hcancel : (∫ t in a..b, C t) =
      Hside - (∫ t in a..b, J t) := by
    simpa only [C, J, Hside] using
      costaArticle_radialGraph_movingAnnulusAngularFluxFTC
        a b ρ R σ S B DB hρ hσ hRcont hScont hB hBcont hDBcont
  calc
    (∫ t in a..b,
        ∫ r in ρ t..σ t,
          P (t, r) + r * DP (t, r) + DB (t, r) (1, 0)) =
        ∫ t in a..b, Q t := by
      apply intervalIntegral.integral_congr
      intro t ht
      change (∫ r in ρ t..σ t,
          P (t, r) + r * DP (t, r) + DB (t, r) (1, 0)) =
        (σ t - ρ t) * (∫ s : unitInterval,
          P (t, ρ t + s.1 * (σ t - ρ t)) +
            (ρ t + s.1 * (σ t - ρ t)) *
              DP (t, ρ t + s.1 * (σ t - ρ t)) +
            DB (t, ρ t + s.1 * (σ t - ρ t)) (1, 0))
      exact (costaArticle_unitInterval_affineIntegral_eq_intervalIntegral
        (ρ t) (σ t) (fun r => P (t, r) + r * DP (t, r) + DB (t, r) (1, 0))).symm
    _ =
        ∫ t in a..b, D t + C t := by
      apply intervalIntegral.integral_congr
      intro t ht
      change Q t = D t + C t
      exact hpoint t
    _ = (∫ t in a..b, A t) +
        ∫ t in a..b, C t := by
      rw [intervalIntegral.integral_add hDint hCint]
      apply congrArg₂ (· + ·)
      · apply intervalIntegral.integral_congr
        intro t ht
        exact hradialFTC t
      · rfl
    _ = (∫ t in a..b, A t) -
        (∫ t in a..b, J t) + Hside := by
      rw [hcancel]
      ring_nf
    _ = (∫ t in a..b, A t - J t) + Hside := by
      rw [intervalIntegral.integral_sub hAint hJint]
    _ = (∫ t in a..b,
          (σ t * P (t, σ t) - S t * B (t, σ t)) -
            (ρ t * P (t, ρ t) - R t * B (t, ρ t))) + Hside := by
      apply congrArg₂ (· + ·)
      · apply intervalIntegral.integral_congr
        intro t ht
        dsimp [A, J]
        ring
      · rfl


end SteklovLean.Costa

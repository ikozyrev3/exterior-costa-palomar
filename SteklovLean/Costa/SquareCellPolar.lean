module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import SteklovLean.Costa.TorusHaarFundamentalCell

@[expose] public section

/-! Exact polar geometry of the centered square fundamental cell. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory

/-- The maximum coordinate direction of a unit polar ray. -/
def costaSquarePolarMax (θ : ℝ) : ℝ := max |Real.cos θ| |Real.sin θ|

/-- Radial distance from the origin to the boundary of `[-1/2,1/2]^2`. -/
def costaSquarePolarRadius (θ : ℝ) : ℝ := 1 / (2 * costaSquarePolarMax θ)

theorem costaSquarePolarMax_ge_half (θ : ℝ) :
    (1 / 2 : ℝ) ≤ costaSquarePolarMax θ := by
  let M := costaSquarePolarMax θ
  have hMnonneg : 0 ≤ M := by
    dsimp [M, costaSquarePolarMax]
    exact le_trans (abs_nonneg _) (le_max_left _ _)
  have hcos : |Real.cos θ| ≤ M := by
    dsimp [M, costaSquarePolarMax]
    exact le_max_left _ _
  have hsin : |Real.sin θ| ≤ M := by
    dsimp [M, costaSquarePolarMax]
    exact le_max_right _ _
  have hcosSq : (Real.cos θ)^2 ≤ M^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hMnonneg).2 hcos
  have hsinSq : (Real.sin θ)^2 ≤ M^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hMnonneg).2 hsin
  have htrig : (Real.cos θ)^2 + (Real.sin θ)^2 = 1 :=
    Real.cos_sq_add_sin_sq θ
  have hsq : (1 / 2 : ℝ)^2 ≤ M^2 := by nlinarith
  exact (sq_le_sq₀ (by norm_num) hMnonneg).mp hsq

theorem costaSquarePolarMax_le_one (θ : ℝ) :
    costaSquarePolarMax θ ≤ 1 := by
  exact max_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)


theorem costaSquarePolarRadius_lower (θ : ℝ) :
    (1 / 2 : ℝ) ≤ costaSquarePolarRadius θ := by
  unfold costaSquarePolarRadius
  have hM := costaSquarePolarMax_le_one θ
  have hden : 0 < 2 * costaSquarePolarMax θ :=
    mul_pos (by norm_num) (by linarith [costaSquarePolarMax_ge_half θ])
  rw [le_div_iff₀ hden]
  nlinarith


/-- Coordinatewise membership in the centered square is exactly the radial
bound determined by its four sides. No smoothness at the square's corners is
asserted here. -/
theorem costaSquarePolar_coordinate_bound_iff (r θ : ℝ) (hr : 0 ≤ r) :
    |r * Real.cos θ| ≤ 1 / 2 ∧ |r * Real.sin θ| ≤ 1 / 2 ↔
      r ≤ costaSquarePolarRadius θ := by
  let M := costaSquarePolarMax θ
  have hM : 0 < M := by
    dsimp [M]
    linarith [costaSquarePolarMax_ge_half θ]
  have hcos : |Real.cos θ| ≤ M := by
    dsimp [M, costaSquarePolarMax]
    exact le_max_left _ _
  have hsin : |Real.sin θ| ≤ M := by
    dsimp [M, costaSquarePolarMax]
    exact le_max_right _ _
  have hmul : r * M = max (r * |Real.cos θ|) (r * |Real.sin θ|) := by
    dsimp [M, costaSquarePolarMax]
    rcases le_total |Real.cos θ| |Real.sin θ| with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hr)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hr)]
  have hcosAbs : |r * Real.cos θ| = r * |Real.cos θ| := by
    rw [abs_mul, abs_of_nonneg hr]
  have hsinAbs : |r * Real.sin θ| = r * |Real.sin θ| := by
    rw [abs_mul, abs_of_nonneg hr]
  have hpair :
      (|r * Real.cos θ| ≤ 1 / 2 ∧ |r * Real.sin θ| ≤ 1 / 2) ↔
        r * M ≤ 1 / 2 := by
    rw [hcosAbs, hsinAbs]
    constructor
    · intro h
      rw [hmul]
      exact max_le_iff.mpr h
    · intro h
      rw [hmul] at h
      exact max_le_iff.mp h
  have hrad : r ≤ 1 / (2 * M) ↔ r * M ≤ 1 / 2 := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hM)]
    constructor <;> intro h <;> nlinarith
  rw [hpair]
  change r * M ≤ 1 / 2 ↔ r ≤ 1 / (2 * M)
  exact hrad.symm

theorem costaSquarePolarCoord_mem_iff (r θ : ℝ) (hr : 0 < r) :
    ((Complex.polarCoord.symm (r, θ)).re ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
      (Complex.polarCoord.symm (r, θ)).im ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ↔
      r ≤ costaSquarePolarRadius θ := by
  have hre : (Complex.polarCoord.symm (r, θ)).re = r * Real.cos θ := by
    rw [Complex.polarCoord_symm_apply]
    simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
    rw [Complex.polarCoord_symm_apply]
    simp [Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  rw [hre, him]
  have hr0 : 0 ≤ r := le_of_lt hr
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    apply (costaSquarePolar_coordinate_bound_iff r θ hr0).1
    exact ⟨abs_le.mpr ⟨h₁, h₂⟩, abs_le.mpr ⟨h₃, h₄⟩⟩
  · intro h
    obtain ⟨h₁, h₂⟩ :=
      (costaSquarePolar_coordinate_bound_iff r θ hr0).2 h
    exact ⟨abs_le.mp h₁, abs_le.mp h₂⟩

/-- The part of polar-coordinate space representing a measurable planar set. -/
def costaPolarPreimage (S : Set ℂ) : Set (ℝ × ℝ) :=
  {p | p ∈ Complex.polarCoord.target ∧ Complex.polarCoord.symm p ∈ S}

theorem costaPolarPreimage_measurable (S : Set ℂ) (hS : MeasurableSet S) :
    MeasurableSet (costaPolarPreimage S) := by
  have hc : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    have hformula : Continuous (fun p : ℝ × ℝ =>
        p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I)) := by fun_prop
    simpa only [Complex.polarCoord_symm_apply] using hformula
  exact Complex.polarCoord.open_target.measurableSet.inter
    (hS.preimage hc.measurable)

/-- Exact polar change of variables on any measurable planar region. The target
is the polar chart's actual image, so no choice of a boundary representative
or geometric approximation is involved. -/
theorem costa_integral_on_set_eq_polar (S : Set ℂ) (hS : MeasurableSet S)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    (∫ z in S, f z) =
      ∫ p in costaPolarPreimage S, p.1 • f (Complex.polarCoord.symm p) := by
  let g : ℂ → E := S.indicator f
  have hchange := Complex.integral_comp_polarCoord_symm g
  have hTarget : MeasurableSet Complex.polarCoord.target :=
    Complex.polarCoord.open_target.measurableSet
  have hRegion := costaPolarPreimage_measurable S hS
  have hfun :
      (fun p : ℝ × ℝ => Complex.polarCoord.target.indicator
        (fun q => q.1 • g (Complex.polarCoord.symm q)) p) =
      fun p => (costaPolarPreimage S).indicator
        (fun q => q.1 • f (Complex.polarCoord.symm q)) p := by
    funext p
    by_cases ht : p ∈ Complex.polarCoord.target
    · have ht' : p.1 ∈ Set.Ioi (0 : ℝ) ∧
          p.2 ∈ Set.Ioo (-Real.pi) Real.pi := by
        simpa only [Complex.polarCoord_target, Set.mem_prod] using ht
      by_cases hs : Complex.polarCoord.symm p ∈ S
      · have hr : p ∈ costaPolarPreimage S := ⟨ht, hs⟩
        simp only [Set.indicator_of_mem ht, Set.indicator_of_mem hr,
          g, Set.indicator_of_mem hs]
      · have hr : p ∉ costaPolarPreimage S := fun hp => hs hp.2
        simp only [Set.indicator_of_mem ht, g, Set.indicator_of_notMem hs,
          Set.indicator_of_notMem hr, smul_zero]
    · have ht' : ¬ (p.1 ∈ Set.Ioi (0 : ℝ) ∧
          p.2 ∈ Set.Ioo (-Real.pi) Real.pi) := by
        simpa only [Complex.polarCoord_target, Set.mem_prod] using ht
      have hr : p ∉ costaPolarPreimage S := fun hp => ht hp.1
      simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem hr]
  calc
    _ = ∫ z, g z := (MeasureTheory.integral_indicator hS).symm
    _ = ∫ p in Complex.polarCoord.target,
          p.1 • g (Complex.polarCoord.symm p) := hchange.symm
    _ = ∫ p, Complex.polarCoord.target.indicator
          (fun q => q.1 • g (Complex.polarCoord.symm q)) p := by
      exact (MeasureTheory.integral_indicator hTarget).symm
    _ = ∫ p, (costaPolarPreimage S).indicator
          (fun q => q.1 • f (Complex.polarCoord.symm q)) p := by rw [hfun]
    _ = _ := MeasureTheory.integral_indicator hRegion


/-- Translating the cell `[0,1]^2` by the actual Costa saddle `omega` gives
the centered half-open square used for saddle polar coordinates. -/
theorem costa_add_omega_preimage_unitCell :
    (fun z : ℂ => z + omega) ⁻¹' costaPlaneFundamentalCell 0 =
      costaPlaneFundamentalCell (-(1 / 2 : ℝ)) := by
  ext z
  rw [Set.mem_preimage, costaPlaneFundamentalCell_mem, costaPlaneFundamentalCell_mem]
  simp [omega, Complex.add_re, Complex.add_im, Set.mem_Ioc]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The normalized torus Haar integral in polar coordinates centered at the
actual Costa saddle. -/
theorem costaTorusHaar_integral_eq_saddleCell
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : CostaParameterTorus → F) :
    (∫ q, f q ∂costaTorusHaarProbability) =
      ∫ z in costaPlaneFundamentalCell (-(1 / 2 : ℝ)),
        f (costaTorusProjection (z + omega)) := by
  have hp := MeasureTheory.measurePreserving_add_right (volume : Measure ℂ) omega
  have hshift := hp.setIntegral_preimage_emb (measurableEmbedding_addRight omega)
    (fun z : ℂ => f (costaTorusProjection z)) (costaPlaneFundamentalCell 0)
  rw [costa_add_omega_preimage_unitCell] at hshift
  calc
    _ = ∫ z in costaPlaneFundamentalCell 0, f (costaTorusProjection z) :=
      costaTorusHaar_integral_fundamentalCell f 0
    _ = ∫ z in costaPlaneFundamentalCell (-(1 / 2 : ℝ)),
          f (costaTorusProjection (z + omega)) := hshift.symm


/-- The exact part of the saddle-centered fundamental cell lying over a
measurable torus set. -/
def costaSaddleCenteredTorusRegion (D : Set CostaParameterTorus) : Set ℂ :=
  costaPlaneFundamentalCell (-(1 / 2 : ℝ)) ∩
    (fun z : ℂ => costaTorusProjection (z + omega)) ⁻¹' D

theorem costaSaddleCenteredTorusRegion_measurable (D : Set CostaParameterTorus)
    (hD : MeasurableSet D) : MeasurableSet (costaSaddleCenteredTorusRegion D) := by
  have hproj : Continuous costaTorusProjection := QuotientAddGroup.continuous_mk
  have htranslate : Continuous (fun z : ℂ => z + omega) := by fun_prop
  exact (costaPlaneFundamentalCell_measurable _).inter
    (hD.preimage (hproj.comp htranslate).measurable)

/-- Exact polar-coordinate formula for a Haar integral restricted to any
measurable torus region. In particular, taking `D` to be the Costa physical
hole domain gives its true complement integral in the saddle-centered cell. -/
theorem costaTorusHaar_setIntegral_eq_saddlePolar
    (D : Set CostaParameterTorus) (hD : MeasurableSet D)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : CostaParameterTorus → F) :
    (∫ q in D, f q ∂costaTorusHaarProbability) =
      ∫ p in costaPolarPreimage (costaSaddleCenteredTorusRegion D),
        p.1 • f (costaTorusProjection (Complex.polarCoord.symm p + omega)) := by
  let C : Set ℂ := costaPlaneFundamentalCell (-(1 / 2 : ℝ))
  let S : Set ℂ := costaSaddleCenteredTorusRegion D
  let φ : ℂ → CostaParameterTorus := fun z => costaTorusProjection (z + omega)
  have hC : MeasurableSet C := costaPlaneFundamentalCell_measurable _
  have hS : MeasurableSet S := costaSaddleCenteredTorusRegion_measurable D hD
  have hfun : S.indicator (fun z => f (φ z)) =
      C.indicator (fun z => D.indicator f (φ z)) := by
    classical
    funext z
    by_cases hc : z ∈ C
    · by_cases hd : φ z ∈ D
      · have hs : z ∈ S := by
          change z ∈ C ∧ φ z ∈ D
          exact ⟨hc, hd⟩
        rw [Set.indicator_of_mem hs, Set.indicator_of_mem hc,
          Set.indicator_of_mem hd]
      · have hs : z ∉ S := by
          change ¬ (z ∈ C ∧ φ z ∈ D)
          exact fun h => hd h.2
        rw [Set.indicator_of_notMem hs, Set.indicator_of_mem hc,
          Set.indicator_of_notMem hd]
    · have hs : z ∉ S := by
        change ¬ (z ∈ C ∧ φ z ∈ D)
        exact fun h => hc h.1
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hc]
  calc
    _ = ∫ q, D.indicator f q ∂costaTorusHaarProbability :=
      (MeasureTheory.integral_indicator hD).symm
    _ = ∫ z in C, D.indicator f (φ z) := by
      simpa only [C, φ] using costaTorusHaar_integral_eq_saddleCell (D.indicator f)
    _ = ∫ z, C.indicator (fun z => D.indicator f (φ z)) z :=
      (MeasureTheory.integral_indicator hC).symm
    _ = ∫ z, S.indicator (fun z => f (φ z)) z := by rw [← hfun]
    _ = ∫ z in S, f (φ z) := MeasureTheory.integral_indicator hS
    _ = _ := costa_integral_on_set_eq_polar S hS (fun z => f (φ z))

/-- Exact radial description of the centered half-open square cell. The two
strict inequalities record its excluded left and lower sides. -/
theorem costaSquarePolarFundamentalCell_mem_iff (r θ : ℝ) (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (r, θ) ∈ costaPolarPreimage (costaPlaneFundamentalCell (-(1 / 2 : ℝ))) ↔
      r ≤ costaSquarePolarRadius θ ∧
        -(1 / 2 : ℝ) < r * Real.cos θ ∧ -(1 / 2 : ℝ) < r * Real.sin θ := by
  have htarget : (r, θ) ∈ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact ⟨hr, hθ⟩
  have hre : (Complex.polarCoord.symm (r, θ)).re = r * Real.cos θ := by
    rw [Complex.polarCoord_symm_apply]
    simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : (Complex.polarCoord.symm (r, θ)).im = r * Real.sin θ := by
    rw [Complex.polarCoord_symm_apply]
    simp [Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  change ((r, θ) ∈ Complex.polarCoord.target ∧
    Complex.polarCoord.symm (r, θ) ∈ costaPlaneFundamentalCell (-(1 / 2 : ℝ))) ↔ _
  simp only [htarget, true_and, costaPlaneFundamentalCell_mem]
  rw [hre, him]
  simp only [Set.mem_Ioc]
  norm_num
  have hclosed := costaSquarePolarCoord_mem_iff r θ hr
  have hclosed' :
      ((Complex.polarCoord.symm (r, θ)).re ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
        (Complex.polarCoord.symm (r, θ)).im ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ↔
        r ≤ costaSquarePolarRadius θ := by
    simpa only [hre, him] using hclosed
  constructor
  · rintro ⟨⟨hlo₁, hhi₁⟩, ⟨hlo₂, hhi₂⟩⟩
    refine ⟨hclosed'.mp ?_, hlo₁, hlo₂⟩
    exact ⟨⟨le_of_lt hlo₁, hhi₁⟩, ⟨le_of_lt hlo₂, hhi₂⟩⟩
  · rintro ⟨hrad, hlo₁, hlo₂⟩
    have hbounds := hclosed'.mpr hrad
    exact ⟨⟨hlo₁, hbounds.1.2⟩, ⟨hlo₂, hbounds.2.2⟩⟩

/-- Pointwise description of the exact saddle-centered polar region over a
measurable torus set: the square's radial cap, its half-open side conditions,
and membership of the projected point in the chosen torus region. -/
theorem costaSaddleCenteredTorusRegion_polar_mem_iff
    (D : Set CostaParameterTorus) (r θ : ℝ) (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (r, θ) ∈ costaPolarPreimage (costaSaddleCenteredTorusRegion D) ↔
      r ≤ costaSquarePolarRadius θ ∧
        -(1 / 2 : ℝ) < r * Real.cos θ ∧
        -(1 / 2 : ℝ) < r * Real.sin θ ∧
        costaTorusProjection (Complex.polarCoord.symm (r, θ) + omega) ∈ D := by
  have htarget : (r, θ) ∈ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact ⟨hr, hθ⟩
  change ((r, θ) ∈ Complex.polarCoord.target ∧
    (Complex.polarCoord.symm (r, θ) ∈ costaPlaneFundamentalCell (-(1 / 2 : ℝ)) ∧
      costaTorusProjection (Complex.polarCoord.symm (r, θ) + omega) ∈ D)) ↔ _
  simp only [htarget, true_and]
  constructor
  · rintro ⟨hcell, hD⟩
    have hpolar : (r, θ) ∈
        costaPolarPreimage (costaPlaneFundamentalCell (-(1 / 2 : ℝ))) :=
      ⟨htarget, hcell⟩
    obtain ⟨hrad, hlo₁, hlo₂⟩ :=
      (costaSquarePolarFundamentalCell_mem_iff r θ hr hθ).mp hpolar
    exact ⟨hrad, hlo₁, hlo₂, hD⟩
  · rintro ⟨hrad, hlo₁, hlo₂, hD⟩
    have hpolar : (r, θ) ∈
        costaPolarPreimage (costaPlaneFundamentalCell (-(1 / 2 : ℝ))) :=
      (costaSquarePolarFundamentalCell_mem_iff r θ hr hθ).mpr
        ⟨hrad, hlo₁, hlo₂⟩
    exact ⟨hpolar.2, hD⟩

end SteklovLean.Costa



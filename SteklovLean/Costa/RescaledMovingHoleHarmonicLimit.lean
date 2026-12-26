module

public import SteklovLean.Costa.RescaledMovingHoleEquicontinuity
public import SteklovLean.Costa.RescaledMovingHoleResidual

@[expose] public section

/-! The annular C² blow-up limit is harmonic when the actual weighted
Jacobi residual tends to zero. -/
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 120000
namespace SteklovLean.Costa

open Filter Topology
open InnerProductSpace
open scoped NNReal BoundedContinuousFunction Laplacian

/-- A synchronized annular limit of the actual moving-hole sources is
harmonic on the open annulus if the weighted Jacobi residual vanishes and
the annulus lies in every moving source domain. The `Y`-norm hypothesis is
the actual weighted target norm; the moving-domain inclusion is explicit. -/
theorem costaPhysicalHoleRescaledLimit_harmonic_on_open_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (ha : 1 < a) (hab : a ≤ b) (α : ℝ≥0) (ε₀ : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α ε₀)
    (Bv : CostaRescaledHessianDatum hHM α ε₀ →
      CostaRescaledAnnulus a b →ᵇ ℝ)
    (Bg : CostaRescaledHessianDatum hHM α ε₀ →
      CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
    (Bh : CostaRescaledHessianDatum hHM α ε₀ →
      CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM)
    (hBv : ∀ d y, Bv d y = costaRescaledValueFieldFamily hHM a b α ε₀ d y)
    (hBg : ∀ d y, Bg d y = costaRescaledGradientFieldFamily hHM a b α ε₀ d y)
    (hBh : ∀ d y, Bh d y = costaRescaledHessianFieldFamily hHM a b α ε₀ d y)
    (limitV : CostaRescaledAnnulus a b →ᵇ ℝ)
    (limitG : CostaRescaledAnnulus a b →ᵇ CostaRescaledGradientCLM)
    (limitH : CostaRescaledAnnulus a b →ᵇ CostaRescaledHessianCLM)
    (hlimV : Tendsto (fun n => Bv (sequence n)) atTop (𝓝 limitV))
    (hlimG : Tendsto (fun n => Bg (sequence n)) atTop (𝓝 limitG))
    (hlimH : Tendsto (fun n => Bh (sequence n)) atTop (𝓝 limitH))
    (hmoving : ∀ n x, a ≤ ‖x‖ → ‖x‖ ≤ b →
      omega + ((sequence n).ε / Real.pi) • x ∈
        costaPhysicalHoleInteriorLift (sequence n).ε)
    (hε : Tendsto (fun n => (sequence n).ε) atTop (𝓝 0))
    (hερ : ∀ n, (sequence n).ε < costaWeightedSourceValueHolderRadius hHM)
    (hα : α ≤ 1)
    (hY : Tendsto (fun n => ‖costaWeightedHoleJacobi hHM
      (sequence n).ε (sequence n).hε (hερ n) α hα ((sequence n).u)‖)
      atTop (𝓝 0)) :
    ∀ x : ℂ, a < ‖x‖ → ‖x‖ < b →
      Δ (fun z : ℂ => if hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b then
        limitV ⟨z, hz⟩ else 0) x = 0 := by
  let s : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}
  have hs : IsOpen s := by
    dsimp [s]
    exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hvalueUniform : TendstoUniformly
      (fun n => Bv (sequence n)) limitV atTop :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly).mp hlimV
  have hgradientUniform : TendstoUniformly
      (fun n => Bg (sequence n)) limitG atTop :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly).mp hlimG
  have hessianUniform : TendstoUniformly
      (fun n => Bh (sequence n)) limitH atTop :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly).mp hlimH
  have hvalueDeriv := costaPhysicalHoleRescaledValue_limit_has_gradient_on_open_annulus
    hHM a b ha hab α ε₀ sequence Bv Bg hBv hBg limitV limitG hlimV hlimG hmoving
  have hgradientDeriv := costaPhysicalHoleRescaledGradient_limit_has_hessian_on_open_annulus
    hHM a b ha hab α ε₀ sequence Bg Bh hBg hBh limitG limitH hlimG hlimH hmoving
  let f : ℂ → ℝ := fun z =>
    if hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b then limitV ⟨z, hz⟩ else 0
  let g : ℂ → CostaRescaledGradientCLM := fun z =>
    if hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b then limitG ⟨z, hz⟩ else 0
  let H : ℂ → CostaRescaledHessianCLM := fun z =>
    if hz : a ≤ ‖z‖ ∧ ‖z‖ ≤ b then limitH ⟨z, hz⟩ else 0
  let trace : CostaRescaledHessianCLM → ℝ := fun T =>
    T 1 1 + T Complex.I Complex.I
  have htraceContinuous : Continuous trace := by
    dsimp [trace]
    fun_prop
  let ε : ℕ → ℝ := fun n => (sequence n).ε
  have hεpositive (n : ℕ) : 0 < ε n := (sequence n).hε
  have hεscale (n : ℕ) : ε n < costaArticleScaleRadius hHM :=
    (sequence n).hεscale
  let u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hεpositive n) α :=
    fun n => (sequence n).u
  intro x hxa hxb
  have hx : x ∈ s := ⟨hxa, hxb⟩
  have hxann : a ≤ ‖x‖ ∧ ‖x‖ ≤ b := ⟨le_of_lt hxa, le_of_lt hxb⟩
  let y : CostaRescaledAnnulus a b := ⟨x, hxann⟩
  have hfg : HasFDerivAt f (g x) x := by
    have h := hvalueDeriv x hxa hxb
    simpa [f, g, hxann] using h
  have hgf : HasFDerivAt g (H x) x := by
    have h := hgradientDeriv x hxa hxb
    simpa [g, H, hxann] using h
  have hgradEq : fderiv ℝ f =ᶠ[𝓝 x] g := by
    filter_upwards [hs.mem_nhds hx] with z hz
    have h := hvalueDeriv z hz.1 hz.2
    simpa [g, f] using h.fderiv
  have hsecond : HasFDerivAt (fderiv ℝ f) (H x) x :=
    hgf.congr_of_eventuallyEq hgradEq
  have hsecondValue : fderiv ℝ (fderiv ℝ f) x = H x := hsecond.fderiv
  have hlimitLaplacian : Δ f x = trace (H x) := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hsecondValue]
  have hHpoint : Tendsto (fun n => Bh (sequence n) y) atTop
      (𝓝 (limitH y)) := hessianUniform.tendsto_at y
  have hlapPoint : Tendsto (fun n => trace (Bh (sequence n) y)) atTop
      (𝓝 (trace (limitH y))) :=
    htraceContinuous.continuousAt.tendsto.comp hHpoint
  let fn : ℕ → ℂ → ℝ := fun n =>
    costaPhysicalHoleRescaledJacobiReadout hHM (sequence n).ε
      (sequence n).hε α (sequence n).u
  have hlapn (n : ℕ) : Δ (fn n) x = trace (Bh (sequence n) y) := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hBh (sequence n) y]
    simp [trace, costaRescaledHessianFieldFamily, costaRescaledHessianField, y, fn]
  have hlap : Tendsto (fun n => Δ (fn n) x) atTop
      (𝓝 (trace (limitH y))) := by
    have heq : (fun n => Δ (fn n) x) = fun n => trace (Bh (sequence n) y) :=
      funext hlapn
    rw [heq]
    exact hlapPoint
  have hvalue : Tendsto (fun n => fn n x) atTop (𝓝 (f x)) := by
    have heq : (fun n => fn n x) = fun n => Bv (sequence n) y := by
      funext n
      symm
      simpa [fn, costaRescaledValueFieldFamily] using hBv (sequence n) y
    rw [heq]
    simpa [f, y, hxann] using hvalueUniform.tendsto_at y
  have hc : Tendsto (fun n => ε n / Real.pi) atTop (𝓝 0) := by
    simpa using hε.div_const Real.pi
  have hcSq : Tendsto (fun n => (ε n / Real.pi) ^ 2) atTop (𝓝 0) := by
    simpa using hc.pow 2
  have hz : Tendsto (fun n => omega + (ε n / Real.pi) • x) atTop (𝓝 omega) := by
    have hcont : Continuous (fun r : ℝ => omega + r • x) := by fun_prop
    simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp hc
  have hpotential : Tendsto
      (fun n => costaCompactifiedPotentialCover
        (omega + (ε n / Real.pi) • x)) atTop
      (𝓝 (costaCompactifiedPotentialCover omega)) :=
    (contDiffAt_costaCompactifiedPotentialCover omega).continuousAt.tendsto.comp hz
  have hsmall : Tendsto (fun n => (ε n / Real.pi) ^ 2 *
      costaCompactifiedPotentialCover (omega + (ε n / Real.pi) • x) * fn n x)
      atTop (𝓝 0) := by
    have h := (hcSq.mul hpotential).mul hvalue
    simpa [fn, ε, mul_assoc] using h
  let q : ∀ n, CostaPhysicalHoleCarrier (ε n) := fun n =>
    costaPhysicalHoleInteriorReading (ε n) ⟨
      omega + (ε n / Real.pi) • x, by
        simpa [ε] using hmoving n x hxann.1 hxann.2⟩
  have hresidual := costaPhysicalHoleScaledJacobiResidual_tendsto_zero
    hHM ε hεpositive hεscale hερ α hα u q (by simpa [u, ε] using hY)
  have hidentity (n : ℕ) : Δ (fn n) x + (ε n / Real.pi) ^ 2 *
      costaCompactifiedPotentialCover (omega + (ε n / Real.pi) • x) * fn n x =
      costaPhysicalHoleScaledJacobiResidual hHM (ε n) (hεpositive n) α
        (u n) (q n) := by
    have hinside := hmoving n x hxann.1 hxann.2
    simpa [fn, ε, u, q] using
      costaPhysicalHoleRescaledJacobiReadout_identity_with_residual
        hHM (ε n) (hεpositive n) α (u n) x hinside
  have hsum : Tendsto (fun n => Δ (fn n) x + (ε n / Real.pi) ^ 2 *
      costaCompactifiedPotentialCover (omega + (ε n / Real.pi) • x) * fn n x)
      atTop (𝓝 (trace (limitH y))) := by
    simpa using hlap.add hsmall
  have heqResidual :
      (fun n => Δ (fn n) x + (ε n / Real.pi) ^ 2 *
        costaCompactifiedPotentialCover (omega + (ε n / Real.pi) • x) * fn n x) =
        fun n => costaPhysicalHoleScaledJacobiResidual hHM (ε n)
          (hεpositive n) α (u n) (q n) := funext hidentity
  rw [heqResidual] at hsum
  have htraceZero : trace (limitH y) = 0 :=
    tendsto_nhds_unique hsum hresidual
  calc
    Δ f x = trace (H x) := hlimitLaplacian
    _ = trace (limitH y) := by simp [H, hxann, y]
    _ = 0 := htraceZero

end SteklovLean.Costa

module

public import SteklovLean.Costa.EndGraphRescaling

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set RealInnerProductSpace Filter
open scoped RealInnerProductSpace ContDiff

/-- A positive homothety preserves the dipole expansion with its exact new
logarithmic, constant, dipole and remainder coefficients. -/
theorem HasPlanarDipoleExpansion.unscale {f : CostaEndPlane → ℝ} {μ ζ ε : ℝ}
    (hε : 0 < ε) (h : HasPlanarDipoleExpansion f μ ζ) :
    HasPlanarDipoleExpansion (costaUnscaledEndProfile ε f) (μ / ε)
      ((μ * Real.log ε + ζ) / ε) := by
  obtain ⟨R,C,c,hR,hC,hexp⟩ := h
  refine ⟨R / ε, C / ε ^ 3, (ε ^ 2)⁻¹ • c, by positivity, by positivity, ?_⟩
  intro x hx
  have hxnorm : 0 < ‖x‖ := lt_of_lt_of_le (by positivity : 0 < R / ε) hx
  have hxne : ‖x‖ ≠ 0 := ne_of_gt hxnorm
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hlarge : R ≤ ‖ε • x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    exact (div_le_iff₀ hε).mp hx |>.trans_eq (mul_comm _ _)
  have hbound := hexp (ε • x) hlarge
  have hnorm : ‖ε • x‖ = ε * ‖x‖ := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hε]
  rw [hnorm, Real.log_mul hεne hxne, real_inner_smul_right] at hbound
  have heq : costaUnscaledEndProfile ε f x -
      ((μ / ε) * Real.log ‖x‖ + (μ * Real.log ε + ζ) / ε +
        inner ℝ ((ε ^ 2)⁻¹ • c) x / ‖x‖ ^ 2) =
      ε⁻¹ * (f (ε • x) - (μ * (Real.log ε + Real.log ‖x‖) + ζ +
        ε * inner ℝ c x / (ε * ‖x‖) ^ 2)) := by
    rw [real_inner_smul_left]
    simp only [costaUnscaledEndProfile]
    field_simp
    ring
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hε)]
  calc
    ε⁻¹ * |f (ε • x) - (μ * (Real.log ε + Real.log ‖x‖) + ζ +
        ε * inner ℝ c x / (ε * ‖x‖) ^ 2)| ≤ ε⁻¹ * (C / (ε * ‖x‖) ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (le_of_lt (inv_pos.mpr hε))
    _ = C / ε ^ 3 / ‖x‖ ^ 2 := by field_simp

/-- Smoothness of a tail is preserved by the same coordinate homothety. -/
theorem costaUnscaledEndProfile_contDiffOn (ε R : ℝ) (hε : 0 < ε)
    (f : CostaEndPlane → ℝ) (hf : ContDiffOn ℝ ∞ f {x | R < ‖x‖}) :
    ContDiffOn ℝ ∞ (costaUnscaledEndProfile ε f) {x | R / ε < ‖x‖} := by
  have hmap : MapsTo (fun x : CostaEndPlane => ε • x)
      {x | R / ε < ‖x‖} {x | R < ‖x‖} := by
    intro x hx
    change R < ‖ε • x‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    exact ((div_lt_iff₀ hε).mp hx).trans_eq (mul_comm _ _)
  have hs : ContDiff ℝ ∞ (fun x : CostaEndPlane => ε • x) := by fun_prop
  exact contDiffOn_const.mul (hf.comp hs.contDiffOn hmap)

/-- On a smooth tail the transformed graph has exactly the original
horizontal derivative evaluated at the scaled point. -/
theorem costaUnscaledEndProfile_fderiv (ε : ℝ) (hε : 0 < ε)
    (f : CostaEndPlane → ℝ) (x : CostaEndPlane)
    (hf : DifferentiableAt ℝ f (ε • x)) :
    fderiv ℝ (costaUnscaledEndProfile ε f) x = fderiv ℝ f (ε • x) := by
  have hi : HasFDerivAt (fun y : CostaEndPlane => ε • y)
      (ε • (ContinuousLinearMap.id ℝ CostaEndPlane)) x :=
    (hasFDerivAt_id x).const_smul ε
  have hd := (hf.hasFDerivAt.comp x hi).const_mul ε⁻¹
  have heq : ε⁻¹ • ((fderiv ℝ f (ε • x)).comp (ε • ContinuousLinearMap.id ℝ CostaEndPlane)) =
      fderiv ℝ f (ε • x) := by
    ext v
    simp [hε.ne']
  change HasFDerivAt (costaUnscaledEndProfile ε f) _ x at hd
  rw [heq] at hd
  exact hd.fderiv

/-- The bounded horizontal-gradient condition survives rescaling. -/
theorem HasBoundedGraphGradient.unscale {f : CostaEndPlane → ℝ} {ε : ℝ}
    (hε : 0 < ε) (h : HasBoundedGraphGradient f)
    (hsmooth : ∃ R : ℝ, ContDiffOn ℝ ∞ f {x | R < ‖x‖}) :
    HasBoundedGraphGradient (costaUnscaledEndProfile ε f) := by
  obtain ⟨R,K,hR,hK,hbound⟩ := h
  obtain ⟨S,hs⟩ := hsmooth
  let T := max R (S+1)
  have hT : 0 < T := hR.trans_le (le_max_left _ _)
  refine ⟨T / ε,K,by positivity,hK,?_⟩
  intro x hx
  have hlarge : T ≤ ‖ε • x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    exact ((div_le_iff₀ hε).mp hx).trans_eq (mul_comm _ _)
  have hS : S < ‖ε • x‖ := by have := le_max_right R (S+1); linarith
  have hopen : IsOpen {x : CostaEndPlane | S < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hf : DifferentiableAt ℝ f (ε • x) :=
    (hs.contDiffAt (hopen.mem_nhds hS)).differentiableAt (by simp)
  rw [costaUnscaledEndProfile_fderiv ε hε f x hf]
  exact hbound (ε • x) ((le_max_left _ _).trans hlarge)

/-- All three analytic Mazet--Mendes graph conditions survive positive
rescaling, with the exact transformed logarithmic and vertical coefficients. -/
theorem IsMazetMendesRegularEndGraph.unscale {f : CostaEndPlane → ℝ} {μ ζ ε : ℝ}
    (hε : 0 < ε) (h : IsMazetMendesRegularEndGraph f μ ζ) :
    IsMazetMendesRegularEndGraph (costaUnscaledEndProfile ε f) (μ / ε)
      ((μ * Real.log ε + ζ) / ε) := by
  obtain ⟨R,C,hR,hC,hsmooth,hgrowth⟩ := h.1
  have hdip := h.2.2.unscale hε
  obtain ⟨S,C',hS,hC',hbound⟩ := hdip.hasRegularEndExpansion
  let T := max (R / ε) S
  have hT : 0 < T := hS.trans_le (le_max_right _ _)
  refine ⟨⟨T,C',hT,hC',?_,?_⟩,h.2.1.unscale hε ⟨R,hsmooth⟩,hdip⟩
  · exact (costaUnscaledEndProfile_contDiffOn ε R hε f hsmooth).mono
      (fun x hx => show R / ε < ‖x‖ from (le_max_left _ _).trans_lt (show T < ‖x‖ from hx))
  · intro x hx
    exact hbound x ((le_max_right _ _).trans hx)

open CostaChallenge Complex Metric
open scoped NNReal
set_option maxHeartbeats 2500000


end SteklovLean.Costa

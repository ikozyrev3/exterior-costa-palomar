module

public import SteklovLean.Costa.BoundaryDifferenceSourceHolder
public import SteklovLean.Costa.ExternalObliqueSchauder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric
open scoped NNReal

/-- Evaluating a bounded Hölder covector field on a unit vector preserves its bounds. -/
theorem costaGTRealHolderBound_covector_eval
    (S : Set CostaGTPlane) (α M L : ℝ) (F : CostaGTPlane → CostaGTPlane →L[ℝ] ℝ)
    (v : CostaGTPlane) (hv : ‖v‖ ≤ 1)
    (hb : ∀ z ∈ S, ‖F z‖ ≤ M)
    (hh : ∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ L * dist x y ^ α) :
    costaGTRealHolderBound S α M L (fun z => F z v) := by
  constructor
  · intro z hz
    exact ((F z).unit_le_opNorm v hv).trans (hb z hz)
  · intro x hx y hy
    have he := (F x-F y).unit_le_opNorm v hv
    have hh' : ‖F x-F y‖ ≤ L * ‖x-y‖ ^ α := by simpa [dist_eq_norm] using hh x hx y hy
    simpa only [dist_eq_norm,sub_apply] using he.trans hh'

/-- Evaluating a bounded Hölder Hessian field on unit arguments preserves its bounds. -/
theorem costaGTRealHolderBound_hessian_eval
    (S : Set CostaGTPlane) (α M L : ℝ) (F : CostaGTPlane → CostaGTPlane [×2]→L[ℝ] ℝ)
    (v w : CostaGTPlane) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hb : ∀ z ∈ S, ‖F z‖ ≤ M)
    (hh : ∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ L * dist x y ^ α) :
    costaGTRealHolderBound S α M L (fun z => F z ![v,w]) := by
  have hm : ‖(![v,w] : Fin 2 → CostaGTPlane)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i
    · simpa using hv
    · simpa using hw
  constructor
  · intro z hz
    exact ((F z).unit_le_opNorm hm).trans (hb z hz)
  · intro x hx y hy
    have he := (F x-F y).unit_le_opNorm hm
    have hh' : ‖F x-F y‖ ≤ L * ‖x-y‖ ^ α := by simpa [dist_eq_norm] using hh x hx y hy
    simpa only [dist_eq_norm,sub_apply] using he.trans hh'

theorem costaGTRealHolderBound_add {X : Type*} [PseudoMetricSpace X] {S : Set X} {α M L N T : ℝ}
    {f g : X → ℝ} (hf : costaGTRealHolderBound S α M L f)
    (hg : costaGTRealHolderBound S α N T g) :
    costaGTRealHolderBound S α (M+N) (L+T) (fun x => f x+g x) := by
  constructor
  · intro x hx
    exact (norm_add_le _ _).trans (add_le_add (hf.1 x hx) (hg.1 x hx))
  · intro x hx y hy
    calc
      dist (f x+g x) (f y+g y) ≤ dist (f x) (f y) + dist (g x) (g y) := dist_add_add_le _ _ _ _
      _ ≤ L * dist x y ^ α + T * dist x y ^ α := add_le_add (hf.2 x hx y hy) (hg.2 x hx y hy)
      _ = (L+T) * dist x y ^ α := by ring

theorem costaGTRealHolderBound_mono {X : Type*} [PseudoMetricSpace X] {S : Set X} {α M L N T : ℝ}
    {f : X → ℝ} (hf : costaGTRealHolderBound S α M L f)
    (hM : M ≤ N) (hL : L ≤ T) : costaGTRealHolderBound S α N T f := by
  constructor
  · intro x hx
    exact (hf.1 x hx).trans hM
  · intro x hx y hy
    exact (hf.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg dist_nonneg α))


end SteklovLean.Costa

module

public import SteklovLean.Costa.IndexArticleHessian
public import SteklovLean.Costa.ParametricCurvatureJet

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter CostaChallenge
open scoped Topology ContDiff
local notation "ip" => inner ℝ
local notation "e₀" => minimalityCoordinateBasis 0
local notation "e₁" => minimalityCoordinateBasis 1

/-- At an interior chart point the Challenge projection equation annihilates
the ordinary second jet paired with any normal. -/
theorem costaIndex_challenge_trace_pairing
    (f g : Plane → Space) (U : Set Plane) (x : Plane) (hu : U ∈ 𝓝 x)
    (he : f =ᶠ[𝓝 x] g) (n : Space)
    (hn : ∀ v, ip n (fderiv ℝ g x v) = 0)
    (hm : parametricMeanCurvatureTraceNumerator f U x = 0) :
    ip n (parametricCurvatureJet e₀ e₁ (fderiv ℝ g x, fderiv ℝ (fderiv ℝ g) x)) = 0 := by
  have hd : (fun y => fderivWithin ℝ f U y) =ᶠ[𝓝 x] fderiv ℝ g := by
    filter_upwards [eventually_eventually_nhds.mpr hu, eventually_eventually_nhds.mpr he]
      with y hy hfg
    change U ∈ 𝓝 y at hy
    rw [fderivWithin_of_mem_nhds hy]
    exact Filter.EventuallyEq.fderiv_eq hfg
  rw [← parametricCurvatureJet_projection_eq_challenge, fderivWithin_of_mem_nhds hu,
    fderivWithin_of_mem_nhds hu, hd.fderiv_eq, he.fderiv_eq] at hm
  have h := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (Subtype.ext hm)
  rw [Submodule.orthogonal_orthogonal] at h
  obtain ⟨v,hv⟩ := h
  rw [← hv]
  exact hn v

variable (D : CostaBackground) (u : ℝ → CostaSquareTorus → ℝ) (ε : ℝ)
local notation "F" => costaArticleBackgroundCoverMap D u ε
local notation "N" => costaArticleBackgroundUnitNormal D u ε
local notation "T" => costaArticleBackgroundTangentCross D u ε

set_option maxHeartbeats 1200000 in
theorem costaIndex_article_trace_of_chart
    (g : Plane → ℂ) (x : Plane) (hg : ContDiffAt ℝ 2 g x)
    (hj : (fderiv ℝ g x e₀).re * (fderiv ℝ g x e₁).im -
      (fderiv ℝ g x e₀).im * (fderiv ℝ g x e₁).re ≠ 0)
    (hf : ContDiffAt ℝ 2 F (g x)) (ht : T (g x) ≠ 0)
    (r : ℝ) (hr : r ≠ 0) (f : Plane → Space) (U : Set Plane) (hu : U ∈ 𝓝 x)
    (he : f =ᶠ[𝓝 x] r • (F ∘ g))
    (hm : parametricMeanCurvatureTraceNumerator f U x = 0) :
    costaIndexArticleMinimalAt D u ε (g x) := by
  have hw := (costaIndex_article_normal_jet D u ε (g x) hf ht).2.2.2
  have hn (w : ℂ) : ip (N (g x)) (fderiv ℝ F (g x) w) = 0 := by
    have h : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    rw [real_inner_comm, h, map_add, map_smul, map_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, (hw 1 (by simp)).1,
      (hw Complex.I (by simp)).1]
    ring
  have hfg := hf.comp x hg
  have hD (v : Plane) : fderiv ℝ (r • (F ∘ g)) x v =
      r • fderiv ℝ F (g x) (fderiv ℝ g x v) := by
    rw [((hfg.differentiableAt (by norm_num)).hasFDerivAt.const_smul r).fderiv,
      fderiv_comp x (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
    rfl
  have hH (v w : Plane) :
      ip (N (g x)) (fderiv ℝ (fderiv ℝ (r • (F ∘ g))) x v w) =
      r * costaArticleBackgroundSecondFormCoefficient D u ε (g x)
        (fderiv ℝ g x v) (fderiv ℝ g x w) := by
    have hh := fderiv_hessian_slice_comp hf hg w v
    rw [hessian_slice_eq_iteratedFDeriv_two hfg, hessian_slice_eq_iteratedFDeriv_two hf] at hh
    have h2 : fderiv ℝ (fderiv ℝ (r • (F ∘ g))) x v w =
        iteratedFDeriv ℝ 2 (r • (F ∘ g)) x ![v,w] := by simp [iteratedFDeriv_two_apply]
    rw [h2, iteratedFDeriv_const_smul_apply hfg, smul_apply,
      hh, real_inner_smul_right, inner_add_right, hn, add_zero]
    rfl
  have h := costaIndex_challenge_trace_pairing f _ U x hu he (N (g x))
    (fun v => by rw [hD,real_inner_smul_right,hn,mul_zero]) hm
  rw [parametricCurvatureJet_apply] at h
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right,hH,hD,
    real_inner_smul_left] at h
  let H := fderiv ℝ (fderiv ℝ F) (g x)
  have expand (w : ℂ) : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    simp [Complex.real_smul, Complex.re_add_im]
  have sym : H Complex.I 1 = H 1 Complex.I := hf.isSymmSndFDerivAt (by norm_num) _ _
  simp only [costaArticleBackgroundSecondFormCoefficient, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [expand (fderiv ℝ g x e₀), expand (fderiv ℝ g x e₁)] at h
  simp only [map_add,map_smul,add_apply,smul_apply,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,← show H = fderiv ℝ (fderiv ℝ F) (g x) from rfl,
    sym,real_inner_comm (fderiv ℝ F (g x) 1) (fderiv ℝ F (g x) Complex.I)] at h
  unfold costaIndexArticleMinimalAt
  simp only [costaArticleBackgroundSecondFormCoefficient, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one,← show H = fderiv ℝ (fderiv ℝ F) (g x) from rfl]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hr) (pow_ne_zero 2 hj))
  rw [mul_zero]
  linear_combination h


end SteklovLean.Costa

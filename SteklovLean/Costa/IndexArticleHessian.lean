module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import SteklovLean.Costa.IndexGeneralHessian
public import SteklovLean.Costa.IndexParametricForms

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter
open scoped Topology
local notation "E" => CostaChallenge.Space
local notation "ip" => inner ℝ

theorem costaIndex_cross_differentiable :
    Differentiable ℝ (fun p : E × E => costaIndexCross p.1 p.2) := by
  intro x
  apply (differentiableAt_piLp 2).mpr
  intro i
  fin_cases i
  · change DifferentiableAt ℝ (fun p : E × E =>
      p.1 1 * p.2 2 - p.1 2 * p.2 1) x
    fun_prop
  · change DifferentiableAt ℝ (fun p : E × E =>
      p.1 2 * p.2 0 - p.1 0 * p.2 2) x
    fun_prop
  · change DifferentiableAt ℝ (fun p : E × E =>
      p.1 0 * p.2 1 - p.1 1 * p.2 0) x
    fun_prop

variable (D : CostaChallenge.CostaBackground)
  (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ) (z : ℂ)
local notation "F" => costaArticleBackgroundCoverMap D u ε
local notation "N" => costaArticleBackgroundUnitNormal D u ε
local notation "T" => costaArticleBackgroundTangentCross D u ε
local notation "II" => costaArticleBackgroundSecondFormCoefficient D u ε z

theorem costaIndex_article_normal_jet (hf : ContDiffAt ℝ 2 F z) (ht : T z ≠ 0) :
    DifferentiableAt ℝ N z ∧ ip (N z) (N z) = 1 ∧
    (∀ v, ip (N z) (fderiv ℝ N z v) = 0) ∧
    ∀ w ∈ ({1, Complex.I} : Set ℂ), ip (fderiv ℝ F z w) (N z) = 0 ∧
      ∀ v, ip (fderiv ℝ F z w) (fderiv ℝ N z v) = -II v w := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h (w : ℂ) : DifferentiableAt ℝ (fun x => fderiv ℝ F x w) z :=
    hd.clm_apply (differentiableAt_const w)
  have hc : DifferentiableAt ℝ T z :=
    (costaIndex_cross_differentiable _).comp z ((h 1).prodMk (h Complex.I))
  have hn : DifferentiableAt ℝ N z :=
    ((hc.norm ℝ ht).inv (norm_ne_zero_iff.mpr ht)).smul hc
  have he : ∀ᶠ x in 𝓝 z, ip (N x) (N x) = 1 ∧
      ip (N x) (fderiv ℝ F x 1) = 0 ∧ ip (N x) (fderiv ℝ F x Complex.I) = 0 := by
    filter_upwards [hc.continuousAt.eventually_ne ht] with x hx
    obtain ⟨h1,h2,h3⟩ := costaIndex_normalizedCross_isUnitNormal
      (fderiv ℝ F x 1) (fderiv ℝ F x Complex.I) hx
    refine ⟨?_,h2,h3⟩
    rw [real_inner_self_eq_norm_sq, show ‖N x‖ = 1 from h1, one_pow]
  refine ⟨hn,he.self_of_nhds.1,?_,?_⟩
  · intro v
    have eq : (fun x => ip (N x) (N x)) =ᶠ[𝓝 z] fun _ => (1:ℝ) := he.mono fun _ hx => hx.1
    have h0 := fderiv_inner_apply ℝ hn hn v
    rw [eq.fderiv_eq, fderiv_const_apply, zero_apply, real_inner_comm (N z)] at h0
    linarith
  intro w hw
  have eq : (fun x => ip (N x) (fderiv ℝ F x w)) =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
    rcases hw with rfl | hw
    · exact he.mono fun _ hx => hx.2.1
    rw [Set.mem_singleton_iff.mp hw]
    exact he.mono fun _ hx => hx.2.2
  refine ⟨(real_inner_comm _ _).trans eq.self_of_nhds,?_⟩
  intro v
  have h0 := fderiv_inner_apply ℝ hn (h w) v
  rw [eq.fderiv_eq, fderiv_const_apply, zero_apply, hessian_slice_eq_iteratedFDeriv_two hf,
    real_inner_comm (fderiv ℝ F z w)] at h0
  unfold costaArticleBackgroundSecondFormCoefficient
  linarith

/-- Vanishing metric trace, with the determinant cleared. -/
def costaIndexArticleMinimalAt : Prop :=
  let X := fderiv ℝ F z 1
  let Y := fderiv ℝ F z Complex.I
  ip Y Y * II 1 1 - 2 * ip X Y * II 1 Complex.I + ip X X * II Complex.I Complex.I = 0

theorem costaIndex_article_normal_patch_hessian (hf : ContDiffAt ℝ 2 F z)
    (ht : T z ≠ 0) (hm : costaIndexArticleMinimalAt D u ε z)
    (v : ℂ → ℝ) (hv : DifferentiableAt ℝ v z) :
    deriv (deriv (fun t : ℝ =>
      let G := fderiv ℝ (indexNormalPatch F N v t) z
      ‖costaIndexCross (G 1) (G Complex.I)‖)) 0 =
      costaDirichletDensity (costaArticleBackgroundCurvatureCoefficients D u ε z)
        (fderiv ℝ v z 1) (fderiv ℝ v z Complex.I) -
      costaArticleBackgroundAreaWeightedCurvatureDensity D u ε z * v z ^ 2 := by
  obtain ⟨hd,hn,ho,hw⟩ := costaIndex_article_normal_jet D u ε z hf ht
  obtain ⟨hx,hx'⟩ := hw 1 (by simp)
  obtain ⟨hy,hy'⟩ := hw Complex.I (by simp)
  have hsym : II Complex.I 1 = II 1 Complex.I := by
    unfold costaArticleBackgroundSecondFormCoefficient
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hf.isSymmSndFDerivAt (by norm_num) Complex.I 1]
  have hh := costaIndex_normal_velocity_hessian (fderiv ℝ F z 1) (fderiv ℝ F z Complex.I)
    (N z) (fderiv ℝ N z 1) (fderiv ℝ N z Complex.I)
    (v z) (fderiv ℝ v z 1) (fderiv ℝ v z Complex.I)
    (by rw [costaIndexCross_gramDet]; exact pow_pos (norm_pos_iff.mpr ht) 2)
    (NormedSpace.norm_smul_normalize (T z)).symm hn hx hy (ho _) (ho _)
    (by rw [hx',hy',hsym]) (by
      rw [hx',hy',hy']
      unfold costaIndexArticleMinimalAt at hm
      dsimp only at hm
      linear_combination -hm)
  dsimp only at hh
  rw [hx',hy',hy',neg_neg,neg_neg,neg_neg] at hh
  refine Eq.trans ?_ hh
  congr 2
  funext t
  have he (w : ℂ) : fderiv ℝ (indexNormalPatch F N v t) z w =
      fderiv ℝ F z w + t • (fderiv ℝ v z w • N z + v z • fderiv ℝ N z w) := by
    rw [indexNormalPatch_fderiv _ _ _ _ _ (hf.differentiableAt (by norm_num)) hd hv]
    module
  dsimp only
  rw [he,he,costaIndexCross_gramDet,Real.sqrt_sq (norm_nonneg _)]


end SteklovLean.Costa

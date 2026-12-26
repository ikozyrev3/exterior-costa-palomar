module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import SteklovLean.Costa.GaussNormal
public import SteklovLean.Costa.PlanarPole

@[expose] public section

/-! Smooth reciprocal-chart continuation of the actual normal at the planar end. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Filter
open scoped Topology ContDiff RealInnerProductSpace

def inverseStereographicNormal (a : ℝ) (r : ℂ) : CostaAmbient :=
  WithLp.toLp 2 ![2 * a * r.re / (1 + a ^ 2 * r.normSq),
    2 * a * r.im / (1 + a ^ 2 * r.normSq),
    (a ^ 2 * r.normSq - 1) / (1 + a ^ 2 * r.normSq)]

lemma inverseStereographicNormal_den_pos (a : ℝ) (r : ℂ) :
    0 < 1 + a ^ 2 * r.normSq := by
  have h := mul_nonneg (sq_nonneg a) (Complex.normSq_nonneg r)
  linarith

lemma stereographicNormal_eq_inverse {a : ℝ} (ha : 0 < a) {p : ℂ} (hp : p ≠ 0) :
    stereographicNormal a p = inverseStereographicNormal a p⁻¹ := by
  have hn : p.normSq ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hp)
  have hd := ne_of_gt (stereographicNormal_den_pos ha p)
  have hi := ne_of_gt (inverseStereographicNormal_den_pos a p⁻¹)
  rw [Complex.normSq_inv] at hi
  unfold stereographicNormal inverseStereographicNormal
  congr 1
  ext i
  fin_cases i <;>
    norm_num [Complex.inv_re, Complex.inv_im, Complex.normSq_inv] <;>
    field_simp [hn, hd, hi] <;> ring_nf <;> field_simp [hd] <;> ring

lemma contDiffAt_inverseStereographicNormal (a : ℝ) (r : ℂ) :
    ContDiffAt ℝ ∞ (inverseStereographicNormal a) r := by
  have hr : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w.re) r := Complex.reCLM.contDiff.contDiffAt
  have hi : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w.im) r := Complex.imCLM.contDiff.contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w.normSq) r := by
    convert! (hr.mul hr).add (hi.mul hi) using 1
  have hd := ne_of_gt (inverseStereographicNormal_den_pos a r)
  change ContDiffAt ℝ ∞ (costaAmbientCoordinates ∘ fun w : ℂ ↦
    ![2 * a * w.re / (1 + a ^ 2 * w.normSq),
      2 * a * w.im / (1 + a ^ 2 * w.normSq),
      (a ^ 2 * w.normSq - 1) / (1 + a ^ 2 * w.normSq)]) r
  apply ContDiffAt.comp r costaAmbientCoordinates.contDiff.contDiffAt
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j
  · change ContDiffAt ℝ ∞ (fun w : ℂ ↦ 2 * a * w.re / (1 + a ^ 2 * w.normSq)) r
    fun_prop (disch := assumption)
  · change ContDiffAt ℝ ∞ (fun w : ℂ ↦ 2 * a * w.im / (1 + a ^ 2 * w.normSq)) r
    fun_prop (disch := assumption)
  · change ContDiffAt ℝ ∞ (fun w : ℂ ↦ (a ^ 2 * w.normSq - 1) / (1 + a ^ 2 * w.normSq)) r
    fun_prop (disch := assumption)

def costaReciprocalWpPrime (z : ℂ) : ℂ := z ^ 3 / costaScaledWpPrime z

lemma analyticAt_costaReciprocalWpPrime : AnalyticAt ℂ costaReciprocalWpPrime 0 := by
  exact (analyticAt_id.pow 3).div analyticAt_costaScaledWpPrime
    (by rw [costaScaledWpPrime_zero]; norm_num)

lemma costaReciprocalWpPrime_zero : costaReciprocalWpPrime 0 = 0 := by
  simp [costaReciprocalWpPrime]

lemma costaReciprocalWpPrime_eq {z : ℂ} (hz : z ≠ 0) :
    costaReciprocalWpPrime z = (wpPrime z)⁻¹ := by
  unfold costaReciprocalWpPrime
  rw [costaScaledWpPrime_eq hz]
  simp [div_mul_eq_div_div, hz]

def costaPlanarGaussNormalExtension (z : ℂ) : CostaAmbient :=
  inverseStereographicNormal costaA.re (costaReciprocalWpPrime z)

lemma contDiffAt_costaPlanarGaussNormalExtension :
    ContDiffAt ℝ ∞ costaPlanarGaussNormalExtension 0 :=
  (contDiffAt_inverseStereographicNormal costaA.re _).comp 0
    (analyticAt_costaReciprocalWpPrime.contDiffAt.restrict_scalars ℝ)

lemma costaPlanarGaussNormalExtension_eq {z : ℂ} (hz : z ≠ 0) (hp : wpPrime z ≠ 0) :
    costaPlanarGaussNormalExtension z = costaGaussNormal z := by
  unfold costaPlanarGaussNormalExtension costaGaussNormal
  rw [costaReciprocalWpPrime_eq hz, stereographicNormal_eq_inverse costaA_re_pos hp]

lemma costaPlanarGaussNormalExtension_zero :
    costaPlanarGaussNormalExtension 0 = WithLp.toLp 2 ![0, 0, -1] := by
  simp [costaPlanarGaussNormalExtension, costaReciprocalWpPrime_zero, inverseStereographicNormal]

lemma costaPlanarGaussNormalExtension_germ :
    costaPlanarGaussNormalExtension =ᶠ[𝓝[≠] (0 : ℂ)] costaGaussNormal := by
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), costaScaledWpPrime z ≠ 0 :=
    analyticAt_costaScaledWpPrime.continuousAt.eventually_ne
      (by rw [costaScaledWpPrime_zero]; norm_num)
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hsz hz
  apply costaPlanarGaussNormalExtension_eq hz
  intro hp
  apply hsz
  rw [costaScaledWpPrime_eq hz, hp, mul_zero]

lemma contDiffAt_costaGaussNormal_of_nonlattice {z : ℂ} (hz : z ∉ squareLattice) :
    ContDiffAt ℝ ∞ costaGaussNormal z := by
  have hp : ContDiffAt ℝ ∞ wpPrime z :=
    (squarePeriods.analyticOnNhd_derivWeierstrassP z hz).contDiffAt.restrict_scalars ℝ
  have hr : ContDiffAt ℝ ∞ (fun w ↦ (wpPrime w).re) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z hp
  have hi : ContDiffAt ℝ ∞ (fun w ↦ (wpPrime w).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z hp
  have hn : ContDiffAt ℝ ∞ (fun w ↦ (wpPrime w).normSq) z := by
    convert! (hr.mul hr).add (hi.mul hi) using 1
  have hd : costaA.re ^ 2 + (wpPrime z).normSq ≠ 0 :=
    ne_of_gt (stereographicNormal_den_pos costaA_re_pos _)
  change ContDiffAt ℝ ∞ (costaAmbientCoordinates ∘ fun w ↦
    ![2 * costaA.re * (wpPrime w).re / (costaA.re ^ 2 + (wpPrime w).normSq),
      -2 * costaA.re * (wpPrime w).im / (costaA.re ^ 2 + (wpPrime w).normSq),
      (costaA.re ^ 2 - (wpPrime w).normSq) / (costaA.re ^ 2 + (wpPrime w).normSq)]) z
  apply ContDiffAt.comp z costaAmbientCoordinates.contDiff.contDiffAt
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j
  · change ContDiffAt ℝ ∞ (fun w ↦ 2 * costaA.re * (wpPrime w).re /
      (costaA.re ^ 2 + (wpPrime w).normSq)) z
    fun_prop (disch := assumption)
  · change ContDiffAt ℝ ∞ (fun w ↦ -2 * costaA.re * (wpPrime w).im /
      (costaA.re ^ 2 + (wpPrime w).normSq)) z
    fun_prop (disch := assumption)
  · change ContDiffAt ℝ ∞ (fun w ↦ (costaA.re ^ 2 - (wpPrime w).normSq) /
      (costaA.re ^ 2 + (wpPrime w).normSq)) z
    fun_prop (disch := assumption)

def costaPlanarJacobiPotentialExtension (z : ℂ) : ℝ :=
  ‖fderiv ℝ costaPlanarGaussNormalExtension z (1 : ℂ)‖ ^ 2 +
    ‖fderiv ℝ costaPlanarGaussNormalExtension z I‖ ^ 2

lemma contDiffAt_costaPlanarJacobiPotentialExtension :
    ContDiffAt ℝ ∞ costaPlanarJacobiPotentialExtension 0 := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ costaPlanarGaussNormalExtension) 0 :=
    contDiffAt_costaPlanarGaussNormalExtension.fderiv_right (by simp)
  have h1 : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ costaPlanarGaussNormalExtension z (1 : ℂ)) 0 :=
    hD.clm_apply contDiffAt_const
  have hI : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ costaPlanarGaussNormalExtension z I) 0 :=
    hD.clm_apply contDiffAt_const
  simpa only [costaPlanarJacobiPotentialExtension, real_inner_self_eq_norm_sq]
    using! (h1.inner ℝ h1).add (hI.inner ℝ hI)

lemma costaPlanarJacobiPotentialExtension_germ :
    costaPlanarJacobiPotentialExtension =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z ↦ ‖fderiv ℝ costaGaussNormal z (1 : ℂ)‖ ^ 2 +
        ‖fderiv ℝ costaGaussNormal z I‖ ^ 2) := by
  have hd := costaPlanarGaussNormalExtension_germ.fderivWithin (𝕜 := ℝ)
  filter_upwards [hd, self_mem_nhdsWithin] with z hz hne
  rw [fderivWithin_of_isOpen isOpen_compl_singleton hne,
    fderivWithin_of_isOpen isOpen_compl_singleton hne] at hz
  simp only [costaPlanarJacobiPotentialExtension, hz]

end SteklovLean.Costa

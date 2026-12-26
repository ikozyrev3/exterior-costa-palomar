module

public import SteklovLean.Costa.ArticleSymmetryGroup
public import SteklovLean.Costa.GlobalMinimality
public import SteklovLean.Costa.HalfPeriodPositivity

@[expose] public section

/-! A pole-free explicit Gauss normal, including the saddle where wpPrime vanishes. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Manifold
open scoped RealInnerProductSpace ComplexConjugate Manifold ContDiff

def stereographicNormal (a : ℝ) (p : ℂ) : CostaAmbient :=
  WithLp.toLp 2 ![2 * a * p.re / (a ^ 2 + p.normSq),
    -2 * a * p.im / (a ^ 2 + p.normSq), (a ^ 2 - p.normSq) / (a ^ 2 + p.normSq)]

def costaGaussNormal (z : ℂ) : CostaAmbient := stereographicNormal costaA.re (wpPrime z)

lemma stereographicNormal_den_pos {a : ℝ} (ha : 0 < a) (p : ℂ) : 0 < a ^ 2 + p.normSq := by
  have hp := Complex.normSq_nonneg p
  nlinarith [sq_pos_of_pos ha]

lemma stereographicNormal_inner_self {a : ℝ} (ha : 0 < a) (p : ℂ) :
    inner ℝ (stereographicNormal a p) (stereographicNormal a p) = 1 := by
  have hd := ne_of_gt (stereographicNormal_den_pos ha p)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, star_trivial]
  change (2 * a * p.re / (a ^ 2 + p.normSq)) * (2 * a * p.re / (a ^ 2 + p.normSq)) +
    (-2 * a * p.im / (a ^ 2 + p.normSq)) * (-2 * a * p.im / (a ^ 2 + p.normSq)) +
    ((a ^ 2 - p.normSq) / (a ^ 2 + p.normSq)) * ((a ^ 2 - p.normSq) / (a ^ 2 + p.normSq)) = 1
  field_simp [hd]
  simp only [Complex.normSq_apply]
  ring

lemma costaGaussNormal_norm (z : ℂ) : ‖costaGaussNormal z‖ = 1 := by
  have h := stereographicNormal_inner_self costaA_re_pos (wpPrime z)
  rw [real_inner_self_eq_norm_sq] at h
  change ‖costaGaussNormal z‖ ^ 2 = 1 at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using h)

lemma costaGaussNormal_omega : costaGaussNormal omega = WithLp.toLp 2 ![0, 0, 1] := by
  ext j
  fin_cases j <;> simp [costaGaussNormal, stereographicNormal, wpPrime_omega, ne_of_gt costaA_re_pos]

lemma stereographic_normal_complex_identity (a : ℝ) (p f d : ℂ) (hd : d ≠ 0) (hp : p ^ 2 = f * d) :
    ((2 * a * p.re : ℝ) : ℂ) * ((f - (a : ℂ) ^ 2 / d) / 2) +
      ((-2 * a * p.im : ℝ) : ℂ) * (I * (f + (a : ℂ) ^ 2 / d) / 2) +
      (((a ^ 2 - p.normSq : ℝ) : ℂ)) * ((a : ℂ) * p / d) = 0 := by
  have he₁ : (p.re : ℂ) - (p.im : ℂ) * I = conj p := by apply Complex.ext <;> simp
  have he₂ : (p.re : ℂ) + (p.im : ℂ) * I = p := by apply Complex.ext <;> simp
  have hn : (p.normSq : ℂ) = p * conj p := (Complex.mul_conj p).symm
  calc
    _ = (a : ℂ) * (((p.re : ℂ) - (p.im : ℂ) * I) * f * d -
        (a : ℂ) ^ 2 * ((p.re : ℂ) + (p.im : ℂ) * I) +
        ((a : ℂ) ^ 2 - p * conj p) * p) / d := by
      push_cast
      rw [hn]
      field_simp [hd]
      ring
    _ = (a : ℂ) * conj p * (f * d - p ^ 2) / d := by rw [he₁, he₂]; ring
    _ = 0 := by rw [hp]; ring

lemma costa_normal_complex_identity {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ((2 * costaA.re * (wpPrime z).re : ℝ) : ℂ) * saddleDifferential z 0 +
      ((-2 * costaA.re * (wpPrime z).im : ℝ) : ℂ) * saddleDifferential z 1 +
      (((costaA.re ^ 2 - (wpPrime z).normSq : ℝ) : ℂ)) * saddleDifferential z 2 = 0 := by
  have hd : saddleDenominator z ≠ 0 :=
    mul_ne_zero (by norm_num) (wp_sq_sub_e₁_sq_ne_zero_of_regular hz)
  have hp : wpPrime z ^ 2 = wp z * saddleDenominator z := by
    rw [wpPrime_sq_article z hz.1]
    unfold saddleDenominator
    ring
  have ha : costaA = (costaA.re : ℂ) := by apply Complex.ext <;> simp [costaA_im]
  have h := stereographic_normal_complex_identity costaA.re (wpPrime z) (wp z) (saddleDenominator z) hd hp
  unfold saddleDifferential saddleHorizontalRatio saddleVerticalRatio
  simp only [Matrix.cons_val]
  rw [ha]
  simp only [Complex.ofReal_re]
  convert! h using 1
  ring

lemma costaGaussNormal_orthogonal {z : ℂ} (hz : z ∈ costaRegularParameters) (v : ℂ) :
    inner ℝ (costaGaussNormal z) (costaEuclideanDifferential z v) = 0 := by
  let a := costaA.re
  let p := wpPrime z
  have hd : a ^ 2 + p.normSq ≠ 0 := ne_of_gt (stereographicNormal_den_pos costaA_re_pos p)
  have hc := costa_normal_complex_identity hz
  have hv : ((2 * a * p.re : ℝ) : ℂ) * (saddleDifferential z 0 * v) +
      ((-2 * a * p.im : ℝ) : ℂ) * (saddleDifferential z 1 * v) +
      (((a ^ 2 - p.normSq : ℝ) : ℂ)) * (saddleDifferential z 2 * v) = 0 := by
    linear_combination hc * v
  have hh := congrArg Complex.re hv
  have hr (r : ℝ) (c : ℂ) : ((r : ℂ) * c).re = r * c.re := by simp [Complex.mul_re]
  simp only [Complex.add_re, hr, Complex.zero_re] at hh
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, star_trivial]
  change (saddleDifferential z 0 * v).re * (2 * a * p.re / (a ^ 2 + p.normSq)) +
    (saddleDifferential z 1 * v).re * (-2 * a * p.im / (a ^ 2 + p.normSq)) +
    (saddleDifferential z 2 * v).re * ((a ^ 2 - p.normSq) / (a ^ 2 + p.normSq)) = 0
  simp only [Complex.mul_re] at hh ⊢
  field_simp [hd]
  linear_combination hh

lemma costaGaussNormal_add_period (l : squareLattice) (z : ℂ) :
    costaGaussNormal (z + l) = costaGaussNormal z := by
  simp only [costaGaussNormal, wpPrime_periodic]

def costaTorusGaussNormal : CostaParameterTorus → CostaAmbient :=
  Quotient.lift costaGaussNormal (by
    intro z w h
    have hm : z - w ∈ squareLattice := QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.sound h)
    have hp := costaGaussNormal_add_period ⟨z - w, hm⟩ w
    simpa only [add_sub_cancel] using hp)

lemma costaTorusGaussNormal_coe (z : ℂ) :
    costaTorusGaussNormal (z : CostaParameterTorus) = costaGaussNormal z := rfl

lemma costaTorusGaussNormal_eq_out (q : CostaParameterTorus) :
    costaTorusGaussNormal q = costaGaussNormal (Quotient.out q) := by
  have h := congrArg costaTorusGaussNormal (Quotient.out_eq q)
  exact h.symm

lemma costaTorusGaussNormal_norm (q : CostaParameterTorus) : ‖costaTorusGaussNormal q‖ = 1 := by
  rw [costaTorusGaussNormal_eq_out]
  exact costaGaussNormal_norm _

set_option backward.isDefEq.respectTransparency false in
lemma costaTorusGaussNormal_orthogonal (q : costaRegularTorusOpen) (v : TangentSpace 𝓘(ℝ, ℂ) q) :
    inner ℝ (costaTorusGaussNormal (q : CostaParameterTorus))
      (SteklovLean.ImmersionInducedMetric.ambientDifferential costaTorusC2Immersion q v) = 0 := by
  rw [ambientDifferential_costaTorus, costaTorusGaussNormal_eq_out]
  exact costaGaussNormal_orthogonal (costa_chart_center_regular q) (show ℂ from v)

lemma costaTorusGaussNormal_saddle :
    costaTorusGaussNormal (omega : CostaParameterTorus) = WithLp.toLp 2 ![0, 0, 1] :=
  costaGaussNormal_omega

lemma stereographicNormal_conj (a : ℝ) (p : ℂ) :
    stereographicNormal a (conj p) = costaAmbientReflection (stereographicNormal a p) := by
  rw [costaAmbientReflection_apply]
  ext j
  fin_cases j <;> simp [stereographicNormal, Complex.normSq_apply]
  ring

lemma stereographicNormal_I_mul (a : ℝ) (p : ℂ) :
    stereographicNormal a (I * p) = -costaAmbientRotation (stereographicNormal a p) := by
  rw [costaAmbientRotation_apply]
  ext j
  fin_cases j <;> simp [stereographicNormal, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    add_comm]
  ring

lemma costaGaussNormal_conj (z : ℂ) :
    costaGaussNormal (conj z) = costaAmbientReflection (costaGaussNormal z) := by
  unfold costaGaussNormal
  rw [wpPrime_conj, stereographicNormal_conj]

lemma costaGaussNormal_I_mul (z : ℂ) :
    costaGaussNormal (I * z) = -costaAmbientRotation (costaGaussNormal z) := by
  unfold costaGaussNormal
  rw [wpPrime_I_mul, stereographicNormal_I_mul]

lemma costaTorusGaussNormal_conj (q : CostaParameterTorus) :
    costaTorusGaussNormal (costaTorusConj q) = costaAmbientReflection (costaTorusGaussNormal q) := by
  induction q using Quotient.inductionOn with
  | _ z => exact costaGaussNormal_conj z

lemma costaTorusGaussNormal_quarterTurn (q : CostaParameterTorus) :
    costaTorusGaussNormal (costaTorusQuarterTurn q) = -costaAmbientRotation (costaTorusGaussNormal q) := by
  induction q using Quotient.inductionOn with
  | _ z => exact costaGaussNormal_I_mul z

def costaUnitNormal (q : costaRegularTorusOpen) : CostaAmbient := costaTorusGaussNormal q

lemma costaUnitNormal_norm (q : costaRegularTorusOpen) : ‖costaUnitNormal q‖ = 1 :=
  costaTorusGaussNormal_norm q

lemma costaUnitNormal_rotation (q : costaRegularTorusOpen) :
    costaUnitNormal (costaPuncturedQuarterTurn q) = -costaAmbientRotation (costaUnitNormal q) :=
  costaTorusGaussNormal_quarterTurn q

lemma costaUnitNormal_reflection (q : costaRegularTorusOpen) :
    costaUnitNormal (costaPuncturedConj q) = costaAmbientReflection (costaUnitNormal q) :=
  costaTorusGaussNormal_conj q

lemma costaUnitNormal_rotation_pow (n : ℕ) (q : costaRegularTorusOpen) :
    costaUnitNormal ((costaPuncturedQuarterTurn ^ n) q) =
      (-1 : ℝ) ^ n • (costaAmbientRotation ^ n) (costaUnitNormal q) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, Homeomorph.mul_apply, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [ih, costaUnitNormal_rotation]
    simp

lemma costaUnitNormal_dihedral (g : DihedralGroup 4) (q : costaRegularTorusOpen) :
    costaUnitNormal (costaPuncturedDihedralMap g q) =
      costaDihedralCharacter g • costaDihedralRepresentation g (costaUnitNormal q) := by
  cases g with
  | r i =>
    change costaUnitNormal ((costaPuncturedQuarterTurn ^ i.val) q) = _
    rw [costaUnitNormal_rotation_pow, costaDihedralCharacter_r]
    rfl
  | sr i =>
    change costaUnitNormal (costaPuncturedConj ((costaPuncturedQuarterTurn ^ i.val) q)) = _
    rw [costaUnitNormal_reflection, costaUnitNormal_rotation_pow, map_smul, costaDihedralCharacter_sr]
    rfl

lemma contDiffAt_costaGaussNormal {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ContDiffAt ℝ ∞ costaGaussNormal z := by
  have hp : ContDiffAt ℝ ∞ wpPrime z :=
    (squarePeriods.analyticOnNhd_derivWeierstrassP z hz.1).contDiffAt.restrict_scalars ℝ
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

lemma continuousOn_costaTorusGaussNormal :
    ContinuousOn costaTorusGaussNormal costaRegularTorusDomain := by
  apply ((QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuousOn_isOpen_iff
    isOpen_costaRegularTorusDomain).mpr
  change ContinuousOn costaGaussNormal (costaTorusProjection ⁻¹' costaRegularTorusDomain)
  rw [costaTorusProjection_preimage_regular]
  exact fun _ hz ↦ (contDiffAt_costaGaussNormal hz).continuousAt.continuousWithinAt

lemma continuous_costaUnitNormal : Continuous costaUnitNormal :=
  continuousOn_costaTorusGaussNormal.domRestrict

lemma contMDiff_costaUnitNormal :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, CostaAmbient) ∞ costaUnitNormal := by
  intro q
  apply contMDiffAt_subtype_iff.mpr
  apply contMDiffAt_iff.mpr
  refine ⟨continuousOn_costaTorusGaussNormal.continuousAt
    (isOpen_costaRegularTorusDomain.mem_nhds q.property), ?_⟩
  have h := contDiffAt_costaGaussNormal (costa_chart_center_regular q)
  apply ContDiffAt.contDiffWithinAt
  convert! h using 1
  · funext w
    change costaTorusGaussNormal ((costaTorusChart (q : CostaParameterTorus)).symm w) = _
    rw [costaTorusChart_symm]
    rfl
  · exact costaTorusChart_apply q

end SteklovLean.Costa

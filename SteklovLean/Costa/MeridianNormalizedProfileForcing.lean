module

public import SteklovLean.Costa.FlowHeightFlatHolder
public import SteklovLean.Costa.MeridianAssembledRealProfile
public import SteklovLean.Costa.MeridianNormalizationReciprocal

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology
set_option maxHeartbeats 10000000

/-- A quadratic support profile divided by the positive quadratic Robin
normalization has the actual C¹,α trace and scaled size needed for the
unit-Robin boundary datum. -/
theorem costaMeridian_assembledChart_normalizedProfileForcing
    (P Q : ℝ × ℂ → ℝ) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ C > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ →
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K),
      let z : ℝ → ℂ := fun x => Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x))
      let F : ℝ → ℝ := fun x => -ε*(P (ε,z x)*(1+ε^2*Q (ε,z x))⁻¹)
      ∃ dF : ℝ → ℝ,
        ContDiffOn ℝ 1 F costaGTBoundaryIntervalInterior ∧
        ContinuousOn F costaGTBoundaryInterval ∧ ContinuousOn dF costaGTBoundaryInterval ∧
        (∀ x ∈ costaGTBoundaryInterval, HasDerivAt F (dF x) x ∧
          |F x| ≤ ε*C ∧ |dF x| ≤ ε*W.rho*C) ∧
        HolderOnWith (Real.toNNReal (ε*C)) α dF costaGTBoundaryInterval ∧
        ∀ x ∈ costaGTBoundaryIntervalInterior, dF x = deriv F x := by
  obtain ⟨A,hA,a,ha,hprofile⟩ := costaMeridian_assembledChart_realProfile_first_order P hP H α hα1 K
  obtain ⟨B,hB,b,hb,hinv⟩ := costaMeridian_assembledChart_quadraticFactor_inverse_first_order Q hQ H α hα1 K
  let M : ℝ := 1+A+B
  let C : ℝ := 1+4*M^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hAM : A ≤ M := by dsimp [M]; linarith [hB.le]
  have hBM : B ≤ M := by dsimp [M]; linarith [hA.le]
  have hM2 : M^2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg M]
  have hM2' : 2*M^2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg M]
  have hM4 : 4*M^2 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,min a b,lt_min ha hb,?_⟩
  intro ε hε he u t₀ W z F
  let p : ℝ → ℝ := fun x => P (ε,z x)
  let q : ℝ → ℝ := fun x => (1+ε^2*Q (ε,z x))⁻¹
  obtain ⟨dp,hp,hpH⟩ := hprofile ε hε (he.trans_le (min_le_left _ _)) u t₀ W
  obtain ⟨dq,hq,hqH⟩ := hinv ε hε (he.trans_le (min_le_right _ _)) u t₀ W
  have hρ : 0 < W.rho := W.rho_pos
  have hρone : W.rho ≤ 1 := W.rho_le.trans (by norm_num)
  have hfirst : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt p (dp x) x ∧ HasDerivAt q (dq x) x ∧ |p x| ≤ M ∧ |q x| ≤ M ∧
      |dp x| ≤ W.rho*M ∧ |dq x| ≤ W.rho*M := by
    intro x hx
    obtain ⟨hpd,hpb,hpdb⟩ := hp x hx
    obtain ⟨hqd,hqb,hqdb⟩ := hq x hx
    exact ⟨hpd,hqd,hpb.trans hAM,hqb.trans hBM,
      hpdb.trans (mul_le_mul_of_nonneg_left hAM hρ.le),
      hqdb.trans (mul_le_mul_of_nonneg_left hBM hρ.le)⟩
  have hholder : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |dp x-dp y| ≤ (M*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |dq x-dq y| ≤ (M*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) := by
    intro x hx y hy
    have hpos : 0 ≤ W.rho*W.rho^(α:ℝ)*|x-y|^(α:ℝ) := by positivity
    exact ⟨(hpH x hx y hy).trans (by nlinarith [mul_le_mul_of_nonneg_right hAM hpos]),
      (hqH x hx y hy).trans (by nlinarith [mul_le_mul_of_nonneg_right hBM hpos])⟩
  obtain ⟨hprod,hprodH⟩ := costaGTBoundary_scaledFirstOrder_product α hα1 W.rho M hρ hρone hM p q dp dq hfirst hholder
  let dF : ℝ → ℝ := fun x => -ε*(dp x*q x+p x*dq x)
  have hder : ∀ x ∈ costaGTBoundaryInterval, HasDerivAt F (dF x) x ∧
      |F x| ≤ ε*C ∧ |dF x| ≤ ε*W.rho*C := by
    intro x hx
    obtain ⟨hd,hdb⟩ := hprod x hx
    obtain ⟨_,_,hpb,hqb,_,_⟩ := hfirst x hx
    refine ⟨hd.const_mul (-ε),?_,?_⟩
    · change |-ε*(p x*q x)| ≤ _
      rw [abs_mul,abs_neg,abs_of_pos hε,abs_mul]
      have hh := mul_le_mul hpb hqb (abs_nonneg _) hM
      have hh' := mul_le_mul_of_nonneg_left hh hε.le
      nlinarith [mul_le_mul_of_nonneg_left hM2 hε.le]
    · change |-ε*(dp x*q x+p x*dq x)| ≤ _
      rw [abs_mul,abs_neg,abs_of_pos hε]
      have hh := mul_le_mul_of_nonneg_left hdb hε.le
      have hh' := mul_le_mul_of_nonneg_left hM2' (show 0 ≤ ε*W.rho by positivity)
      nlinarith
  have hpow : W.rho^(α:ℝ) ≤ 1 := Real.rpow_le_one hρ.le hρone (NNReal.coe_nonneg α)
  have hscale : W.rho*W.rho^(α:ℝ) ≤ 1 := by
    have hh := mul_le_mul hρone hpow (Real.rpow_nonneg hρ.le _) (by norm_num : (0:ℝ) ≤ 1)
    nlinarith
  have hholderF : HolderOnWith (Real.toNNReal (ε*C)) α dF costaGTBoundaryInterval := by
    apply costaHolderOnWith_of_dist_bound
    intro x hx y hy
    have hh := hprodH x hx y hy
    have hdist : 0 ≤ |x-y|^(α:ℝ) := by positivity
    have hcoef : (4*M^2*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) ≤ C*|x-y|^(α:ℝ) := by
      have ht := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 4*M^2 by positivity)
      have ht' := mul_le_mul_of_nonneg_right hM4 hdist
      nlinarith [mul_le_mul_of_nonneg_right ht hdist]
    change dist (-ε*(dp x*q x+p x*dq x)) (-ε*(dp y*q y+p y*dq y)) ≤ _
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_neg,abs_of_pos hε]
    simp only [Real.dist_eq]
    nlinarith [mul_le_mul_of_nonneg_left (hh.trans hcoef) hε.le]
  have hdcont : ContinuousOn dF costaGTBoundaryInterval := hholderF.continuousOn hα
  have hFcont : ContinuousOn F costaGTBoundaryInterval := fun x hx => (hder x hx).1.continuousAt.continuousWithinAt
  have hsub : costaGTBoundaryIntervalInterior ⊆ costaGTBoundaryInterval := interior_subset
  have hFreg : ContDiffOn ℝ 1 F costaGTBoundaryIntervalInterior :=
    contDiffOn_one_of_continuous_derivative F dF _ isOpen_interior (hdcont.mono hsub)
      (fun x hx => (hder x (hsub hx)).1)
  refine ⟨dF,hFreg,hFcont,hdcont,hder,hholderF,?_⟩
  intro x hx
  exact (hder x (hsub hx)).1.deriv.symm

end SteklovLean.Costa

module

public import SteklovLean.Costa.ArticleBoundaryProfileUniform
public import SteklovLean.Costa.GraphFrameCoordinateBound
public import SteklovLean.Costa.ScaledComplexFrameFirstOrder
public import SteklovLean.Costa.ScaledFrameShearFirstOrder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Metric Complex
open scoped NNReal ContDiff Topology
set_option maxHeartbeats 15000000

/-- The actual article boundary's smooth profile has uniform first-order
Hölder controls after the true tangent-normal frame and inverse graph shear. -/
theorem costaArticleBoundary_scaledProfile_shear_first_order
    (P : ℝ × ℂ → ℂ) (hP : ContDiff ℝ ∞ P) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ C > 0, ∃ e > 0,
    ∀ ε (hε : 0 < ε), ε < e → ∀ y : ℂ, ‖y‖ = 1 →
      ∀ radius : ℝ → ℝ,
        (∀ t : ℝ, radius t ∈ Ioo (1/2) (3/2) ∧
          ε • (radius t • saddleUnitCircleDirection y t) ∈ saddleHorizontalChart.target ∧
          ‖ε • (radius t • saddleUnitCircleDirection y t)‖^2 +
            saddleGraphHeight (ε • (radius t • saddleUnitCircleDirection y t))^2 = ε^2) →
      let γ := saddleRescaledBoundaryArticleCoordinate ε radius y
      ∀ (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
        (c : CostaBoundaryProjectionFlatteningChart γ t₀)
        (ρ : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1/8),
      let f : ℝ → ℂ := fun x => P (ε,Real.pi⁻¹ • γ (c.parameterChart.symm (ρ*x)))
      let q : ℝ → ℝ × ℝ := fun x => costaBoundaryProjectionVectorCoordinates γ t₀ (f x)
      let g₁ : ℝ → ℝ := fun x => (q x).1
      let g₂ : ℝ → ℝ := fun x => (q x).2-deriv c.graphFunction (ρ*x)*(q x).1
      ∃ dg₁ dg₂ : ℝ → ℝ,
        (∀ x ∈ costaGTBoundaryInterval,
          HasDerivAt g₁ (dg₁ x) x ∧ HasDerivAt g₂ (dg₂ x) x ∧
            |dg₁ x| ≤ ρ*C ∧ |dg₂ x| ≤ ρ*C) ∧
        ∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
          |dg₁ x-dg₁ w| ≤ (C*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ) ∧
          |dg₂ x-dg₂ w| ≤ (C*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ) := by
  obtain ⟨A,hA,a,ha,hprofile⟩ := costaArticleBoundary_scaledProfile_uniform_first_order P hP α hα
  obtain ⟨T,hT,b,hb,hkin⟩ := costaArticleBoundary_radialRoot_full_kinematics_uniform
  let TN : ℝ≥0 := Real.toNNReal T
  have hTN : (TN:ℝ) = T := Real.coe_toNNReal _ hT.le
  let M : ℝ := 1+2*A+32+(32*T+4608)
  let C : ℝ := M+4*M^2+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have h2A : 2*A ≤ M := by dsimp [M]; nlinarith [hT.le]
  have h32 : (32:ℝ) ≤ M := by dsimp [M]; nlinarith [hA.le,hT.le]
  have hTval : 32*T+4608 ≤ M := by dsimp [M]; nlinarith [hA.le]
  have hM1 : 1 ≤ M := by dsimp [M]; nlinarith [hA.le,hT.le]
  refine ⟨C,hC,min a b,lt_min ha hb,?_⟩
  intro ε hε he y hy radius hspec γ hγ t₀ c ρ hρ hρle f q g₁ g₂
  have hsecond : ∀ t, ‖deriv (deriv γ) t‖ ≤ 2 := fun t =>
    (hkin ε hε (he.trans_le (min_le_right _ _)) y hy radius hspec t).2.1
  have hthird : ∀ t, ‖iteratedDeriv 3 γ t‖ ≤ (TN:ℝ) := by
    intro t
    rw [hTN]
    exact (hkin ε hε (he.trans_le (min_le_right _ _)) y hy radius hspec t).2.2
  have hspeed : (1/2:ℝ) ≤ ‖deriv γ t₀‖ :=
    (hkin ε hε (he.trans_le (min_le_right _ _)) y hy radius hspec t₀).1
  let v := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  let n := Complex.I*u
  let z : ℝ → ℂ := fun x => Real.pi⁻¹ • γ (c.parameterChart.symm (ρ*x))
  let dz : ℝ → ℂ := fun x => Real.pi⁻¹ • (ρ • (v • u+(v*deriv c.graphFunction (ρ*x)) • n))
  let df : ℝ → ℂ := fun x => fderiv ℝ P (ε,z x) (0,dz x)
  let p : ℝ → ℝ := fun x => deriv c.graphFunction (ρ*x)
  let dp : ℝ → ℝ := fun x => ρ*iteratedDeriv 2 c.graphFunction (ρ*x)
  obtain ⟨hf,hfH⟩ := hprofile ε hε (he.trans_le (min_le_left _ _)) y hy radius hspec hγ t₀ c ρ hρ hρle
  have hfirst : ∀ x ∈ costaGTBoundaryInterval, HasDerivAt f (df x) x ∧ ‖f x‖ ≤ A ∧ ‖df x‖ ≤ ρ*A := hf
  have hholder : ∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
      ‖df x-df w‖ ≤ (A*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ) := hfH
  obtain ⟨L₁,L₂,hL₁,hL₂,hcoords⟩ := c.coordinate_functionals γ t₀ hspeed
  let f₁ : ℝ → ℝ := fun x => L₁ (f x)
  let f₂ : ℝ → ℝ := fun x => L₂ (f x)
  let df₁ : ℝ → ℝ := fun x => L₁ (df x)
  let df₂ : ℝ → ℝ := fun x => L₂ (df x)
  obtain ⟨h1,h1H⟩ := costaScaledComplexFrame_first_order costaGTBoundaryInterval (α:ℝ) ρ A 2 hρ.le hA.le (by norm_num) L₁ hL₁ f df hfirst hholder
  obtain ⟨h2,h2H⟩ := costaScaledComplexFrame_first_order costaGTBoundaryInterval (α:ℝ) ρ A 2 hρ.le hA.le (by norm_num) L₂ hL₂ f df hfirst hholder
  obtain ⟨hp,hpH⟩ := c.scaled_graph_slope_first_order γ hγ hsecond TN hthird t₀ hspeed α hα ρ hρ hρle
  have hfields : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt f₁ (df₁ x) x ∧ HasDerivAt f₂ (df₂ x) x ∧ HasDerivAt p (dp x) x ∧
      |f₁ x| ≤ M ∧ |f₂ x| ≤ M ∧ |p x| ≤ M ∧
      |df₁ x| ≤ ρ*M ∧ |df₂ x| ≤ ρ*M ∧ |dp x| ≤ ρ*M := by
    intro x hx
    obtain ⟨hf1,hf1b,hd1⟩ := h1 x hx
    obtain ⟨hf2,hf2b,hd2⟩ := h2 x hx
    obtain ⟨hpd,hpb,hpdb⟩ := hp x hx
    refine ⟨hf1,hf2,hpd,hf1b.trans h2A,hf2b.trans h2A,hpb.trans hM1,?_,?_,?_⟩
    · exact hd1.trans (mul_le_mul_of_nonneg_left h2A hρ.le)
    · exact hd2.trans (mul_le_mul_of_nonneg_left h2A hρ.le)
    · exact hpdb.trans (mul_le_mul_of_nonneg_left h32 hρ.le)
  have hfieldsH : ∀ x ∈ costaGTBoundaryInterval, ∀ w ∈ costaGTBoundaryInterval,
      |df₁ x-df₁ w| ≤ (M*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ) ∧
      |df₂ x-df₂ w| ≤ (M*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ) ∧
      |dp x-dp w| ≤ (M*ρ*ρ^(α:ℝ))*|x-w|^(α:ℝ) := by
    intro x hx w hw
    have hnonneg : 0 ≤ ρ*ρ^(α:ℝ)*|x-w|^(α:ℝ) := by positivity
    have ha' := h1H x hx w hw
    have hb' := h2H x hx w hw
    have hc' := hpH x hx w hw
    rw [hTN] at hc'
    refine ⟨?_,?_,?_⟩
    · exact ha'.trans (by nlinarith [mul_le_mul_of_nonneg_right h2A hnonneg])
    · exact hb'.trans (by nlinarith [mul_le_mul_of_nonneg_right h2A hnonneg])
    · exact hc'.trans (by nlinarith [mul_le_mul_of_nonneg_right hTval hnonneg])
  obtain ⟨hder,hderH⟩ := costaGTBoundary_scaledFrameShear_first_order α hα ρ M hρ
    (hρle.trans (by norm_num)) hM f₁ f₂ df₁ df₂ p dp hfields hfieldsH
  have hg₁ : g₁ = f₁ := by
    funext x
    exact congrArg Prod.fst (hcoords (f x))
  have hg₂ : g₂ = (fun x => f₂ x-p x*f₁ x) := by
    funext x
    change (costaBoundaryProjectionVectorCoordinates γ t₀ (f x)).2 -
      p x*(costaBoundaryProjectionVectorCoordinates γ t₀ (f x)).1 = _
    rw [hcoords (f x)]
  let dg₂ : ℝ → ℝ := fun x => df₂ x-(dp x*f₁ x+p x*df₁ x)
  refine ⟨df₁,dg₂,?_,?_⟩
  · intro x hx
    obtain ⟨hdg,hd1,hd2⟩ := hder x hx
    have hdg₁ : HasDerivAt g₁ (df₁ x) x := by rw [hg₁]; exact (h1 x hx).1
    have hdg₂ : HasDerivAt g₂ (dg₂ x) x := by rw [hg₂]; exact hdg
    refine ⟨hdg₁,hdg₂,?_,?_⟩
    · exact hd1.trans (by dsimp [C]; nlinarith [sq_nonneg M])
    · exact hd2.trans (by dsimp [C]; nlinarith [sq_nonneg M])
  · intro x hx w hw
    obtain ⟨ha',hb'⟩ := hderH x hx w hw
    have hpos : 0 ≤ ρ*ρ^(α:ℝ)*|x-w|^(α:ℝ) := by positivity
    have hMC : M+4*M^2 ≤ C := by dsimp [C]; linarith
    exact ⟨ha'.trans (by nlinarith [mul_le_mul_of_nonneg_right hMC hpos]),
      hb'.trans (by nlinarith [mul_le_mul_of_nonneg_right hMC hpos])⟩

end SteklovLean.Costa

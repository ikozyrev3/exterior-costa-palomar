module

public import SteklovLean.Costa.FlowHeightFlatHolder
public import SteklovLean.Costa.MeridianActualChartThirdDerivative

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace CostaChallenge
end CostaChallenge

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric
open scoped NNReal
set_option maxHeartbeats 4000000


/-- After dividing by the hole scale, chart acceleration has a uniform
Hölder modulus and pointwise bound proportional to ρ². -/
theorem costaActualGTChart_forwardAcceleration_normalized_bounds
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ C : ℝ≥0, ∃ e > 0, ∀ s (hs : 0 < s), s < e →
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K),
      let ψ := costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart
      let A := fun a => s⁻¹ • iteratedFDeriv ℝ 2 ψ a
      (∀ a ∈ costaGTOuterHalfSquare, ‖A a‖ ≤ (128/Real.pi)*W.rho^2) ∧
      HolderOnWith (C * (Real.toNNReal W.rho)^2) α A costaGTOuterHalfSquare := by
  obtain ⟨C,e,he,hholder⟩ := costaActualGTChartAssembly_acceleration_uniform_holder H α hα K
  refine ⟨C,e,he,?_⟩
  intro s hs hse u t₀ W ψ A
  have hρ := W.rho_pos
  constructor
  · intro a ha
    have hd (v w : CostaGTPlane) :
        ‖iteratedFDeriv ℝ 2 ψ a ![v,w]‖ ≤ (128/Real.pi)*s*W.rho^2*‖v‖*‖w‖ :=
      costaGTPhysicalArticleMap_iteratedFDeriv_two_apply_norm_le s hs W.rho hρ W.rho_le
        W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.speed_upper W.acceleration_bound a ha v w
    have hn : ‖iteratedFDeriv ℝ 2 ψ a‖ ≤ (128/Real.pi)*s*W.rho^2 := by
      apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
      intro m
      have hm : ![m 0,m 1] = m := by funext i; fin_cases i <;> rfl
      rw [← hm]
      simpa [Fin.prod_univ_two,mul_assoc] using hd (m 0) (m 1)
    change ‖s⁻¹ • iteratedFDeriv ℝ 2 ψ a‖ ≤ _
    calc
      _ ≤ ‖s⁻¹‖ * ‖iteratedFDeriv ℝ 2 ψ a‖ := ContinuousMultilinearMap.opNorm_smul_le _ _
      _ ≤ s⁻¹ * ((128/Real.pi)*s*W.rho^2) := by
        rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
        exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr hs).le
      _ = _ := by field_simp [ne_of_gt hs]
  · have hh := hholder s hs hse u t₀ W
    have hcn : 0 ≤ (C : ℝ)*s*W.rho^2 := by positivity
    have hρcoe : (Real.toNNReal W.rho : ℝ) = W.rho := Real.coe_toNNReal _ hρ.le
    have hscoe : (Real.toNNReal s : ℝ) = s := Real.coe_toNNReal _ hs.le
    have hscaled : HolderOnWith (Real.toNNReal ((C : ℝ)*W.rho^2)) α A costaGTOuterHalfSquare := by
      apply costaHolderOnWith_of_dist_bound
      intro a ha b hb
      have hd := hh.dist_le ha hb
      rw [NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_pow,hscoe,hρcoe] at hd
      change dist (s⁻¹ • iteratedFDeriv ℝ 2 ψ a) (s⁻¹ • iteratedFDeriv ℝ 2 ψ b) ≤ _
      have hscl : dist (s⁻¹ • iteratedFDeriv ℝ 2 ψ a) (s⁻¹ • iteratedFDeriv ℝ 2 ψ b) =
          s⁻¹ * dist (iteratedFDeriv ℝ 2 ψ a) (iteratedFDeriv ℝ 2 ψ b) :=
        (dist_smul₀ (s⁻¹) (iteratedFDeriv ℝ 2 ψ a) (iteratedFDeriv ℝ 2 ψ b)).trans (by rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)])
      rw [hscl]
      calc
        _ ≤ s⁻¹ * (((C : ℝ)*s*W.rho^2)*dist a b ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hd (inv_pos.mpr hs).le
        _ = ((C : ℝ)*W.rho^2)*dist a b ^ (α : ℝ) := by field_simp [ne_of_gt hs]
    convert hscaled using 1
    apply NNReal.eq
    simp only [NNReal.coe_mul,NNReal.coe_pow,hρcoe,Real.coe_toNNReal _ (by positivity : 0 ≤ (C:ℝ)*W.rho^2)]

end SteklovLean.Costa

module

public import SteklovLean.Costa.MeridianChartBoundaryReading
public import SteklovLean.Costa.MeridianChartNormalizedInverse

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold
open scoped NNReal ENNReal Topology Manifold
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- A cubic physical boundary correction pulls back to a quadratic correction
of the normalized GT oblique direction, in both norm and Hölder modulus. -/
theorem costaActualGTChart_scaledObliqueCorrection_holder
    (H : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0) (hα : α ≤ 1)
    (K : CostaGTFlatObliqueControls) :
    ∃ e > 0, ∀ s (hs : 0 < s), s < e → ∀ hr : s < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H s hs hr
      letI := costaExteriorChartedSpace_isManifold H s hs hr
      ∀ (u : CostaPhysicalHoleWeightedSource H s hs α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H s hs α u t₀ K)
        (B : ℝ) (_hB : 0 ≤ B) (g : C(CostaPhysicalHoleBoundary s,ℂ)),
        MemHolder α g → costaScaledHolderSize s α g ≤ B*s^3 →
      ∃ q : costaGTBoundaryInterval → CostaPhysicalHoleBoundary s,
      ∃ v : costaGTBoundaryInterval → CostaGTPlane,
        (∀ x, (q x).val = costaTorusProjection
          (costaGTPhysicalArticleMap W.gamma t₀ s W.rho W.chart (x.val,0))) ∧
        (∀ x, ∀ hx : (x.val,0) ∈ costaGTOuterHalfSquare,
          let E := costaGTPhysicalArticleMap_fderivEquiv s hs W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound (x.val,0) hx
          v x = W.rho • E.symm (g (q x))) ∧
        (∀ x, ‖v x‖ ≤ (4*Real.pi*B)*s^2) ∧
        HolderOnWith (Real.toNNReal ((260*Real.pi*B)*s^2)) α v Set.univ := by
  obtain ⟨e,he,hread⟩ := costaActualGTChart_boundaryReading_lipschitz H α K
  refine ⟨e,he,?_⟩
  intro s hs hse hr
  letI := costaExteriorChartedSpace H s hs hr
  letI := costaExteriorChartedSpace_isManifold H s hs hr
  intro u t₀ W B hB g hg hsize
  obtain ⟨q,hq,hqlip⟩ := hread s hs hse hr u t₀ W
  obtain ⟨hgsup,hgholder⟩ := costaScaledBoundaryData_reading_holder s hs α B q hqlip g hg hsize
  obtain ⟨R,hRspec,hRbound,hRlip⟩ := costaActualGTChart_normalizedInverse_lipschitz H α K s hs u t₀ W
  have hsq (x : costaGTBoundaryInterval) : (x.val,0) ∈ costaGTOuterHalfSquare := by
    change x.val ∈ Icc (-(1/32:ℝ)) (1/32) ∧ (0:ℝ) ∈ Icc (-(1/32:ℝ)) 0
    exact ⟨x.property,by norm_num⟩
  have hdiam : ∀ p ∈ costaGTOuterHalfSquare, ∀ q ∈ costaGTOuterHalfSquare, edist p q ≤ 1 := by
    intro p hp q hq
    rw [edist_dist,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (costaGTOuterHalfSquare_diameter p hp q hq)
  have hRholder : HolderOnWith (Real.toNNReal (256*Real.pi)) α R costaGTOuterHalfSquare := by
    simpa using hRlip.holderOnWith.of_le hdiam hα
  have hdxy (x y : costaGTBoundaryInterval) :
      dist ((x.val,0) : CostaGTPlane) (y.val,0) = dist x y := by
    simp [Prod.dist_eq,Subtype.dist_eq]
  have hRdiff (x y : costaGTBoundaryInterval) :
      ‖R (x.val,0) - R (y.val,0)‖ ≤ (256*Real.pi) * dist x y ^ (α : ℝ) := by
    have hh := hRholder.dist_le (hsq x) (hsq y)
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 256*Real.pi)] at hh
    rw [hdxy x y] at hh
    simpa only [dist_eq_norm] using hh
  have hgdiff (x y : costaGTBoundaryInterval) :
      ‖g (q x) - g (q y)‖ ≤ (B*s^3) * dist x y ^ (α : ℝ) := by
    have hh := hgholder.dist_le (Set.mem_univ x) (Set.mem_univ y)
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ B*s^3)] at hh
    simpa [dist_eq_norm] using hh
  let v : costaGTBoundaryInterval → CostaGTPlane :=
    fun x => s⁻¹ • R (x.val,0) (g (q x))
  refine ⟨q,v,hq,?_,?_,?_⟩
  · intro x hx E
    change s⁻¹ • R (x.val,0) (g (q x)) = _
    rw [hRspec (x.val,0) hx]
    simp only [smul_apply,smul_smul]
    congr 1
    field_simp [ne_of_gt hs]
  · intro x
    have hh := (R (x.val,0)).le_opNorm (g (q x))
    have ht := mul_le_mul (hRbound (x.val,0) (hsq x)) (hgsup x) (norm_nonneg _)
      (by positivity : 0 ≤ 4*Real.pi)
    change ‖s⁻¹ • R (x.val,0) (g (q x))‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    calc
      _ ≤ s⁻¹ * ((4*Real.pi) * (B*s^3)) :=
        mul_le_mul_of_nonneg_left (hh.trans ht) (inv_pos.mpr hs).le
      _ = (4*Real.pi*B)*s^2 := by field_simp [ne_of_gt hs]
  · apply costaHolderOnWith_of_dist_bound
    intro x _ y _
    have hdecomp : R (x.val,0) (g (q x)) - R (y.val,0) (g (q y)) =
        (R (x.val,0) - R (y.val,0)) (g (q x)) + R (y.val,0) (g (q x)-g (q y)) := by
      simp only [sub_apply,map_sub]
      abel
    have hpos : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    have hprod : ‖R (x.val,0) (g (q x)) - R (y.val,0) (g (q y))‖ ≤
        ((260*Real.pi*B)*s^3) * dist x y ^ (α : ℝ) := by
      rw [hdecomp]
      calc
        _ ≤ ‖(R (x.val,0) - R (y.val,0)) (g (q x))‖ +
            ‖R (y.val,0) (g (q x)-g (q y))‖ := norm_add_le _ _
        _ ≤ ‖R (x.val,0) - R (y.val,0)‖ * ‖g (q x)‖ +
            ‖R (y.val,0)‖ * ‖g (q x)-g (q y)‖ := by
          exact add_le_add ((R (x.val,0) - R (y.val,0)).le_opNorm _)
            ((R (y.val,0)).le_opNorm _)
        _ ≤ ((256*Real.pi) * dist x y ^ (α : ℝ)) * (B*s^3) +
            (4*Real.pi) * ((B*s^3) * dist x y ^ (α : ℝ)) := by
          exact add_le_add
            (mul_le_mul (hRdiff x y) (hgsup x) (norm_nonneg _) (by positivity))
            (mul_le_mul (hRbound (y.val,0) (hsq y)) (hgdiff x y) (norm_nonneg _) (by positivity))
        _ = _ := by ring
    change dist (s⁻¹ • R (x.val,0) (g (q x)))
      (s⁻¹ • R (y.val,0) (g (q y))) ≤ _
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),dist_eq_norm]
    calc
      _ ≤ s⁻¹ * (((260*Real.pi*B)*s^3) * dist x y ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (inv_pos.mpr hs).le
      _ = ((260*Real.pi*B)*s^2) * dist x y ^ (α : ℝ) := by field_simp [ne_of_gt hs]

end SteklovLean.Costa

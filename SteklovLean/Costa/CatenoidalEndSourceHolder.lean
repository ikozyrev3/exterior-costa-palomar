module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import SteklovLean.Costa.CatenoidHorizontal
public import SteklovLean.Costa.HolderHessianNearField
public import SteklovLean.Costa.WeightedPlanarEndJet

@[expose] public section

/-! Actual weighted-source Hessian control on the two Costa catenoidal ends. -/

noncomputable section
namespace SteklovLean.Costa

open Filter Metric
open Complex
open scoped Topology ContDiff NNReal ComplexConjugate
set_option maxHeartbeats 1000000

/-- The original torus parameter corresponding to the compactified lower
catenoidal graph coordinate. -/
def costaLowerCatenoidalEndParameter (y : ℂ) : ℂ :=
  1 / 2 + costaHalfInversionChart.symm
    (costaCatenoidHorizontalScale * conj y)

/-- The upper parameter uses the article's negative quarter turn. -/
def costaUpperCatenoidalEndParameter (y : ℂ) : ℂ :=
  Complex.I * costaLowerCatenoidalEndParameter (-Complex.I * y)

theorem costaHalfEnd_projection_ne_saddle :
    costaTorusProjection (1 / 2 : ℂ) ≠ costaTorusProjection omega := by
  intro h
  have hmem : (1 / 2 : ℂ) - omega ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp h
  have hneg : omega - (1 / 2 : ℂ) ∈ squareLattice := by
    convert squareLattice.neg_mem hmem using 1 <;> ring
  have hhalf : Complex.I / 2 ∈ squareLattice := by
    have he : omega - (1 / 2 : ℂ) = Complex.I / 2 := by
      unfold omega
      ring
    rw [he] at hneg
    exact hneg
  exact squarePeriods.ω₂_div_two_notMem_lattice hhalf

theorem costaUpperHalfEnd_projection_ne_saddle :
    costaTorusProjection (Complex.I / 2) ≠ costaTorusProjection omega := by
  intro h
  have hmem : (Complex.I / 2 : ℂ) - omega ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp h
  have hneg : omega - Complex.I / 2 ∈ squareLattice := by
    convert squareLattice.neg_mem hmem using 1 <;> ring
  have he : omega - Complex.I / 2 = 1 / 2 := by
    unfold omega
    ring
  rw [he] at hneg
  exact squarePeriods.ω₁_div_two_notMem_lattice hneg

theorem costaLowerCatenoidalEndParameter_contDiffAt_zero :
    ContDiffAt ℝ ∞ costaLowerCatenoidalEndParameter 0 := by
  have harg : ContDiffAt ℝ ∞
      (fun y : ℂ => costaCatenoidHorizontalScale * conj y) 0 := by
    exact contDiffAt_const.mul Complex.conjCLE.contDiff.contDiffAt
  have hchart : ContDiffAt ℝ ∞
      (costaHalfInversionChart.symm : ℂ → ℂ) 0 :=
    contDiffAt_costaHalfInversionChart_symm
  have harg0 : costaCatenoidHorizontalScale * conj (0 : ℂ) = 0 := by simp
  have hchart' : ContDiffAt ℝ ∞
      (costaHalfInversionChart.symm : ℂ → ℂ)
      (costaCatenoidHorizontalScale * conj (0 : ℂ)) := by
    rw [harg0]
    exact hchart
  have hcomp : ContDiffAt ℝ ∞
      (costaHalfInversionChart.symm ∘
        (fun y : ℂ => costaCatenoidHorizontalScale * conj y)) 0 :=
    ContDiffAt.comp (f := fun y : ℂ => costaCatenoidHorizontalScale * conj y)
      (g := (costaHalfInversionChart.symm : ℂ → ℂ)) (x := 0) hchart' harg
  change ContDiffAt ℝ ∞
    (fun y : ℂ => (1 / 2 : ℂ) +
      costaHalfInversionChart.symm
        (costaCatenoidHorizontalScale * conj y)) 0
  simpa only [Function.comp_apply] using contDiffAt_const.add hcomp

theorem costaUpperCatenoidalEndParameter_contDiffAt_zero :
    ContDiffAt ℝ ∞ costaUpperCatenoidalEndParameter 0 := by
  have hrot : ContDiffAt ℝ ∞ (fun y : ℂ => -Complex.I * y) 0 := by
    fun_prop
  have hlowerAt : ContDiffAt ℝ ∞ costaLowerCatenoidalEndParameter
      (-Complex.I * (0 : ℂ)) := by
    simpa using costaLowerCatenoidalEndParameter_contDiffAt_zero
  have hlower : ContDiffAt ℝ ∞
      (fun y : ℂ => costaLowerCatenoidalEndParameter (-Complex.I * y)) 0 := by
    convert ContDiffAt.comp (f := fun y : ℂ => -Complex.I * y)
      (g := costaLowerCatenoidalEndParameter) (x := 0) hlowerAt hrot using 1
    ext y
    simp
  change ContDiffAt ℝ ∞
    (fun y : ℂ => Complex.I * costaLowerCatenoidalEndParameter (-Complex.I * y)) 0
  exact contDiffAt_const.mul hlower

theorem costaLowerCatenoidalEndParameter_zero :
    costaLowerCatenoidalEndParameter 0 = 1 / 2 := by
  simp [costaLowerCatenoidalEndParameter, costaHalfInversionChart_symm_zero]

theorem costaUpperCatenoidalEndParameter_zero :
    costaUpperCatenoidalEndParameter 0 = Complex.I / 2 := by
  simp [costaUpperCatenoidalEndParameter,
    costaLowerCatenoidalEndParameter_zero]
  ring

theorem exists_costaCatenoidalEndSourceChart_data
    (endParameter : ℂ → ℂ)
    (hparameter : ContDiffAt ℝ 2 endParameter 0)
    (hpoint : costaTorusProjection (endParameter 0) ≠ costaTorusProjection omega)
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ c K : ℝ), 0 < ρ ∧ 0 < ε₀ ∧ 0 < c ∧ 0 ≤ K ∧
      ∀ ε (_hε : 0 < ε), ε < ε₀ →
        ∃ q : C(Metric.closedBall (0 : ℂ) ρ, CostaPhysicalHoleCarrier ε),
          LipschitzWith (Real.toNNReal K) q ∧
          (∀ x, c ≤ costaPhysicalHoleWeight hHM ε (q x)) ∧
          (∀ x y, x ≠ y →
            dist (q x) (q y) < costaPhysicalHoleWeight hHM ε (q x) / (8 * Real.pi)) ∧
          (∀ x, (q x).val ∈ interior (costaPhysicalHoleDomain ε)) ∧
          (∀ x, (q x).val = costaTorusProjection (endParameter x)) := by
  let θ : ℂ → ℝ := fun y =>
    costaInvariantTorusSaddleScale (costaTorusProjection (endParameter y))
  let θ₀ : ℝ := θ 0
  have hθ₀ : 0 < θ₀ := by
    dsimp [θ, θ₀]
    exact costaInvariantTorusSaddleScale_pos _ hpoint
  have hθcont : ContinuousAt θ 0 :=
    costaInvariantTorusSaddleScale_continuous.continuousAt.comp
      (isCoveringMap_costaTorusProjection.continuous.continuousAt.comp
        hparameter.continuousAt)
  have hθev : ∀ᶠ y in 𝓝 (0 : ℂ), θ₀ / 2 < θ y := by
    have hhalf : θ₀ / 2 < θ 0 := by rw [show θ 0 = θ₀ by rfl]; linarith
    exact hθcont.eventually (Ioi_mem_nhds hhalf)
  have hparameterC1 : ContDiffAt ℝ 1 endParameter 0 :=
    hparameter.of_le (by norm_num)
  obtain ⟨K₀, S, hS, hLip⟩ := hparameterC1.exists_lipschitzOnWith
  let N : Set ℂ := S ∩ {y | θ₀ / 2 < θ y}
  have hN : N ∈ 𝓝 (0 : ℂ) := inter_mem hS hθev
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  let ε₀ : ℝ := θ₀ / 2
  let c : ℝ := min ε₀ (3 * costaArticleScaleRadius hHM)
  let K : ℝ := K₀
  let ρ : ℝ := min (r / 2) (c / (64 * Real.pi * (K + 1)))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min hε₀ (by positivity [costaArticleScaleRadius_pos hHM])
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (by linarith) (by positivity)
  have hρr : ρ < r := by
    have hρr' : ρ ≤ r / 2 := by dsimp [ρ]; exact min_le_left _ _
    linarith
  have hρc : ρ ≤ c / (64 * Real.pi * (K + 1)) := by
    dsimp [ρ]
    exact min_le_right _ _
  have hsmall : K * (2 * ρ) < c / (8 * Real.pi) := by
    have hstep : K * (2 * ρ) ≤ K *
        (2 * (c / (64 * Real.pi * (K + 1)))) :=
      mul_le_mul_of_nonneg_left (by linarith : 2 * ρ ≤
        2 * (c / (64 * Real.pi * (K + 1)))) hK
    have hratio : K / (K + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < K + 1)).2
      linarith
    have hbound : K * (2 * (c / (64 * Real.pi * (K + 1)))) ≤
        c / (32 * Real.pi) := by
      calc
        K * (2 * (c / (64 * Real.pi * (K + 1)))) =
            c / (32 * Real.pi) * (K / (K + 1)) := by field_simp; ring
        _ ≤ c / (32 * Real.pi) :=
          mul_le_of_le_one_right (by positivity) hratio
    have hquarter : c / (32 * Real.pi) < c / (8 * Real.pi) := by
      have hp : 0 < c / (8 * Real.pi) := div_pos hc (by positivity)
      calc
        c / (32 * Real.pi) = (1 / 4 : ℝ) * (c / (8 * Real.pi)) := by field_simp; ring
        _ < 1 * (c / (8 * Real.pi)) :=
          mul_lt_mul_of_pos_right (by norm_num) hp
        _ = c / (8 * Real.pi) := by ring
    exact lt_of_le_of_lt (hstep.trans hbound) hquarter
  refine ⟨ρ, ε₀, c, K, hρ, hε₀, hc, hK, ?_⟩
  intro ε hε hεsmall
  have hεsmall' : ε < θ₀ / 2 := by simpa [ε₀] using hεsmall
  let D := Metric.closedBall (0 : ℂ) ρ
  letI : CompactSpace D := isCompact_iff_compactSpace.mp
    (isCompact_closedBall (0 : ℂ) ρ)
  have hxball (x : D) : (x : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    change dist (x : ℂ) 0 < r
    have hx : dist (x : ℂ) 0 ≤ ρ := by
      exact Metric.mem_closedBall.mp (show
        (x : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ from x.property)
    exact lt_of_le_of_lt hx hρr
  have hxN (x : D) : (x : ℂ) ∈ N := hball (hxball x)
  have hxS (x : D) : (x : ℂ) ∈ S := (hxN x).1
  have hθx (x : D) : ε₀ < θ x := by
    exact (hxN x).2
  have hdomain (x : D) :
      costaTorusProjection (endParameter x) ∈ costaPhysicalHoleDomain ε := by
    change ε ≤ θ x
    exact le_trans (le_of_lt hεsmall') (le_of_lt (hθx x))
  have hparameterLip : LipschitzWith (Real.toNNReal K)
      (fun x : D => endParameter (x : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hLip.dist_le_mul (x : ℂ) (hxS x) (y : ℂ) (hxS y)
    simpa [K, Subtype.dist_eq, Real.coe_toNNReal K hK] using h
  have hbase : Continuous (fun x : D =>
      costaTorusProjection (endParameter (x : ℂ))) :=
    isCoveringMap_costaTorusProjection.continuous.comp
      hparameterLip.continuous
  let q : C(D, CostaPhysicalHoleCarrier ε) :=
    ⟨fun x => ⟨costaTorusProjection (endParameter x), hdomain x⟩,
      hbase.subtype_mk hdomain⟩
  have hqLip : LipschitzWith (Real.toNNReal K) q := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (costaTorusProjection (endParameter (x : ℂ)))
      (costaTorusProjection (endParameter (y : ℂ))) ≤
        (Real.toNNReal K : ℝ) * dist x y
    calc
      _ ≤ 1 * dist (endParameter (x : ℂ)) (endParameter (y : ℂ)) :=
        costaTorusProjection_lipschitz.dist_le_mul _ _
      _ = dist (endParameter (x : ℂ)) (endParameter (y : ℂ)) := by norm_num
      _ ≤ (Real.toNNReal K : ℝ) * dist x y := hparameterLip.dist_le_mul x y
  have hweight (x : D) : c ≤ costaPhysicalHoleWeight hHM ε (q x) := by
    change c ≤ costaArticleSaddleWeight hHM
      (costaTorusProjection (endParameter (x : ℂ)))
    change c ≤ costaScaleProfile (costaArticleScaleRadius hHM)
      (costaArticleScaleRadius_pos hHM) (θ (x : ℂ))
    have hthetaLower : θ₀ / 2 ≤ θ (x : ℂ) := le_of_lt (hθx x)
    have hcTheta : c ≤ θ (x : ℂ) := by
      dsimp [c, ε₀]
      exact (min_le_left _ _).trans hthetaLower
    have hcCap : c ≤ 3 * costaArticleScaleRadius hHM := by
      dsimp [c]
      exact min_le_right _ _
    have hcMin : c ≤ min (θ (x : ℂ)) (3 * costaArticleScaleRadius hHM) :=
      le_min hcTheta hcCap
    have hθnonneg : 0 ≤ θ (x : ℂ) := by
      dsimp [θ]
      exact (costaInvariantTorusSaddleScale_bounds
        (costaTorusProjection (endParameter (x : ℂ)))).1
    exact hcMin.trans (costaScaleProfile_bounds (costaArticleScaleRadius hHM)
      (costaArticleScaleRadius_pos hHM) (θ (x : ℂ)) hθnonneg).1
  have hlocal (x y : D) (hxy : x ≠ y) :
      dist (q x) (q y) < costaPhysicalHoleWeight hHM ε (q x) / (8 * Real.pi) := by
    have hdist : dist (q x) (q y) ≤ K * (2 * ρ) := by
      calc
        dist (q x) (q y) ≤ K * dist x y := by
          simpa only [Real.coe_toNNReal K hK] using hqLip.dist_le_mul x y
        _ ≤ K * (2 * ρ) := by
          apply mul_le_mul_of_nonneg_left _ hK
          calc
            dist x y ≤ ‖(x : ℂ)‖ + ‖(y : ℂ)‖ := by
              rw [Subtype.dist_eq, dist_eq_norm]
              exact norm_sub_le _ _
            _ ≤ ρ + ρ := by
              exact add_le_add
                (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp x.property)
                (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp y.property)
            _ = 2 * ρ := by ring
    have hweightpos : 0 < costaPhysicalHoleWeight hHM ε (q x) :=
      costaPhysicalHoleWeight_pos hHM ε hε (q x)
    have hweightLower : c / (8 * Real.pi) ≤
        costaPhysicalHoleWeight hHM ε (q x) / (8 * Real.pi) :=
      div_le_div_of_nonneg_right (hweight x) (by positivity)
    exact hdist.trans_lt (lt_of_lt_of_le hsmall hweightLower)
  have hinterior (x : D) :
      (q x).val ∈ interior (costaPhysicalHoleDomain ε) := by
    have hopen : IsOpen {z : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale z} :=
      isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
    have hmem : (q x).val ∈ {z : CostaParameterTorus |
        ε < costaInvariantTorusSaddleScale z} := by
      change ε < θ x
      exact lt_of_lt_of_le hεsmall' (le_of_lt (hθx x))
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset (hopen.mem_nhds hmem) (by
      intro z hz
      change ε ≤ costaInvariantTorusSaddleScale z
      exact hz.le)
  have hqval (x : D) : (q x).val =
      costaTorusProjection (endParameter (x : ℂ)) := rfl
  exact ⟨q, hqLip, hweight, hlocal, hinterior, hqval⟩

/-- On one fixed compactified disk at the genuine lower catenoidal end, the
article weighted source Hessian pulls back to a Hölder field with uniform
chart and weight constants. The actual torus carrier and strict hole interior
are retained in the witness. -/
theorem costaLowerCatenoidalEndWeightedSource_hessian_holder
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ c K : ℝ), 0 < ρ ∧ 0 < ε₀ ∧ 0 < c ∧ 0 ≤ K ∧
      ∀ ε (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ q : C(Metric.closedBall (0 : ℂ) ρ, CostaPhysicalHoleCarrier ε),
            (∀ x, c ≤ costaPhysicalHoleWeight hHM ε (q x)) ∧
            (∀ x, (q x).val ∈ interior (costaPhysicalHoleDomain ε)) ∧
            (∀ x, (q x).val = costaTorusProjection
              (costaLowerCatenoidalEndParameter x)) ∧
            HolderWith (Real.toNNReal
              (‖u‖ / c ^ (1 + (α : ℝ)) * K ^ (α : ℝ))) α
              (fun x => scaledLocalHolderToContinuous α
                (costaPhysicalHoleWeight hHM ε)
                (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 (q x)) := by
  obtain ⟨ρ, ε₀, c, K, hρ, hε₀, hc, hK, hdata⟩ :=
    have hpoint : costaTorusProjection (costaLowerCatenoidalEndParameter 0) ≠
        costaTorusProjection omega := by
      rw [costaLowerCatenoidalEndParameter_zero]
      exact costaHalfEnd_projection_ne_saddle
    exists_costaCatenoidalEndSourceChart_data
      costaLowerCatenoidalEndParameter
      (costaLowerCatenoidalEndParameter_contDiffAt_zero.of_le (by norm_num))
      hpoint hHM
  refine ⟨ρ, ε₀, c, K, hρ, hε₀, hc, hK, ?_⟩
  intro ε hε hεsmall α u
  obtain ⟨q, hqLip, hweight, hlocal, hinterior, hqval⟩ := hdata ε hε hεsmall
  have hH := costaWeightedSourceHessian_pullback_holderWith
    hHM ε hε α u q (Real.toNNReal K) hqLip c hc hweight hlocal
  exact ⟨q, hweight, hinterior, hqval, by
    simpa [Real.coe_toNNReal K hK] using hH⟩

/-- The upper catenoidal source chart has the same uniform Hessian control;
the half-period is distinct from the saddle and the quarter-turn is explicit. -/
theorem costaUpperCatenoidalEndWeightedSource_hessian_holder
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ (ρ ε₀ c K : ℝ), 0 < ρ ∧ 0 < ε₀ ∧ 0 < c ∧ 0 ≤ K ∧
      ∀ ε (hε : 0 < ε), ε < ε₀ →
        ∀ (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
          ∃ q : C(Metric.closedBall (0 : ℂ) ρ, CostaPhysicalHoleCarrier ε),
            (∀ x, c ≤ costaPhysicalHoleWeight hHM ε (q x)) ∧
            (∀ x, (q x).val ∈ interior (costaPhysicalHoleDomain ε)) ∧
            (∀ x, (q x).val = costaTorusProjection
              (costaUpperCatenoidalEndParameter x)) ∧
            HolderWith (Real.toNNReal
              (‖u‖ / c ^ (1 + (α : ℝ)) * K ^ (α : ℝ))) α
              (fun x => scaledLocalHolderToContinuous α
                (costaPhysicalHoleWeight hHM ε)
                (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 (q x)) := by
  obtain ⟨ρ, ε₀, c, K, hρ, hε₀, hc, hK, hdata⟩ :=
    have hpoint : costaTorusProjection (costaUpperCatenoidalEndParameter 0) ≠
        costaTorusProjection omega := by
      rw [costaUpperCatenoidalEndParameter_zero]
      exact costaUpperHalfEnd_projection_ne_saddle
    exists_costaCatenoidalEndSourceChart_data
      costaUpperCatenoidalEndParameter
      (costaUpperCatenoidalEndParameter_contDiffAt_zero.of_le (by norm_num))
      hpoint hHM
  refine ⟨ρ, ε₀, c, K, hρ, hε₀, hc, hK, ?_⟩
  intro ε hε hεsmall α u
  obtain ⟨q, hqLip, hweight, hlocal, hinterior, hqval⟩ := hdata ε hε hεsmall
  have hH := costaWeightedSourceHessian_pullback_holderWith
    hHM ε hε α u q (Real.toNNReal K) hqLip c hc hweight hlocal
  exact ⟨q, hweight, hinterior, hqval, by
    simpa [Real.coe_toNNReal K hK] using hH⟩

end SteklovLean.Costa

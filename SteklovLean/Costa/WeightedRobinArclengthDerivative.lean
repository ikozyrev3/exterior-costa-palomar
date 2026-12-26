module

public import SteklovLean.Costa.WeightedNormalArclengthDerivative

@[expose] public section

/-! Product and sum rules give the exact induced-normal and Robin arclength
formulas on the actual physical boundary for the full weighted source. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
namespace SteklovLean.Costa
open Manifold
open scoped Topology ContDiff Manifold NNReal

section Rules
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ M]

lemma scalarFieldDerivative_mul_rule
    (V : (p : M) → TangentSpace 𝓘(ℝ, ℝ) p) (f g : M → ℝ) (q : M)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f q)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g q) :
    scalarFieldDerivative V (fun p => f p * g p) q =
      scalarFieldDerivative V f q * g q + f q * scalarFieldDerivative V g q := by
  have he := congrArg (fun A => A (V q)) (mvfderiv_mul hf hg)
  change scalarFieldDerivative V (fun p => f p * g p) q =
    f q * scalarFieldDerivative V g q + g q * scalarFieldDerivative V f q at he
  exact he.trans (by ring)

lemma scalarFieldDerivative_add_rule
    (V : (p : M) → TangentSpace 𝓘(ℝ, ℝ) p) (f g : M → ℝ) (q : M)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f q)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g q) :
    scalarFieldDerivative V (fun p => f p + g p) q =
      scalarFieldDerivative V f q + scalarFieldDerivative V g q := by
  exact congrArg (fun A => A (V q)) (mvfderiv_add hf hg)

lemma scalarFieldDerivative_const_mul_rule
    (V : (p : M) → TangentSpace 𝓘(ℝ, ℝ) p) (a : ℝ) (f : M → ℝ) (q : M)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f q) :
    scalarFieldDerivative V (fun p => a * f p) q = a * scalarFieldDerivative V f q := by
  have he := scalarFieldDerivative_mul_rule V (fun _ => a) f q mdifferentiableAt_const hf
  simpa only [scalarFieldDerivative, mvfderiv_const, zero_apply,
    zero_mul, zero_add] using he

end Rules

lemma costa_exists_weighted_Robin_arclength_formula_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρle : ρ ≤ costaBoundaryNormalRadius hHM,
      ∀ (ε : ℝ) (hε : 0 < ε) (hερ : ε < ρ) (α : ℝ≥0)
        (u : CostaPhysicalHoleWeightedSource hHM ε hε α),
        let hεnormal := hερ.trans_le hρle
        let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
        let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
        ∀ q : CostaPhysicalHoleBoundary ε,
          let J := scaledLocalHolderToContinuous α (costaPhysicalHoleWeight hHM ε)
              (costaPhysicalHoleWeight_pos hHM ε hε) u.val.2.2 (costaPhysicalBoundaryToHole ε q)
              (complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q))
              (costaBoundaryFlatOutwardNormal ε q) +
            costaWeightedSourceBoundaryGradient hHM ε hε α u q
              (mvfderiv 𝓘(ℝ, ℝ) (costaBoundaryFlatOutwardNormal ε) q
                (costaBoundaryCanonicalTangent hHM ε hε hεnormal q))
          let L := costaBoundaryArclengthDerivative hHM ε hε hεnormal
              (costaBoundaryConormalScale hHM ε hεatlas) q *
              costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u q +
            costaBoundaryConormalScale hHM ε hεatlas q * J
          costaBoundaryArclengthDerivative hHM ε hε hεnormal
            (costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α u) q = L ∧
          costaBoundaryArclengthDerivative hHM ε hε hεnormal
            (costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u) q = L +
            ε⁻¹ * costaWeightedSourceBoundaryGradient hHM ε hε α u q
              (complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q)) := by
  obtain ⟨ρf, hρf, hfle, hflat⟩ := costa_exists_weighted_flat_normal_arclength_formula_radius hHM
  obtain ⟨ρb, hρb, hble, hbdy⟩ := costa_exists_weighted_boundary_differential_radius hHM
  obtain ⟨ρr, hρr, hrle, hreg⟩ := costa_exists_weighted_boundary_Robin_C1_radius hHM
  obtain ⟨ρv, hρv, hvle, hval⟩ := costa_exists_weighted_boundary_value_C2_radius hHM
  let ρ := min ρf (min ρb (min ρr ρv))
  have hρ : 0 < ρ := lt_min hρf (lt_min hρb (lt_min hρr hρv))
  have hρle : ρ ≤ costaBoundaryNormalRadius hHM := (min_le_left _ _).trans hfle
  refine ⟨ρ, hρ, hρle, ?_⟩
  intro ε hε hερ α u
  let hεnormal := hερ.trans_le hρle
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ∀ q : CostaPhysicalHoleBoundary ε, _
  intro q
  have hεf : ε < ρf := hερ.trans_le (min_le_left _ _)
  have hεb : ε < ρb := hερ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεr : ε < ρr := hερ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεv : ε < ρv := hερ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hregs := hreg ε hε hεr α u
  have hf := (hregs.1 q).mdifferentiableAt (by norm_num)
  have hm := ((contMDiff_costaBoundaryConormalScale hHM ε hε hεatlas) q).mdifferentiableAt (by simp)
  have hM := (hregs.2.1 q).mdifferentiableAt (by norm_num)
  have hv := ((hval ε hε hεv α u) q).mdifferentiableAt (by norm_num)
  let T := costaBoundaryCanonicalTangent hHM ε hε hεnormal
  have hmul := scalarFieldDerivative_mul_rule T (costaBoundaryConormalScale hHM ε hεatlas)
    (costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u) q hm hf
  change costaBoundaryArclengthDerivative hHM ε hε hεnormal
      (costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α u) q =
    costaBoundaryArclengthDerivative hHM ε hε hεnormal (costaBoundaryConormalScale hHM ε hεatlas) q *
      costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u q +
    costaBoundaryConormalScale hHM ε hεatlas q * costaBoundaryArclengthDerivative hHM ε hε hεnormal
      (costaWeightedSourceBoundaryFlatNormalReading hHM ε hε α u) q at hmul
  rw [hflat ε hε hεf α u q] at hmul
  have hsum := scalarFieldDerivative_add_rule T
    (costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α u)
    (fun p => ε⁻¹ * costaWeightedSourceBoundaryValue hHM ε hε α u p) q hM
    (mdifferentiableAt_const.mul hv)
  have hconst := scalarFieldDerivative_const_mul_rule T ε⁻¹
    (costaWeightedSourceBoundaryValue hHM ε hε α u) q hv
  rw [hconst] at hsum
  change costaBoundaryArclengthDerivative hHM ε hε hεnormal
      (costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u) q =
    costaBoundaryArclengthDerivative hHM ε hε hεnormal
      (costaWeightedSourceBoundaryMNormalReading hHM ε hε hεatlas α u) q +
    ε⁻¹ * costaBoundaryArclengthDerivative hHM ε hε hεnormal
      (costaWeightedSourceBoundaryValue hHM ε hε α u) q at hsum
  rw [hmul, (hbdy ε hε hεb α u q).2.1] at hsum
  exact ⟨hmul, hsum⟩

end SteklovLean.Costa

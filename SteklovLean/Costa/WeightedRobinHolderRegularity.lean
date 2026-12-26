module

public import SteklovLean.Costa.BoundaryGeometricDerivativeHolder
public import SteklovLean.Costa.CompactHolderProducts
public import SteklovLean.Costa.WeightedBoundaryHolderReadings
public import SteklovLean.Costa.WeightedRobinArclengthDerivative

@[expose] public section

/-! Full source Robin traces have the genuine C1 plus Holder arclength-
derivative function class on the actual physical boundary. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000
namespace SteklovLean.Costa
open Manifold
open scoped Topology ContDiff Manifold NNReal

lemma costa_exists_weighted_Robin_C1_Holder_radius
    (hHM : HoffmanMeeks1985CostaEmbeddedness) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ hρle : ρ ≤ costaBoundaryNormalRadius hHM,
      ∀ (ε : ℝ) (hε : 0 < ε) (hερ : ε < ρ) (α : ℝ≥0), α ≤ 1 →
        ∀ u : CostaPhysicalHoleWeightedSource hHM ε hε α,
        let hεnormal := hερ.trans_le hρle
        let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
        let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u) ∧
          MemHolder α (costaBoundaryArclengthDerivative hHM ε hε hεnormal
            (costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u)) := by
  obtain ⟨ρf, hρf, hfle, hformula⟩ := costa_exists_weighted_Robin_arclength_formula_radius hHM
  obtain ⟨ρg, hρg, hgrad⟩ := costa_exists_weighted_boundary_gradient_Holder_radius hHM
  obtain ⟨ρr, hρr, hrle, hreg⟩ := costa_exists_weighted_boundary_Robin_C1_radius hHM
  let ρ := min ρf (min ρg ρr)
  have hρ : 0 < ρ := lt_min hρf (lt_min hρg hρr)
  have hρle : ρ ≤ costaBoundaryNormalRadius hHM := (min_le_left _ _).trans hfle
  refine ⟨ρ, hρ, hρle, ?_⟩
  intro ε hε hερ α hα u
  let hεnormal := hερ.trans_le hρle
  let hεatlas := hεnormal.trans_le (costaBoundaryNormalRadius_le hHM)
  let : ChartedSpace ℝ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundaryChartedSpace hHM ε hε hεatlas
  let : IsManifold 𝓘(ℝ, ℝ) ∞ (CostaPhysicalHoleBoundary ε) := costaPhysicalBoundary_isManifold hHM ε hε hεatlas
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u) ∧ _
  have hεf : ε < ρf := hερ.trans_le (min_le_left _ _)
  have hεg : ε < ρg := hερ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεr : ε < ρr := hερ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨(hreg ε hε hεr α u).2.2, ?_⟩
  have hgfields := costaBoundary_geometric_fields_memHolder hHM ε hε hεnormal α hα
  have hgvars := costaBoundary_geometric_arclength_variations_memHolder hHM ε hε hεnormal α hα
  have hvarC1 := contMDiff_costaBoundary_geometric_arclength_variations hHM ε hε hεnormal
  let N : C(CostaPhysicalHoleBoundary ε, ℂ) := ⟨costaBoundaryFlatOutwardNormal ε,
    (contMDiff_costaBoundaryFlatOutwardNormal hHM ε hε hεnormal).continuous⟩
  let T : C(CostaPhysicalHoleBoundary ε, ℂ) :=
    ⟨fun q => complexCovectorUnitTangent (costaBoundaryFlatLevelCovector ε q),
      (contMDiff_costaBoundaryCanonicalFlatTangent hHM ε hε hεnormal).continuous⟩
  let m : C(CostaPhysicalHoleBoundary ε, ℝ) := ⟨costaBoundaryConormalScale hHM ε hεatlas,
    (contMDiff_costaBoundaryConormalScale hHM ε hε hεatlas).continuous⟩
  let Ns : C(CostaPhysicalHoleBoundary ε, ℂ) :=
    ⟨costaBoundaryNormalArclengthVariation hHM ε hε hεnormal, hvarC1.1.continuous⟩
  let ms : C(CostaPhysicalHoleBoundary ε, ℝ) :=
    ⟨costaBoundaryScaleArclengthVariation hHM ε hε hεnormal, hvarC1.2.continuous⟩
  let D := costaWeightedSourceBoundaryGradient hHM ε hε α u
  let H := costaWeightedSourceBoundaryHessian hHM ε hε α u
  have hD : MemHolder α D := hgrad ε hε hεg α α hα u
  have hH : MemHolder α H := costaWeightedSourceBoundaryHessian_memHolder hHM ε hε α u
  let HT : C(CostaPhysicalHoleBoundary ε, ℂ →L[ℝ] ℝ) :=
    ⟨fun q => H q (T q), H.continuous.clm_apply T.continuous⟩
  have hHT : MemHolder α HT := compactHolder_clm_apply_memHolder α H T hH hgfields.2.1
  let J1 : C(CostaPhysicalHoleBoundary ε, ℝ) :=
    ⟨fun q => HT q (N q), HT.continuous.clm_apply N.continuous⟩
  let J2 : C(CostaPhysicalHoleBoundary ε, ℝ) :=
    ⟨fun q => D q (Ns q), D.continuous.clm_apply Ns.continuous⟩
  have hJ1 : MemHolder α J1 := compactHolder_clm_apply_memHolder α HT N hHT hgfields.1
  have hJ2 : MemHolder α J2 := compactHolder_clm_apply_memHolder α D Ns hD hgvars.1
  let J := J1 + J2
  have hJ : MemHolder α J := hJ1.add hJ2
  let F : C(CostaPhysicalHoleBoundary ε, ℝ) :=
    ⟨fun q => D q (N q), D.continuous.clm_apply N.continuous⟩
  have hF : MemHolder α F := compactHolder_clm_apply_memHolder α D N hD hgfields.1
  let L := ms * F + m * J
  have hL : MemHolder α L :=
    (compactHolder_mul_memHolder α ms F hgvars.2 hF).add
      (compactHolder_mul_memHolder α m J hgfields.2.2 hJ)
  let U : C(CostaPhysicalHoleBoundary ε, ℝ) :=
    ⟨fun q => D q (T q), D.continuous.clm_apply T.continuous⟩
  have hU : MemHolder α U := compactHolder_clm_apply_memHolder α D T hD hgfields.2.1
  have heq : costaBoundaryArclengthDerivative hHM ε hε hεnormal
      (costaWeightedSourceBoundaryRobinReading hHM ε hε hεatlas α u) =
      (fun q => L q + ε⁻¹ * U q) := by
    funext q
    exact (hformula ε hε hεf α u q).2
  rw [heq]
  exact hL.add (hU.smul (c := ε⁻¹))

end SteklovLean.Costa

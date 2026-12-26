module

public import SteklovLean.Costa.ActualGTUniformProblemFamily
public import SteklovLean.Costa.BoundaryHessianActualChart

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter Metric Complex CostaChallenge
open scoped NNReal Topology ContDiff
set_option maxHeartbeats 8000000

/-- On the physical interior, the actual time-reading in the physical chart
is exactly ε times the normalized weighted-source chart reading. -/
theorem costaGTPhysicalTimeLocal_eq_scaled_weightedSource
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α)
    (γ : ℝ → ℂ) (t₀ ρ δ : ℝ) (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16*δ) (hδsmall : δ ≤ 1/128)
    (hinterior : ∀ x ∈ Icc (-(1/32:ℝ)) (1/32), ∀ r : ℝ,
      |r-c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε/Real.pi) omega (x,r)) ↔ r < c.graphFunction x)) :
    ∀ p ∈ costaGTOuterHalfSquareInterior,
      costaGTPhysicalTimeLocal H ε hε α u γ t₀ ρ c p =
        ε * costaActualGTWeightedSourceLocalSolution H ε hε α u γ t₀ ρ c p := by
  intro p hp
  let z := costaGTPhysicalArticleMap γ t₀ ε ρ c p
  have hi : z ∈ costaPhysicalHoleInteriorLift ε :=
    costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq hδsmall γ t₀ c hinterior p hp
  have hc : z ∈ costaPhysicalHoleClosedLift ε := costaPhysicalHoleInteriorLift_subset_closed ε hi
  have he : costaPhysicalHoleInteriorReading ε ⟨z,hi⟩ = costaPhysicalHoleClosedReading ε ⟨z,hc⟩ := by
    apply Subtype.ext
    rfl
  unfold costaGTPhysicalTimeLocal costaTimeReading costaActualGTWeightedSourceLocalSolution
  change openLiftReading (costaPhysicalHoleInteriorLift ε) (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1) z =
    ε * (ε⁻¹ * openLiftReading (costaPhysicalHoleClosedLift ε) (costaPhysicalHoleClosedReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight H ε) u.val.1) z)
  rw [openLiftReading_mem _ _ _ ⟨z,hi⟩,openLiftReading_mem _ _ _ ⟨z,hc⟩,he]
  simp [ne_of_gt hε]

/-- In any assembled actual chart, ε times the stored normalized Jacobi
source reading is locally the same scalar as the true Costa time-reading.
This identifies values only; it does not identify their differential operators. -/
theorem costaActualGTChartAssembly_scaled_solution_eq_time_local
    (H : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
    (K : CostaGTFlatObliqueControls) (W : CostaActualGTChartAssembly H ε hε α u t₀ K) :
    ∀ p ∈ costaGTOuterHalfSquareInterior,
      (fun q => ε * W.problem.solution q) =ᶠ[𝓝 p]
        costaGTPhysicalTimeLocal H ε hε α u W.gamma t₀ W.rho W.chart := by
  intro p hp
  filter_upwards [isOpen_interior.mem_nhds hp] with q hq
  rw [W.problem_solution_eq]
  exact (costaGTPhysicalTimeLocal_eq_scaled_weightedSource H ε hε α u
    W.gamma t₀ W.rho W.delta W.chart W.rho_pos W.delta_pos W.rho_eq W.delta_small W.level_interior q hq).symm


end SteklovLean.Costa

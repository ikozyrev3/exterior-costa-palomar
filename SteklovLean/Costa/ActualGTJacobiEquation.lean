module

public import SteklovLean.Costa.ActualGTBoundaryPullback
public import SteklovLean.Costa.RescaledMovingHoleJacobi

@[expose] public section

/-! The GT pullback is exactly the article's rescaled Jacobi field in the
actual tangent-normal coordinates. This identifies the true open carrier and
the coordinate before any further flattening estimate is applied. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace SteklovLean.Costa

open Set
open Complex InnerProductSpace Laplacian
open scoped ContDiff Laplacian NNReal

/-- The actual article blow-up coordinate of a point in the fixed GT chart.
The tangent frame and the local graph are both retained in the definition. -/
def costaGTArticleRescaledCoordinate
    (γ : ℝ → ℂ) (t₀ ρ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (p : CostaGTPlane) : ℂ :=
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  γ t₀ + costaArticleGraphFrameLinearMap v u (Complex.I * u)
      (ρ * p.1, ρ * p.2 + c.graphFunction (ρ * p.1))

/-- The physical article chart point is the actual hole-scale image of the
rescaled tangent-normal coordinate. -/
theorem costaGTPhysicalArticleMap_eq_rescaledCoordinate
    (γ : ℝ → ℂ) (t₀ ε ρ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (p : CostaGTPlane) :
    costaGTPhysicalArticleMap γ t₀ ε ρ c p =
      omega + (ε / Real.pi) • costaGTArticleRescaledCoordinate γ t₀ ρ c p := by
  let v : ℝ := ‖deriv γ t₀‖
  let u : ℂ := v⁻¹ • deriv γ t₀
  simp only [costaGTPhysicalArticleMap, costaArticleGraphAffineMap,
    costaGTArticleRescaledCoordinate]
  change omega + (ε / Real.pi) • γ t₀ +
      (ε / Real.pi) • costaArticleGraphFrameLinearMap v u (Complex.I * u)
        (ρ * p.1, ρ * p.2 + c.graphFunction (ρ * p.1)) =
    omega + (ε / Real.pi) • (γ t₀ +
      costaArticleGraphFrameLinearMap v u (Complex.I * u)
        (ρ * p.1, ρ * p.2 + c.graphFunction (ρ * p.1)) )
  rw [smul_add]
  abel

/-- Every interior point of the GT half-square maps to the actual open
physical-hole lift. The strict inclusion follows from the actual article
level collar and the fact that the square lies below the chart graph. -/
theorem costaGTPhysicalArticleMap_mem_interiorLift
    (ε ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hρeq : ρ = 16 * δ) (hδsmall : δ ≤ 1 / 128)
    (γ : ℝ → ℂ) (t₀ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < c.graphFunction x))
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquareInterior) :
    costaGTPhysicalArticleMap γ t₀ ε ρ c p ∈ costaPhysicalHoleInteriorLift ε := by
  have hpOuter : p ∈ costaGTOuterHalfSquare := interior_subset hp
  have hρle : ρ ≤ 1 / 8 := by
    rw [hρeq]
    nlinarith [hδsmall]
  have hx : ρ * p.1 ∈ Icc (-(1 / 32 : ℝ)) (1 / 32) := by
    rcases hpOuter with ⟨hx, hy⟩
    have hxabs : |p.1| ≤ 1 / 32 := abs_le.mpr hx
    have hxscaled : |ρ * p.1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ]
      calc
        ρ * |p.1| ≤ (1 / 8) * (1 / 32) :=
          mul_le_mul hρle hxabs (by norm_num) (by norm_num)
        _ ≤ 1 / 32 := by norm_num
    exact abs_le.mp hxscaled
  have hstrip :
      |(ρ * p.2 + c.graphFunction (ρ * p.1)) -
        c.graphFunction (ρ * p.1)| ≤ δ := by
    rcases hpOuter with ⟨hx, hy⟩
    have hyabs : |p.2| ≤ 1 / 32 :=
      abs_le.mpr ⟨hy.1, hy.2.trans (by norm_num)⟩
    rw [show (ρ * p.2 + c.graphFunction (ρ * p.1)) -
      c.graphFunction (ρ * p.1) = ρ * p.2 by ring, abs_mul, abs_of_pos hρ]
    rw [hρeq]
    calc
      16 * δ * |p.2| ≤ 16 * δ * (1 / 32) :=
        mul_le_mul_of_nonneg_left hyabs (by positivity)
      _ ≤ δ := by nlinarith
  have hpInterior : p ∈ interior
      (Icc (-(1 / 32 : ℝ)) (1 / 32) ×ˢ Icc (-(1 / 32 : ℝ)) (0 : ℝ)) := by
    simpa [costaGTOuterHalfSquareInterior, costaGTOuterHalfSquare] using hp
  rw [interior_prod_eq, interior_Icc, interior_Icc] at hpInterior
  have hylt : p.2 < 0 := hpInterior.2.2
  have hbelow : ρ * p.2 + c.graphFunction (ρ * p.1) <
      c.graphFunction (ρ * p.1) := by
    nlinarith [hρ, hylt]
  have hlevel := (hinterior (ρ * p.1) hx _ hstrip).2 hbelow
  have hopen : IsOpen {q : CostaParameterTorus |
      ε < costaInvariantTorusSaddleScale q} :=
    isOpen_lt continuous_const costaInvariantTorusSaddleScale_continuous
  have hsubset : {q : CostaParameterTorus |
      ε < costaInvariantTorusSaddleScale q} ⊆ costaPhysicalHoleDomain ε := by
    intro q hq
    change ε < costaInvariantTorusSaddleScale q at hq
    exact le_of_lt hq
  have hinside : costaTorusProjection
      (costaGTPhysicalArticleMap γ t₀ ε ρ c p) ∈
        interior (costaPhysicalHoleDomain ε) := by
    apply hopen.subset_interior_iff.mpr hsubset
    change ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
      (costaGTPhysicalArticleMap γ t₀ ε ρ c p)
    simpa only [costaGTPhysicalArticleMap] using hlevel
  exact hinside

/-- On the open GT square, the normalized actual Costa solution is exactly
the actual weighted-source readout in its article rescaled coordinate. -/
theorem costaActualGTWeightedSourceLocalSolution_eq_rescaledReadout
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16 * δ)
    (hδsmall : δ ≤ 1 / 128)
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < c.graphFunction x))
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquareInterior) :
    costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c p =
      costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u
        (costaGTArticleRescaledCoordinate γ t₀ ρ c p) := by
  let z := costaGTPhysicalArticleMap γ t₀ ε ρ c p
  have hzInterior : z ∈ costaPhysicalHoleInteriorLift ε := by
    simpa only [z] using costaGTPhysicalArticleMap_mem_interiorLift
      ε ρ δ hρ hδ hρeq hδsmall γ t₀ c hinterior p hp
  have hzClosed : z ∈ costaPhysicalHoleClosedLift ε :=
    costaPhysicalHoleInteriorLift_subset_closed ε hzInterior
  let f := localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1
  let y := costaGTArticleRescaledCoordinate γ t₀ ρ c p
  have hpoint : omega + (ε / Real.pi) •
      y = z := by
    rw [← costaGTPhysicalArticleMap_eq_rescaledCoordinate γ t₀ ε ρ c p]
  have hy : omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε := by
    rw [hpoint]
    exact hzInterior
  have hreading : costaPhysicalHoleClosedReading ε ⟨z, hzClosed⟩ =
      costaPhysicalHoleInteriorReading ε ⟨omega + (ε / Real.pi) • y, hy⟩ := by
    apply Subtype.ext
    exact congrArg costaTorusProjection hpoint.symm
  have hleft : openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε) f z =
      f (costaPhysicalHoleClosedReading ε ⟨z, hzClosed⟩) :=
    openLiftReading_mem _ _ _ ⟨z, hzClosed⟩
  have hright : openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε) f
      (omega + (ε / Real.pi) • y) =
      f (costaPhysicalHoleInteriorReading ε ⟨omega + (ε / Real.pi) • y, hy⟩) :=
    openLiftReading_mem _ _ _ ⟨omega + (ε / Real.pi) • y, hy⟩
  unfold costaActualGTWeightedSourceLocalSolution
    costaPhysicalHoleRescaledJacobiReadout
  change ε⁻¹ * openLiftReading (costaPhysicalHoleClosedLift ε)
      (costaPhysicalHoleClosedReading ε)
      f z =
    ε⁻¹ * openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      f (omega + (ε / Real.pi) • y)
  rw [hleft, hright, hreading]

/-- The pulled-back actual Costa source inherits the exact Jacobi equation
in the article coordinate on the image of every interior GT point. -/
theorem costaActualGTWeightedSourceLocalSolution_rescaledJacobiEquation
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (γ : ℝ → ℂ) (t₀ ρ δ : ℝ)
    (c : CostaBoundaryProjectionFlatteningChart γ t₀)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hρeq : ρ = 16 * δ)
    (hδsmall : δ ≤ 1 / 128)
    (hinterior : ∀ x ∈ Icc (-(1 / 32 : ℝ)) (1 / 32), ∀ r : ℝ,
      |r - c.graphFunction x| ≤ δ →
        (ε < (costaInvariantTorusSaddleScale ∘ costaTorusProjection)
          (costaArticleGraphAffineMap γ t₀ (ε / Real.pi) omega (x, r)) ↔
          r < c.graphFunction x))
    (p : CostaGTPlane) (hp : p ∈ costaGTOuterHalfSquareInterior) :
    let y := costaGTArticleRescaledCoordinate γ t₀ ρ c p
    Δ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) y +
        (ε / Real.pi) ^ 2 * costaCompactifiedPotentialCover
          (costaGTPhysicalArticleMap γ t₀ ε ρ c p) *
          costaActualGTWeightedSourceLocalSolution hHM ε hε α u γ t₀ ρ c p =
      ((ε / Real.pi) ^ 2 / ε) *
        costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
          (costaPhysicalHoleInteriorReading ε
            ⟨costaGTPhysicalArticleMap γ t₀ ε ρ c p,
              costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq
                hδsmall γ t₀ c hinterior p hp⟩) := by
  dsimp
  let y := costaGTArticleRescaledCoordinate γ t₀ ρ c p
  have hy : omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε := by
    rw [← costaGTPhysicalArticleMap_eq_rescaledCoordinate γ t₀ ε ρ c p]
    exact costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq
      hδsmall γ t₀ c hinterior p hp
  have hsource := costaPhysicalHoleRescaledJacobiReadout_identity
    hHM ε hε α u y hy
  have hcoordinate : omega + (ε / Real.pi) • y =
      costaGTPhysicalArticleMap γ t₀ ε ρ c p := by
    exact (costaGTPhysicalArticleMap_eq_rescaledCoordinate γ t₀ ε ρ c p).symm
  have hmap : costaGTPhysicalArticleMap γ t₀ ε ρ c p ∈
      costaPhysicalHoleInteriorLift ε :=
    costaGTPhysicalArticleMap_mem_interiorLift ε ρ δ hρ hδ hρeq
      hδsmall γ t₀ c hinterior p hp
  have hpotential : costaCompactifiedPotentialCover
      (omega + (ε / Real.pi) • y) = costaCompactifiedPotentialCover
        (costaGTPhysicalArticleMap γ t₀ ε ρ c p) :=
    congrArg costaCompactifiedPotentialCover hcoordinate
  have hreading : costaPhysicalHoleInteriorReading ε ⟨
      omega + (ε / Real.pi) • y, hy⟩ = costaPhysicalHoleInteriorReading ε
        ⟨costaGTPhysicalArticleMap γ t₀ ε ρ c p, hmap⟩ := by
    apply Subtype.ext
    exact congrArg costaTorusProjection hcoordinate
  have hvalue := costaActualGTWeightedSourceLocalSolution_eq_rescaledReadout
    hHM ε hε α u γ t₀ ρ δ c hρ hδ hρeq hδsmall hinterior p hp
  rw [hpotential, ← hvalue, hreading] at hsource
  exact hsource

end SteklovLean.Costa



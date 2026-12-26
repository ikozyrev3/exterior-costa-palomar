module

public import SteklovLean.Costa.EquivariantWeightedHoleSpaces
public import SteklovLean.Costa.PhysicalHoleLiftSymmetry
public import SteklovLean.Costa.RescaledMovingHoleEquicontinuity

@[expose] public section

/-! Actual article symmetries survive the saddle blow-up and its uniform
annular limit. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace SteklovLean.Costa

open Set Filter
open scoped Topology NNReal BoundedContinuousFunction

/-- The rescaled readout of an actual article-equivariant source transforms
by the article character under the genuine linear plane action. The points
and their transformed points are both required to lie in the moving domain. -/
theorem costaPhysicalHoleRescaledJacobiReadout_article_action
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (hu : u ∈ costaPhysicalHoleArticleWeightedSource hHM ε hε α)
    (e : costaArticleSymmetryGroup) (y : ℂ)
    (hy : omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε)
    (hAy : omega + (ε / Real.pi) • costaPhysicalHolePlaneIsometry e y ∈
      costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u
        (costaPhysicalHolePlaneIsometry e y) =
      costaArticleCharacter e * costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u y := by
  let A := costaPhysicalHolePlaneIsometry e
  let c : ℝ := ε / Real.pi
  let x : ℂ := omega + c • y
  let x' : ℂ := omega + c • A y
  let z : costaPhysicalHoleInteriorLift ε := ⟨x, by simpa [x, c] using hy⟩
  let z' : costaPhysicalHoleInteriorLift ε := ⟨x', by simpa [x', c] using hAy⟩
  let zA := costaPhysicalHoleInteriorLiftAction ε e z
  have hsaddle : costaTorusProjection (A omega) = costaTorusProjection omega := by
    rw [costaPhysicalHolePlaneIsometry_projection]
    exact costaArticleFullTorusAction_saddle e
  have hlattice : A omega - omega ∈ squareLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp hsaddle
  let l : squareLattice := ⟨A omega - omega, hlattice⟩
  have hAomega : A omega = omega + l := by
    dsimp [l]
    ring
  have hApoint : A x = x' + l := by
    change A (omega + c • y) = omega + c • A y + l
    rw [map_add, map_smul, hAomega]
    abel
  have hproj : costaTorusProjection (A x) = costaTorusProjection x' := by
    rw [hApoint]
    exact costaTorusProjection_add_period x' l
  have hzA : zA.val = A x := rfl
  have hq : costaPhysicalHoleAction ε e
      (costaPhysicalHoleInteriorReading ε z) =
      costaPhysicalHoleInteriorReading ε z' := by
    rw [← costaPhysicalHoleInteriorReading_action ε e z]
    apply Subtype.ext
    change costaTorusProjection (A x) = costaTorusProjection x'
    exact hproj
  have hsource :=
    (costaPhysicalHoleArticleWeightedSource_mem_iff_normalized_value
      hHM ε hε α u).mp hu e (costaPhysicalHoleInteriorReading ε z)
  let F := openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
  have hFaction : F x' = costaArticleCharacter e * F x := by
    change openLiftReading (costaPhysicalHoleInteriorLift ε)
      (costaPhysicalHoleInteriorReading ε)
      (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1) x' =
      costaArticleCharacter e * openLiftReading (costaPhysicalHoleInteriorLift ε)
        (costaPhysicalHoleInteriorReading ε)
        (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1) x
    rw [show x' = z'.val by rfl, openLiftReading_mem _ _ _ z',
      show x = z.val by rfl, openLiftReading_mem _ _ _ z]
    rw [← hq]
    change localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε)
        u.val.1 (costaPhysicalHoleAction ε e (costaPhysicalHoleInteriorReading ε z)) = _
    rw [localWeightedHolderScalarMultiplier_apply,
      localWeightedHolderScalarMultiplier_apply,
      costaPhysicalHoleWeight_action, hsource]
    ring
  change ε⁻¹ * F x' = costaArticleCharacter e * (ε⁻¹ * F x)
  rw [hFaction]
  ring

/-- The value limit on a fixed annulus inherits the article character from
actual equivariant sources. The full source submodule, annular carrier and
moving-domain inclusion remain explicit. -/
theorem costaPhysicalHoleRescaledLimit_article_action_on_annulus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (a b : ℝ)
    (α : ℝ≥0) (ε₀ : ℝ)
    (sequence : ℕ → CostaRescaledHessianDatum hHM α ε₀)
    (Bv : CostaRescaledHessianDatum hHM α ε₀ →
      CostaRescaledAnnulus a b →ᵇ ℝ)
    (hBv : ∀ d y, Bv d y = costaRescaledValueFieldFamily hHM a b α ε₀ d y)
    (limitV : CostaRescaledAnnulus a b →ᵇ ℝ)
    (hlimV : Tendsto (fun n => Bv (sequence n)) atTop (𝓝 limitV))
    (hequiv : ∀ n, (sequence n).u ∈
      costaPhysicalHoleArticleWeightedSource hHM (sequence n).ε
        (sequence n).hε α)
    (hmoving : ∀ n x, a ≤ ‖x‖ → ‖x‖ ≤ b →
      omega + ((sequence n).ε / Real.pi) • x ∈
        costaPhysicalHoleInteriorLift (sequence n).ε) :
    ∀ e : costaArticleSymmetryGroup, ∀ y : ℂ,
      ∀ (hylo : a ≤ ‖y‖) (hyhi : ‖y‖ ≤ b),
      limitV ⟨costaPhysicalHolePlaneIsometry e y,
        ⟨by simpa using hylo, by simpa using hyhi⟩⟩ =
        costaArticleCharacter e * limitV ⟨y, ⟨hylo, hyhi⟩⟩ := by
  have hvalueUniform : TendstoUniformly
      (fun n => Bv (sequence n)) limitV atTop :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly).mp hlimV
  intro e y hylo hyhi
  let A := costaPhysicalHolePlaneIsometry e
  let yA : CostaRescaledAnnulus a b := ⟨A y, by
    constructor
    · simpa [A] using hylo
    · simpa [A] using hyhi⟩
  let y0 : CostaRescaledAnnulus a b := ⟨y, ⟨hylo, hyhi⟩⟩
  have hactual (n : ℕ) : Bv (sequence n) yA =
      costaArticleCharacter e * Bv (sequence n) y0 := by
    rw [hBv, hBv]
    simpa [yA, y0, costaRescaledValueFieldFamily] using
      costaPhysicalHoleRescaledJacobiReadout_article_action hHM
        (sequence n).ε (sequence n).hε α (sequence n).u (hequiv n) e y
        (hmoving n y hylo hyhi)
        (by
          simpa [A] using hmoving n (A y)
            (by simpa [A] using hylo) (by simpa [A] using hyhi))
  have hleft : Tendsto (fun n => Bv (sequence n) yA) atTop (𝓝 (limitV yA)) :=
    hvalueUniform.tendsto_at yA
  have hright : Tendsto (fun n =>
      costaArticleCharacter e * Bv (sequence n) y0) atTop
      (𝓝 (costaArticleCharacter e * limitV y0)) :=
    tendsto_const_nhds.mul (hvalueUniform.tendsto_at y0)
  have heq : (fun n => Bv (sequence n) yA) = fun n =>
      costaArticleCharacter e * Bv (sequence n) y0 := funext hactual
  rw [heq] at hleft
  have hlimEq := tendsto_nhds_unique hleft hright
  simpa [yA, y0, A] using hlimEq

end SteklovLean.Costa

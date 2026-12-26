module

public import SteklovLean.Costa.WeightedHoleJacobiReading

@[expose] public section

/-! # Local Jacobi scaling on the moving Costa hole

The approximate fields in the Costa article are defined only on the physical
hole domain. This file derives the exact blow-up identity from their actual
`C²` regularity on the open lift, at points whose rescaled coordinates remain
inside that open set. It makes no claim about convergence at the moving
boundary or about the size of the scaled residual.
-/
noncomputable section
set_option maxHeartbeats 3000000
namespace SteklovLean.Costa

open Complex InnerProductSpace Laplacian
open scoped Topology ContDiff Laplacian NNReal

lemma laplacian_comp_real_smul_on {s : Set ℂ} (f : ℂ → ℝ)
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (c : ℝ) (y : ℂ)
    (hy : c • y ∈ s) :
    Δ (fun z : ℂ ↦ f (c • z)) y = c ^ 2 * Δ f (c • y) := by
  let A : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  let t : Set ℂ := A ⁻¹' s
  have ht : IsOpen t := hs.preimage A.continuous
  have hty : y ∈ t := hy
  have hfAt : ContDiffAt ℝ 2 f (c • y) :=
    (hf (c • y) hy).contDiffAt (hs.mem_nhds hy)
  have hcompOn : ContDiffOn ℝ 2 (f ∘ A) t := hf.comp_continuousLinearMap A
  have hcompAt : ContDiffAt ℝ 2 (f ∘ A) y :=
    (hcompOn y hty).contDiffAt (ht.mem_nhds hty)
  have hderiv : iteratedFDeriv ℝ 2 (f ∘ A) y =
      (iteratedFDeriv ℝ 2 f (c • y)).compContinuousLinearMap (fun _ => A) := by
    calc
      _ = iteratedFDerivWithin ℝ 2 (f ∘ A) t y :=
        (iteratedFDerivWithin_eq_iteratedFDeriv ht.uniqueDiffOn hcompAt hty).symm
      _ = (iteratedFDerivWithin ℝ 2 f s (A y)).compContinuousLinearMap
          (fun _ => A) :=
        A.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn ht.uniqueDiffOn hy
          (i := 2) (by norm_num)
      _ = (iteratedFDeriv ℝ 2 f (c • y)).compContinuousLinearMap (fun _ => A) := by
        rw [show A y = c • y by simp [A],
          iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn hfAt hy]
  have hcomp : (fun z : ℂ ↦ f (c • z)) = f ∘ A := by
    funext z
    simp [A]
  rw [hcomp, laplacian_eq_iteratedFDeriv_complexPlane,
    laplacian_eq_iteratedFDeriv_complexPlane]
  change iteratedFDeriv ℝ 2 (f ∘ A) y ![1, 1] +
      iteratedFDeriv ℝ 2 (f ∘ A) y ![Complex.I, Complex.I] = _
  rw [hderiv]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hreal := (iteratedFDeriv ℝ 2 f (c • y)).map_smul_univ
    (fun _ : Fin 2 ↦ c) ![1, 1]
  have himag := (iteratedFDeriv ℝ 2 f (c • y)).map_smul_univ
    (fun _ : Fin 2 ↦ c) ![Complex.I, Complex.I]
  have hdir₁ : (fun i : Fin 2 ↦ A (![1, 1] i)) = fun i ↦ c • ![1, 1] i := by
    funext i
    simp [A]
  have hdirI : (fun i : Fin 2 ↦ A (![Complex.I, Complex.I] i)) =
      fun i ↦ c • ![Complex.I, Complex.I] i := by
    funext i
    simp [A]
  rw [hdir₁, hdirI, hreal, himag]
  simp only [Fin.prod_univ_two, smul_eq_mul]
  ring

lemma laplacian_comp_add_const_left (f : ℂ → ℝ) (a y : ℂ) :
    Δ (fun z : ℂ ↦ f (a + z)) y = Δ f (a + y) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane,
    laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_comp_add_left]

lemma laplacian_comp_affine_real_smul_on {s : Set ℂ} (f : ℂ → ℝ)
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (a : ℂ) (c : ℝ) (y : ℂ)
    (hy : a + c • y ∈ s) :
    Δ (fun z : ℂ ↦ f (a + c • z)) y = c ^ 2 * Δ f (a + c • y) := by
  let t : Set ℂ := {z | a + z ∈ s}
  let g : ℂ → ℝ := fun z => f (a + z)
  have ht : IsOpen t := by
    apply hs.preimage
    exact continuous_const.add continuous_id
  have hgt : ContDiffOn ℝ 2 g t := by
    change ContDiffOn ℝ 2 (f ∘ fun z : ℂ => a + z) t
    apply hf.comp (contDiff_const.add contDiff_id).contDiffOn
    intro z hz
    exact hz
  have hcy : c • y ∈ t := hy
  have hscale := laplacian_comp_real_smul_on g ht hgt c y hcy
  have hread : (fun z : ℂ ↦ g (c • z)) = fun z => f (a + c • z) := by
    funext z
    rfl
  calc
    Δ (fun z : ℂ ↦ f (a + c • z)) y = Δ (fun z : ℂ ↦ g (c • z)) y := by
      rw [hread]
    _ = c ^ 2 * Δ g (c • y) := hscale
    _ = c ^ 2 * Δ f (a + c • y) := by
      rw [laplacian_comp_add_const_left f a (c • y)]

/-- The exact Laplacian scaling under a real affine similarity, exposed for
other Costa interior charts. The function is only required to be C² on the
open set containing the image point. -/
theorem costaLaplacian_comp_affine_real_smul_on {s : Set ℂ} (f : ℂ → ℝ)
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (a : ℂ) (c : ℝ) (y : ℂ)
    (hy : a + c • y ∈ s) :
    Δ (fun z : ℂ ↦ f (a + c • z)) y = c ^ 2 * Δ f (a + c • y) :=
  laplacian_comp_affine_real_smul_on f hs hf a c y hy

def costaPhysicalHoleRescaledJacobiReadout
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (y : ℂ) : ℝ :=
  ε⁻¹ * openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
    (omega + (ε / Real.pi) • y)

/-- The article's `y = πw/ε` scaling gives an exact Jacobi identity for an
actual weighted source on the moving physical hole, wherever the rescaled
point lies in the open lift. The proof uses only local `C²` regularity there. -/
theorem costaPhysicalHoleRescaledJacobiReadout_identity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α) (y : ℂ)
    (hy : omega + (ε / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) :
    Δ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) y +
      (ε / Real.pi) ^ 2 *
        costaCompactifiedPotentialCover (omega + (ε / Real.pi) • y) *
          costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u y =
      ((ε / Real.pi) ^ 2 / ε) *
        costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
          (costaPhysicalHoleInteriorReading ε ⟨
            omega + (ε / Real.pi) • y, hy⟩) := by
  let c : ℝ := ε / Real.pi
  let S := costaPhysicalHoleInteriorLift ε
  let F := openLiftReading S (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
  let x : ℂ := omega + c • y
  have hF : ContDiffOn ℝ 2 F S := by
    exact costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u
  have hS : IsOpen S := costaPhysicalHoleInteriorLift_isOpen ε
  have hx : x ∈ S := by simpa [x, c] using hy
  have hAt : ContDiffAt ℝ 2 F x := (hF x hx).contDiffAt (hS.mem_nhds hx)
  have hAffine : ContDiffAt ℝ 2 (fun z : ℂ => omega + c • z) y := by
    exact (contDiff_const.add (c • ContinuousLinearMap.id ℝ ℂ).contDiff).contDiffAt
  have hcompAt : ContDiffAt ℝ 2 (fun z : ℂ => F (omega + c • z)) y :=
    hAt.comp y hAffine
  have hscale := laplacian_comp_affine_real_smul_on F hS hF omega c y hx
  have hread : (fun z : ℂ => ε⁻¹ * F (omega + c • z)) =
      costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u := by
    rfl
  have hscaledLap :
      Δ (costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u) y =
        ε⁻¹ * (c ^ 2 * Δ F x) := by
    rw [← hread]
    change Δ (ε⁻¹ • fun z : ℂ => F (omega + c • z)) y = _
    rw [laplacian_smul ε⁻¹ hcompAt]
    rw [hscale]
    simp only [smul_eq_mul]
    simp [x]
  have hactual := costaWeightedHoleJacobiContinuousOperator_actual hHM ε hε α u
    ⟨x, hx⟩
  have hpoint : omega + (ε / Real.pi) • y = x := by simp [x, c]
  have hsource :
      costaPhysicalHoleInteriorReading ε ⟨omega + (ε / Real.pi) • y, hy⟩ =
        costaPhysicalHoleInteriorReading ε ⟨x, hx⟩ := by
    exact congrArg (costaPhysicalHoleInteriorReading ε) (Subtype.ext hpoint)
  have hscaledAt : costaPhysicalHoleRescaledJacobiReadout hHM ε hε α u y =
      ε⁻¹ * F x := by
    simpa [x] using (congrFun hread y).symm
  rw [hsource, hscaledLap, hpoint, ← costaCompactifiedPotential_coe x,
    hscaledAt, hactual]
  simp only [c]
  field_simp [ne_of_gt hε, Real.pi_ne_zero] <;> ring_nf <;>
    simp [F, S, costaTorusProjection]

/-- The same actual weighted source can be read at a scale independent of the
physical hole radius. This is the rescaling needed when the selected Costa
weight is much larger than `ε`. -/
def costaPhysicalHoleWeightScaleJacobiReadout
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (scale : ℝ) (y : ℂ) : ℝ :=
  scale⁻¹ * openLiftReading (costaPhysicalHoleInteriorLift ε)
    (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
    (omega + (scale / Real.pi) • y)

/-- Exact Jacobi scaling at an arbitrary positive observation scale, while
retaining the source carrier and operator at the true physical hole radius
`ε`. In particular, the coefficient on the actual Jacobi residual is
`scale / π²`, which vanishes when the observation scale does. -/
theorem costaPhysicalHoleWeightScaleJacobiReadout_identity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (scale : ℝ) (hscale : 0 < scale) (y : ℂ)
    (hy : omega + (scale / Real.pi) • y ∈ costaPhysicalHoleInteriorLift ε) :
    Δ (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) y +
      (scale / Real.pi) ^ 2 *
        costaCompactifiedPotentialCover (omega + (scale / Real.pi) • y) *
          costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale y =
      ((scale / Real.pi) ^ 2 / scale) *
        costaWeightedHoleJacobiContinuousOperator hHM ε hε α u
          (costaPhysicalHoleInteriorReading ε ⟨
            omega + (scale / Real.pi) • y, hy⟩) := by
  let c : ℝ := scale / Real.pi
  let S := costaPhysicalHoleInteriorLift ε
  let F := openLiftReading S (costaPhysicalHoleInteriorReading ε)
    (localWeightedHolderScalarMultiplier (costaPhysicalHoleWeight hHM ε) u.val.1)
  let x : ℂ := omega + c • y
  have hF : ContDiffOn ℝ 2 F S := by
    exact costaPhysicalHoleWeightedSource_contDiffOn hHM ε hε α u
  have hS : IsOpen S := costaPhysicalHoleInteriorLift_isOpen ε
  have hx : x ∈ S := by simpa [x, c] using hy
  have hAt : ContDiffAt ℝ 2 F x := (hF x hx).contDiffAt (hS.mem_nhds hx)
  have hAffine : ContDiffAt ℝ 2 (fun z : ℂ => omega + c • z) y := by
    exact (contDiff_const.add (c • ContinuousLinearMap.id ℝ ℂ).contDiff).contDiffAt
  have hcompAt : ContDiffAt ℝ 2 (fun z : ℂ => F (omega + c • z)) y :=
    hAt.comp y hAffine
  have hscaleLap := laplacian_comp_affine_real_smul_on F hS hF omega c y hx
  have hread : (fun z : ℂ => scale⁻¹ * F (omega + c • z)) =
      costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale := by
    rfl
  have hscaledLap :
      Δ (costaPhysicalHoleWeightScaleJacobiReadout hHM ε hε α u scale) y =
        scale⁻¹ * (c ^ 2 * Δ F x) := by
    rw [← hread]
    change Δ (scale⁻¹ • fun z : ℂ => F (omega + c • z)) y = _
    rw [laplacian_smul scale⁻¹ hcompAt]
    rw [hscaleLap]
    simp only [smul_eq_mul]
    simp [x]
  have hactual := costaWeightedHoleJacobiContinuousOperator_actual hHM ε hε α u
    ⟨x, hx⟩
  have hpoint : omega + (scale / Real.pi) • y = x := by simp [x, c]
  have hsource :
      costaPhysicalHoleInteriorReading ε ⟨omega + (scale / Real.pi) • y, hy⟩ =
        costaPhysicalHoleInteriorReading ε ⟨x, hx⟩ := by
    exact congrArg (costaPhysicalHoleInteriorReading ε) (Subtype.ext hpoint)
  have hscaledAt : costaPhysicalHoleWeightScaleJacobiReadout
      hHM ε hε α u scale y = scale⁻¹ * F x := by
    simpa [x] using (congrFun hread y).symm
  rw [hsource, hscaledLap, hpoint, ← costaCompactifiedPotential_coe x,
    hscaledAt, hactual]
  simp only [c]
  field_simp [ne_of_gt hscale, Real.pi_ne_zero] <;> ring_nf <;>
    simp [F, S, costaTorusProjection]

end SteklovLean.Costa

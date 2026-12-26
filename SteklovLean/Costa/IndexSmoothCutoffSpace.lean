module

public import Mathlib.Analysis.ODE.ExistUnique
public import SteklovLean.Costa.CostaIndexActualCutoffFormConvergence
public import SteklovLean.Costa.CostaIndexExternalInput
public import SteklovLean.Costa.CostaIndexUniformGap
public import SteklovLean.Costa.FiniteDimensionalNegativeStability

@[expose] public section

/-! Smooth coordinate tests in the negative Costa space. -/
noncomputable section
namespace SteklovLean.Costa
open Set Filter Manifold
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n]

/-- `costaCompactNegativeSpace n` gives a negative subspace of the C¹
compact-test core whose members retain their original smoothness. -/
theorem costa_index_smooth_negative_subspace
    (hindex : costaCompactNegativeSpace n) :
    ∃ W : Submodule ℝ costaC1CompactTestSpace, Module.finrank ℝ W = n ∧
      (∀ u ∈ W, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
        (u : costaRegularTorusOpen → ℝ)) ∧
      (∀ u ∈ W, u ≠ 0 → costaSecondVariationForm
        (u : costaRegularTorusOpen → ℝ) < 0) := by
  rcases hindex with ⟨W, hfin, hs, hc, hn⟩
  let L : W →ₗ[ℝ] costaC1CompactTestSpace := {
    toFun := fun u ↦ ⟨u.val, (hs u.val u.property).of_le (by norm_num), hc u.val u.property⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hL : Function.Injective L := by
    intro u v h
    apply Subtype.ext
    exact congrArg (fun z : costaC1CompactTestSpace ↦
      (z : costaRegularTorusOpen → ℝ)) h
  refine ⟨LinearMap.range L, (LinearMap.finrank_range_of_inj hL).trans hfin, ?_, ?_⟩
  · rintro u ⟨v, rfl⟩
    exact hs v.val v.property
  · rintro u ⟨v, rfl⟩ hv
    apply hn v.val v.property
    intro h
    apply hv
    have hv' : v = 0 := Subtype.ext h
    rw [hv', map_zero]

/-- `costaCompactNegativeSpace n` supplies n smooth compact basis tests. Their
cutoffs vanish near the saddle and the complete quadratic form is negative
on every nonzero coordinate vector for all sufficiently small cutoffs. -/
theorem costa_index_smooth_cutoff_coordinates
    (hindex : costaCompactNegativeSpace n) :
    ∃ u : Fin n → costaRegularTorusOpen → ℝ,
      (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (u i)) ∧
      (∀ i, HasCompactSupport (u i)) ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        ∀ x : Fin n → ℝ, x ≠ 0 →
          costaSecondVariationForm (fun q ↦
            (∑ i, x i * u i q) * costaIndexGlobalSmoothLogCutoff δ q) < 0 := by
  classical
  obtain ⟨W, hfin, hs, hn⟩ := costa_index_smooth_negative_subspace hindex
  let : Module.Free ℝ W := Module.Free.of_divisionRing ℝ W
  let : Module.Finite ℝ W := Module.finite_of_finrank_pos (by rw [hfin]; exact NeZero.pos n)
  let b := Module.finBasisOfFinrankEq ℝ W hfin
  let u : Fin n → costaRegularTorusOpen → ℝ := fun i ↦ (W.subtype (b i)).val
  have hu (i : Fin n) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (u i) :=
    hs _ (b i).property
  have huc (i : Fin n) : HasCompactSupport (u i) := (W.subtype (b i)).property.2
  have heq (x : Fin n → ℝ) :
      (costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ) =
        fun q ↦ ∑ i, x i * u i q := by
    have h := congrArg (fun z : costaC1CompactTestSpace ↦
      (z : costaRegularTorusOpen → ℝ)) (costaIndexCoordinateTestMap_apply_eq_sum W b x)
    funext q
    have hq := congrFun h q
    simpa [u, Pi.smul_apply, smul_eq_mul] using hq
  let Q : QuadraticForm ℝ (Fin n → ℝ) :=
    costaSecondVariationQuadraticForm.comp (costaIndexCoordinateTestMap W b)
  have hcont : Continuous Q := costa_continuous_quadraticForm_pi Q
  have hunit : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty := by
    refine ⟨(Pi.basisFun ℝ (Fin n)) 0, ?_⟩
    have h : ‖(Pi.basisFun ℝ (Fin n)) 0‖ = 1 := by
      rw [Pi.basisFun_apply, Pi.norm_single]
      norm_num
    simpa [Metric.mem_sphere, dist_eq_norm] using h
  have hneg (x : Fin n → ℝ) (hx : x ≠ 0) : Q x < 0 := by
    have hb : b.equivFun.symm x ≠ 0 := by
      intro h
      apply hx
      exact b.equivFun.symm.injective (by simpa using h)
    exact hn _ (b.equivFun.symm x).property
      (fun h ↦ hb (Subtype.ext h))
  have hnegSphere : ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1, Q x < 0 := by
    intro x hx
    apply hneg
    intro h
    have : dist x 0 = 1 := hx
    simp [h] at this
  obtain ⟨gap, hgap, hbound⟩ :=
    costa_exists_uniform_negative_gap_of_unit_sphere_negativity Q hcont hunit hnegSphere
  have hclose := costaNayataniIndexFive_globalCutoff_form_uniformly_tendsto W b
    (gap / 2) (by positivity)
  refine ⟨u, hu, huc, ?_⟩
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 :=
    (show ∀ᶠ δ : ℝ in 𝓝 0, δ < 1 from Iio_mem_nhds (by norm_num)).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hclose, hpos, hsmall] with δ hδ hδpos hδsmall
  let L := costaIndexGlobalCutoffCoordinateMap W b δ hδpos hδsmall
  let R : QuadraticForm ℝ (Fin n → ℝ) := costaSecondVariationQuadraticForm.comp L
  have hnegR : ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1, R x < 0 := by
    intro x hx
    have hc := (abs_lt.mp (hδ x hx)).2
    have hb := hbound x hx
    change costaSecondVariationForm (L x : costaRegularTorusOpen → ℝ) < 0
    change costaSecondVariationForm (fun q ↦
      (costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ) q *
        costaIndexGlobalSmoothLogCutoff δ q) < 0
    change costaSecondVariationForm _ ≤ -gap at hb
    linarith
  have hall := costa_negative_of_unit_sphere_negative_of_quadratic_homogeneity
    (R : (Fin n → ℝ) → ℝ) (fun a x ↦ by simp [QuadraticMap.map_smul, pow_two, mul_assoc])
    hnegR
  intro x hx
  have hh := hall x hx
  change costaSecondVariationForm (fun q ↦
      (costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ) q *
        costaIndexGlobalSmoothLogCutoff δ q) < 0 at hh
  rwa [heq x] at hh


end SteklovLean.Costa

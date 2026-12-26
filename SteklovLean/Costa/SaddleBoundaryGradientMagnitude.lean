module

public import SteklovLean.Costa.SaddleBoundaryNormalLimit

@[expose] public section

/-! The actual position-level defining function has a uniformly nonvanishing
gradient on small circles around the Costa saddle. -/
noncomputable section
namespace SteklovLean.Costa

open scoped Topology InnerProductSpace

/-- The derivative of the actual Costa position level stays bounded away
from zero uniformly on all sufficiently small saddle-centered circles. This
is a quantitative regular-level statement for the genuine immersion, not a
model quadratic level. -/
theorem costaPositionNormLevelGradient_uniform_lower_saddle_sphere :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ y : ℂ, ‖y‖ = 1 →
      Real.pi / 2 < ‖fderiv ℝ (fun z : ℂ => ‖costaEuclideanCover z‖)
        (omega + t • y)‖ := by
  let D0 := costaEuclideanDifferential omega
  let P : ℂ → CostaAmbient × (ℂ →L[ℝ] CostaAmbient) := fun y => (D0 y, D0)
  let K : CostaAmbient × (ℂ →L[ℝ] CostaAmbient) → (ℂ →L[ℝ] ℝ) := fun p =>
    (‖p.1‖)⁻¹ • (innerSL ℝ p.1).comp p.2
  let S : Set (CostaAmbient × (ℂ →L[ℝ] CostaAmbient)) :=
    (Metric.sphere (0 : ℂ) 1).image P
  have hPcont : Continuous P := by fun_prop
  have hS : IsCompact S := (isCompact_sphere (0 : ℂ) 1).image hPcont
  have hSne : S.Nonempty := by
    refine ⟨P 1, Set.mem_image_of_mem P ?_⟩
    change dist (1 : ℂ) 0 = 1
    simp
  have hK0 (y : ℂ) (hy : ‖y‖ = 1) :
      K (P y) = (Real.pi : ℝ) • innerSL ℝ y := by
    apply ContinuousLinearMap.ext
    intro v
    simp [K, P, D0, costaEuclideanDifferential_omega_inner,
      costaEuclideanDifferential_omega_norm, hy]
    field_simp [Real.pi_ne_zero] <;> ring
  have hKcont : ∀ q ∈ S, ContinuousAt K q := by
    intro q hq
    obtain ⟨y, hyS, rfl⟩ := (Set.mem_image P _ q).mp hq
    have hy : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hyS
    have hA0 : ‖D0 y‖ ≠ 0 := by
      rw [costaEuclideanDifferential_omega_norm, hy]
      exact ne_of_gt (by positivity)
    have hKne : K (P y) ≠ 0 := by
      rw [hK0 y hy]
      have hnorm : ‖(Real.pi : ℝ) • innerSL ℝ y‖ = Real.pi := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          innerSL_apply_norm, hy]
        ring
      exact norm_ne_zero_iff.mp (by rw [hnorm]; exact Real.pi_pos.ne')
    have hKcont' : ContinuousAt K (P y) := by
      have hn : ContinuousAt
          (fun p : CostaAmbient × (ℂ →L[ℝ] CostaAmbient) => ‖p.1‖) (P y) := by
        fun_prop
      have hi : ContinuousAt
          (fun p : CostaAmbient × (ℂ →L[ℝ] CostaAmbient) => ‖p.1‖⁻¹) (P y) :=
        hn.inv₀ hA0
      fun_prop
    exact hKcont'
  obtain ⟨ρ, hρ, hKnear⟩ :=
    exists_uniform_local_continuity_radius hS hSne K hKcont (Real.pi / 2) (by positivity)
  have hρη : 0 < ρ / 2 := by positivity
  obtain ⟨rA, hrA, hAuniform⟩ :=
    costaCover_radial_quotient_uniform_saddle_sphere (ρ / 2) hρη
  obtain ⟨r₀, hr₀, hscale⟩ := costaEuclideanPositionScale_exists_radius
  have hDcont : ContinuousAt
      (fun z : ℂ => fderiv ℝ costaEuclideanCover z) omega :=
    (contDiffAt_costaEuclideanCover omega_mem_costaRegularParameters).continuousAt_fderiv
      (by norm_num)
  obtain ⟨rD, hrD, hDnear⟩ := Metric.continuousAt_iff.mp hDcont (ρ / 2) hρη
  let t₀ := min (min rA rD) r₀
  have ht₀ : 0 < t₀ := by
    dsimp [t₀]
    exact lt_min (lt_min hrA hrD) hr₀
  refine ⟨t₀, ht₀, ?_⟩
  intro t ht htt₀ y hy
  have htA : t < rA := by
    dsimp [t₀] at htt₀
    exact lt_of_lt_of_le htt₀ (le_trans (min_le_left _ _) (min_le_left _ _))
  have htD : t < rD := by
    dsimp [t₀] at htt₀
    exact lt_of_lt_of_le htt₀ (le_trans (min_le_left _ _) (min_le_right _ _))
  have htr₀ : t < r₀ := by
    dsimp [t₀] at htt₀
    exact lt_of_lt_of_le htt₀ (min_le_right _ _)
  let z : ℂ := omega + t • y
  have hrad : ‖z - omega‖ = t := by
    simp [z, Real.norm_eq_abs, abs_of_pos ht, hy]
  have hzball : z ∈ Metric.ball omega r₀ := by
    rw [Metric.mem_ball, dist_eq_norm, hrad]
    exact htr₀
  have hlocal := hscale z hzball
  have hradpos : 0 < ‖z - omega‖ := by rw [hrad]; exact ht
  have hzne : z ≠ omega := by
    intro he
    have hz0 : z - omega = 0 := sub_eq_zero.mpr he
    rw [hz0, norm_zero] at hradpos
    exact (lt_irrefl 0) hradpos
  have hFpos : 0 < ‖costaEuclideanCover z‖ :=
    (mul_pos (by positivity : 0 < Real.pi / 2) hradpos).trans_le hlocal.2.1
  have hreg : z ∈ costaRegularParameters := hlocal.1
  let A : CostaAmbient := t⁻¹ • costaEuclideanCover z
  let D : ℂ →L[ℝ] CostaAmbient := fderiv ℝ costaEuclideanCover z
  have hAclose : ‖A - D0 y‖ < ρ / 2 := by
    simpa [A, D0, z] using hAuniform t ht htA y hy
  have hzD : dist z omega < rD := by
    rw [dist_eq_norm, hrad]
    exact htD
  have hDclose : ‖D - D0‖ < ρ / 2 := by
    have hh := hDnear hzD
    have hD0 : fderiv ℝ costaEuclideanCover omega = D0 := by
      simpa [D0] using fderiv_costaEuclideanCover omega_mem_costaRegularParameters
    simpa [D, D0, hD0, dist_eq_norm] using hh
  have hpclose : dist (A, D) (P y) < ρ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · simpa [P, dist_eq_norm] using hAclose.trans (by linarith)
    · simpa [P, dist_eq_norm] using hDclose.trans (by linarith)
  have hq : P y ∈ S := Set.mem_image_of_mem P (by
    simpa [Metric.mem_sphere, dist_eq_norm] using hy)
  have hKclose := hKnear (P y) hq (A, D) hpclose
  have hKdist : dist (K (P y)) (K (A, D)) < Real.pi / 2 := by
    rw [dist_comm]
    exact hKclose
  have hKnormdiff : ‖K (P y) - K (A, D)‖ < Real.pi / 2 := by
    simpa only [dist_eq_norm] using hKdist
  have hbase : ‖K (P y)‖ = Real.pi := by
    rw [hK0 y hy, norm_smul, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      innerSL_apply_norm, hy]
    ring
  have hKmag : Real.pi / 2 < ‖K (A, D)‖ := by
    have htriangle : ‖K (P y)‖ ≤ ‖K (P y) - K (A, D)‖ + ‖K (A, D)‖ := by
      calc
        ‖K (P y)‖ = ‖(K (P y) - K (A, D)) + K (A, D)‖ := by rw [sub_add_cancel]
        _ ≤ ‖K (P y) - K (A, D)‖ + ‖K (A, D)‖ := norm_add_le _ _
    rw [hbase] at htriangle
    linarith
  have hFne : costaEuclideanCover z ≠ 0 := norm_pos_iff.mp hFpos
  have hderiv := hasFDerivAt_norm_comp (hasFDerivAt_costaEuclideanCover hreg) hFne
  have hDval : D = costaEuclideanDifferential z := by
    change fderiv ℝ costaEuclideanCover z = _
    rw [fderiv_costaEuclideanCover hreg]
  have hFval : costaEuclideanCover z = t • A := by
    dsimp [A]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht), one_smul]
  have hscaled : fderiv ℝ (fun w : ℂ => ‖costaEuclideanCover w‖) z = K (A, D) := by
    rw [hderiv.fderiv, ← hDval]
    dsimp [K]
    change (‖costaEuclideanCover z‖)⁻¹ •
        (innerSL ℝ (costaEuclideanCover z)).comp D =
      (‖A‖)⁻¹ • (innerSL ℝ A).comp D
    rw [hFval, norm_smul, Real.norm_eq_abs, abs_of_pos ht, map_smul]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
    have hAne : A ≠ 0 := by
      intro hAz
      rw [hFval, hAz, smul_zero] at hFne
      exact hFne rfl
    field_simp [ne_of_gt ht, norm_ne_zero_iff.mpr hAne]
  have : Real.pi / 2 < ‖fderiv ℝ (fun w : ℂ => ‖costaEuclideanCover w‖) z‖ := by
    rw [hscaled]
    exact hKmag
  simpa [z] using this

end SteklovLean.Costa
end

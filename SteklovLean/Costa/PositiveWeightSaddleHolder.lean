module

public import SteklovLean.Costa.PositiveWeightSaddleLinearBound

@[expose] public section

/-! The continuous positive-weight Jacobi limit is locally Lipschitz across
the saddle and on the regular locus, hence Holder on the compact quotient. -/
noncomputable section
namespace SteklovLean.Costa
open Metric Set
open scoped Topology NNReal

theorem costa_actual_saddle_away_value_lipschitz_on_regular_ball
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    {a : ℂ} {r : ℝ} (hball : ball a r ⊆ costaSaddleAwayLiftDomain)
    {z w : ℂ} (hz : z ∈ ball a r) (hw : w ∈ ball a r) :
    ‖costaActualSaddleAwayLimitValue D z - costaActualSaddleAwayLimitValue D w‖ ≤
      ‖z - w‖ := by
  let γ : ℝ → ℂ := fun t => z + t • (w - z)
  let g : ℝ → ℝ := fun t => costaActualSaddleAwayLimitValue D (γ t)
  have hγball (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t ∈ ball a r := by
    apply (convex_ball a r).segment_subset hz hw
    rw [segment_eq_image_lineMap]
    refine ⟨t, ht, ?_⟩
    simp [γ, AffineMap.lineMap_apply_module, sub_smul, smul_sub]
    abel
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : DifferentiableAt ℝ g t := by
    let x := γ t
    have hx : x ∈ costaSaddleAwayLiftDomain := by
      exact hball (by simpa [x] using hγball t ht)
    have hf := (costaActualSaddleAwayLimitJet_has_derivatives D x hx).1
    have hγ' : HasDerivAt γ (w - z) t := by
      dsimp [γ]
      simpa using (hasDerivAt_id t).smul_const (w - z) |>.const_add z
    exact hf.comp_hasDerivAt t hγ' |>.differentiableAt
  have hderivBound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖deriv g t‖ ≤ ‖w - z‖ := by
    let x := γ t
    have hx : x ∈ costaSaddleAwayLiftDomain := by
      exact hball (by simpa [x] using hγball t ht)
    have hgrad := costa_actual_saddle_away_diagonal_global_gradient_norm_le_one
      hHM α ε hε u hu D x hx
    have hf := (costaActualSaddleAwayLimitJet_has_derivatives D x hx).1
    have hγ' : HasDerivAt γ (w - z) t := by
      dsimp [γ]
      simpa using (hasDerivAt_id t).smul_const (w - z) |>.const_add z
    have hcomp := hf.comp_hasDerivAt t hγ'
    have hder : deriv g t = costaActualSaddleAwayLimitGradient D x (w - z) := by
      change deriv (costaActualSaddleAwayLimitValue D ∘ γ) t = _
      rw [hcomp.deriv]
    rw [hder]
    calc
      ‖costaActualSaddleAwayLimitGradient D x (w - z)‖ ≤
          ‖costaActualSaddleAwayLimitGradient D x‖ * ‖w - z‖ :=
        (costaActualSaddleAwayLimitGradient D x).le_opNorm (w - z)
      _ ≤ 1 * ‖w - z‖ := mul_le_mul_of_nonneg_right hgrad (norm_nonneg _)
      _ = ‖w - z‖ := one_mul _
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    hderiv hderivBound ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hmv' : ‖costaActualSaddleAwayLimitValue D z -
      costaActualSaddleAwayLimitValue D w‖ ≤ ‖z - w‖ := by
    simpa [g, γ, norm_sub_rev] using hmv
  exact hmv'

theorem costa_actual_saddle_away_value_locally_lipschitz_on_torus
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u)
    (q : CostaParameterTorus) :
    ∃ U : Set CostaParameterTorus, IsOpen U ∧ q ∈ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K
        (costaActualSaddleAwayLimitValueOnTorus D) U := by
  obtain ⟨U, hU, hqU, L, hLcontinuous, _hLsmooth, hproject, hsmall, hdist⟩ :=
    costaTorus_exists_isometric_lift_neighborhood q
  have hread (p : CostaParameterTorus) (hp : p ∈ U) :
      costaActualSaddleAwayLimitValueOnTorus D p =
        costaActualSaddleAwayLimitValue D (L p) := by
    calc
      costaActualSaddleAwayLimitValueOnTorus D p =
          costaActualSaddleAwayLimitValueOnTorus D (costaTorusProjection (L p)) := by
            rw [hproject p hp]
      _ = costaActualSaddleAwayLimitValue D (L p) :=
        costaActualSaddleAwayLimitValueOnTorus_lift D (L p)
  by_cases hq : q = costaTorusProjection omega
  · have hsameClass : costaTorusProjection (L q) = costaTorusProjection omega := by
      rw [hproject q hqU, hq]
    have hlattice : L q - omega ∈ squareLattice :=
      QuotientAddGroup.eq_iff_sub_mem.mp hsameClass
    let l : squareLattice := ⟨L q - omega, hlattice⟩
    have hcenter : L q = omega + (l : ℂ) := by
      dsimp [l]
      ring
    refine ⟨U, hU, hqU, 1, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp t ht
    have hLp : L p ∈ ball (omega + (l : ℂ)) 1 := by
      rw [← hcenter]
      exact (ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1)) (hsmall p hp)
    have hLt : L t ∈ ball (omega + (l : ℂ)) 1 := by
      rw [← hcenter]
      exact (ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1)) (hsmall t ht)
    have hlocal := costa_actual_saddle_away_diagonal_global_value_lipschitz_on_lifted_saddle_ball
      hHM α ε hε u hu D l hLp hLt
    calc
      dist (costaActualSaddleAwayLimitValueOnTorus D p)
          (costaActualSaddleAwayLimitValueOnTorus D t) =
          ‖costaActualSaddleAwayLimitValue D (L p) -
            costaActualSaddleAwayLimitValue D (L t)‖ := by
              rw [dist_eq_norm, hread p hp, hread t ht]
      _ ≤ ‖L p - L t‖ := hlocal
      _ = dist p t := by rw [← dist_eq_norm, ← hdist p hp t ht]
      _ = (1 : ℝ≥0) * dist p t := by simp
  · have hLregular : L q ∈ costaSaddleAwayLiftDomain := by
      change costaTorusProjection (L q) ≠ costaTorusProjection omega
      rw [hproject q hqU]
      exact hq
    obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp
      (costaSaddleAwayLiftDomain_isOpen.mem_nhds hLregular)
    let r : ℝ := min (δ / 2) (1 / 8)
    have hr : 0 < r := by
      dsimp [r]
      exact lt_min (half_pos hδ) (by norm_num)
    have hrδ : r < δ := by
      dsimp [r]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hregularBall : ball (L q) r ⊆ costaSaddleAwayLiftDomain :=
      (ball_subset_ball hrδ.le).trans hδball
    let V : Set CostaParameterTorus := U ∩ ball q r
    have hVopen : IsOpen V := hU.inter isOpen_ball
    have hqV : q ∈ V := ⟨hqU, mem_ball_self hr⟩
    refine ⟨V, hVopen, hqV, 1, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp t ht
    have hpU : p ∈ U := hp.1
    have htU : t ∈ U := ht.1
    have hLpBall : L p ∈ ball (L q) r := by
      change dist (L p) (L q) < r
      rw [← hdist p hpU q hqU]
      exact hp.2
    have hLtBall : L t ∈ ball (L q) r := by
      change dist (L t) (L q) < r
      rw [← hdist t htU q hqU]
      exact ht.2
    have hlocal := costa_actual_saddle_away_value_lipschitz_on_regular_ball
      hHM α ε hε u hu D hregularBall hLpBall hLtBall
    calc
      dist (costaActualSaddleAwayLimitValueOnTorus D p)
          (costaActualSaddleAwayLimitValueOnTorus D t) =
          ‖costaActualSaddleAwayLimitValue D (L p) -
            costaActualSaddleAwayLimitValue D (L t)‖ := by
              rw [dist_eq_norm, hread p hpU, hread t htU]
      _ ≤ ‖L p - L t‖ := hlocal
      _ = dist p t := by rw [← dist_eq_norm, ← hdist p hpU t htU]
      _ = (1 : ℝ≥0) * dist p t := by simp

theorem costa_positive_weight_global_limit_torus_value_memHolder_one
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (α : ℝ≥0)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (u : ∀ n, CostaPhysicalHoleWeightedSource hHM (ε n) (hε n) α)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (D : CostaActualSaddleAwayDiagonalData hHM α ε hε u) :
    MemHolder 1 (costaActualSaddleAwayLimitValueOnTorus D) := by
  have hcontinuous := costaActualSaddleAwayLimitValueOnTorus_continuous hu D
  let f : C(CostaParameterTorus, ℝ) :=
    ⟨costaActualSaddleAwayLimitValueOnTorus D, hcontinuous⟩
  change MemHolder 1 f
  apply compact_memHolder_of_locally_holder 1 f
  intro q
  obtain ⟨U, hU, hqU, K, hK⟩ :=
    costa_actual_saddle_away_value_locally_lipschitz_on_torus hHM α ε hε u hu D q
  exact ⟨U, hU, hqU, K, (by simpa [f] using hK.holderOnWith)⟩

end SteklovLean.Costa

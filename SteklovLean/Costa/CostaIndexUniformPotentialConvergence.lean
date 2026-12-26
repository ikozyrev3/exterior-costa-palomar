module

public import SteklovLean.Costa.CostaIndexGlobalPotentialConvergence
public import SteklovLean.Costa.CostaSecondVariationPairing

@[expose] public section

/-! # Uniform zeroth-order cutoff convergence on the Costa index space

The global cutoff-squared Jacobi density converges for each fixed test. This
module upgrades that statement to the coordinate unit sphere of the actual
five-dimensional negative subspace by using a single integrable majorant for
all basis combinations.
-/

noncomputable section

namespace SteklovLean.Costa

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff Topology

local notation "J" => 𝓘(ℝ, ℂ)

local instance costaUniformPotentialRiemannianBundle :
    RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle

local instance costaUniformPotentialContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ (fun q : costaRegularTorusOpen => TangentSpace J q) := by
  exact costaIntrinsicContinuousRiemannianBundle

variable {n : ℕ} [NeZero n]

/-- The coordinate realization of a finite-dimensional Costa test subspace. -/
def costaIndexCoordinateTestMap (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) :
    (Fin n → ℝ) →ₗ[ℝ] costaC1CompactTestSpace where
  toFun x := W.subtype (b.equivFun.symm x)
  map_add' x y := by
    apply Subtype.ext
    funext q
    simp [map_add]
  map_smul' a x := by
    apply Subtype.ext
    funext q
    simp [map_smul]


theorem costaIndexCoordinateTestMap_apply_eq_sum
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) (x : Fin n → ℝ) :
    costaIndexCoordinateTestMap W b x =
      ∑ i, x i • W.subtype (b i) := by
  apply Subtype.ext
  funext q
  simp [costaIndexCoordinateTestMap]

/-- The squared-cutoff integral of the original Jacobi density, before the
cutoff is applied to the test function itself. -/
def costaIndexGlobalCutoffBaseForm
    (δ : ℝ) (u : costaC1CompactTestSpace) : ℝ :=
  ∫ q, (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 *
    costaSecondVariationDensity (u : costaRegularTorusOpen → ℝ) q
    ∂costaInducedAreaMeasure


theorem costaIndexGlobalCutoff_mem_unit_interval
    (δ : ℝ) (q : costaRegularTorusOpen) :
    0 ≤ costaIndexGlobalSmoothLogCutoff δ q ∧
      costaIndexGlobalSmoothLogCutoff δ q ≤ 1 := by
  unfold costaIndexGlobalSmoothLogCutoff costaIndexSmoothLogCutoffProfile
  split_ifs with h
  · simp
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The polarized Jacobi density after multiplying the integrand by the
square of the actual global Costa cutoff. -/
def costaIndexGlobalCutoffPairingDensity
    (δ : ℝ) (u v : costaRegularTorusOpen → ℝ) :
    costaRegularTorusOpen → ℝ := fun q =>
  (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 *
    costaSecondVariationPairingDensity u v q

theorem integrable_costaIndexGlobalCutoffPairingDensity
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1)
    (u v : costaC1CompactTestSpace) :
    Integrable (costaIndexGlobalCutoffPairingDensity δ
      (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ))
      costaInducedAreaMeasure := by
  have hbase := integrable_costaSecondVariationPairingDensity
    (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ)
    u.property.1 v.property.1 u.property.2
  have hη : Continuous (fun q : costaRegularTorusOpen =>
      (costaIndexGlobalSmoothLogCutoff δ q) ^ 2) :=
    ((costaIndexGlobalSmoothLogCutoff_contMDiff δ hδ hδone).continuous.pow 2)
  have hηmeas : AEStronglyMeasurable
      (fun q : costaRegularTorusOpen =>
        (costaIndexGlobalSmoothLogCutoff δ q) ^ 2) costaInducedAreaMeasure :=
    hη.aestronglyMeasurable
  have hbound : ∀ᵐ q ∂costaInducedAreaMeasure,
      ‖(costaIndexGlobalSmoothLogCutoff δ q) ^ 2‖ ≤ 1 := by
    filter_upwards with q
    obtain ⟨hη0, hη1⟩ := costaIndexGlobalCutoff_mem_unit_interval δ q
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  change Integrable (fun q => (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 *
    costaSecondVariationPairingDensity
      (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ) q)
    costaInducedAreaMeasure
  exact hbase.bdd_mul hηmeas hbound

/-- The actual Costa Jacobi pairing with the cutoff square inserted into the
integral. -/
def costaIndexGlobalCutoffPairing
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1) :
    LinearMap.BilinMap ℝ costaC1CompactTestSpace ℝ :=
  LinearMap.mk₂ ℝ (fun u v =>
      ∫ q, costaIndexGlobalCutoffPairingDensity δ
        (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ) q
        ∂costaInducedAreaMeasure)
    (by
      intro u v w
      have hiu := integrable_costaIndexGlobalCutoffPairingDensity
        δ hδ hδone u w
      have hiv := integrable_costaIndexGlobalCutoffPairingDensity
        δ hδ hδone v w
      have hpoint : (fun q => costaIndexGlobalCutoffPairingDensity δ
          ((u + v : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ)
          (w : costaRegularTorusOpen → ℝ) q) = fun q =>
          costaIndexGlobalCutoffPairingDensity δ
            (u : costaRegularTorusOpen → ℝ) (w : costaRegularTorusOpen → ℝ) q +
          costaIndexGlobalCutoffPairingDensity δ
            (v : costaRegularTorusOpen → ℝ) (w : costaRegularTorusOpen → ℝ) q := by
        funext q
        simp [costaIndexGlobalCutoffPairingDensity,
          costaSecondVariationPairingDensity,
          SteklovLean.ContGrad.grad_add, u.property.1.mdifferentiable,
          v.property.1.mdifferentiable, inner_add_left, add_mul, mul_add]
        ring
      change (∫ q, costaIndexGlobalCutoffPairingDensity δ
          ((u + v : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ)
          (w : costaRegularTorusOpen → ℝ) q ∂costaInducedAreaMeasure) = _
      rw [hpoint, integral_add hiu hiv])
    (by
      intro a u v
      have hi := integrable_costaIndexGlobalCutoffPairingDensity
        δ hδ hδone u v
      have hpoint : (fun q => costaIndexGlobalCutoffPairingDensity δ
          ((a • u : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ)
          (v : costaRegularTorusOpen → ℝ) q) = fun q =>
          a * costaIndexGlobalCutoffPairingDensity δ
            (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ) q := by
        funext q
        simp [costaIndexGlobalCutoffPairingDensity,
          costaSecondVariationPairingDensity,
          SteklovLean.ContGrad.grad_smul, u.property.1.mdifferentiable,
          Pi.smul_apply, smul_eq_mul, inner_smul_left, mul_assoc, mul_left_comm]
        ring
      change (∫ q, costaIndexGlobalCutoffPairingDensity δ
          ((a • u : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ)
          (v : costaRegularTorusOpen → ℝ) q ∂costaInducedAreaMeasure) = _
      rw [hpoint, integral_const_mul, smul_eq_mul])
    (by
      intro u v w
      have hiu := integrable_costaIndexGlobalCutoffPairingDensity
        δ hδ hδone u v
      have hiw := integrable_costaIndexGlobalCutoffPairingDensity
        δ hδ hδone u w
      have hpoint : (fun q => costaIndexGlobalCutoffPairingDensity δ
          (u : costaRegularTorusOpen → ℝ)
          ((v + w : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ) q) = fun q =>
          costaIndexGlobalCutoffPairingDensity δ
            (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ) q +
          costaIndexGlobalCutoffPairingDensity δ
            (u : costaRegularTorusOpen → ℝ) (w : costaRegularTorusOpen → ℝ) q := by
        funext q
        simp [costaIndexGlobalCutoffPairingDensity,
          costaSecondVariationPairingDensity,
          SteklovLean.ContGrad.grad_add, v.property.1.mdifferentiable,
          w.property.1.mdifferentiable, inner_add_right, mul_add]
        ring
      change (∫ q, costaIndexGlobalCutoffPairingDensity δ
          (u : costaRegularTorusOpen → ℝ)
          ((v + w : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ) q
          ∂costaInducedAreaMeasure) = _
      rw [hpoint, integral_add hiu hiw])
    (by
      intro a u v
      have hi := integrable_costaIndexGlobalCutoffPairingDensity
        δ hδ hδone u v
      have hpoint : (fun q => costaIndexGlobalCutoffPairingDensity δ
          (u : costaRegularTorusOpen → ℝ)
          ((a • v : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ) q) = fun q =>
          a * costaIndexGlobalCutoffPairingDensity δ
            (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ) q := by
        funext q
        simp [costaIndexGlobalCutoffPairingDensity,
          costaSecondVariationPairingDensity,
          SteklovLean.ContGrad.grad_smul, v.property.1.mdifferentiable,
          Pi.smul_apply, smul_eq_mul, inner_smul_right, mul_assoc, mul_left_comm]
        ring
      change (∫ q, costaIndexGlobalCutoffPairingDensity δ
          (u : costaRegularTorusOpen → ℝ)
          ((a • v : costaC1CompactTestSpace) : costaRegularTorusOpen → ℝ) q
          ∂costaInducedAreaMeasure) = _
      rw [hpoint, integral_const_mul, smul_eq_mul])

@[simp]
theorem costaIndexGlobalCutoffPairing_apply
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1)
    (u v : costaC1CompactTestSpace) :
    costaIndexGlobalCutoffPairing δ hδ hδone u v =
      ∫ q, costaIndexGlobalCutoffPairingDensity δ
        (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ) q
        ∂costaInducedAreaMeasure := rfl


theorem costaIndexGlobalCutoffPairing_self
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1)
    (u : costaC1CompactTestSpace) :
    costaIndexGlobalCutoffPairing δ hδ hδone u u =
      costaIndexGlobalCutoffBaseForm δ u := by
  rw [costaIndexGlobalCutoffPairing_apply]
  unfold costaIndexGlobalCutoffBaseForm
  apply integral_congr_ae
  filter_upwards with q
  have hdiag : costaSecondVariationPairingDensity
      (u : costaRegularTorusOpen → ℝ) (u : costaRegularTorusOpen → ℝ) q =
      costaSecondVariationDensity (u : costaRegularTorusOpen → ℝ) q := by
    rw [costaSecondVariationPairingDensity, costaSecondVariationDensity,
      real_inner_self_eq_norm_sq, SteklovLean.ContGrad.norm_grad]
    simp [pow_two]
    ring
  simp [costaIndexGlobalCutoffPairingDensity, hdiag]

theorem costaIndexGlobalCutoffPairing_integral_tendsto
    (u v : costaC1CompactTestSpace) :
    Tendsto (fun δ : ℝ => ∫ q,
        (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 *
          costaSecondVariationPairingDensity
            (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ) q
          ∂costaInducedAreaMeasure)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (𝓝 (costaSecondVariationPairing u v)) := by
  have hpair := integrable_costaSecondVariationPairingDensity
    (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ)
    u.property.1 v.property.1 u.property.2
  simpa [costaSecondVariationPairing_apply] using
    tendsto_integral_costaIndexGlobalSmoothLogCutoff_sq_mul_integrable
      (costaSecondVariationPairingDensity
        (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ)) hpair

theorem costaIndex_bilin_double_sum
    (B : LinearMap.BilinMap ℝ costaC1CompactTestSpace ℝ)
    (f : Fin n → costaC1CompactTestSpace) (x : Fin n → ℝ) :
    B (∑ i, x i • f i) (∑ j, x j • f j) =
      ∑ i, ∑ j, x i * x j * B (f i) (f j) := by
  calc
    B (∑ i, x i • f i) (∑ j, x j • f j) =
        ∑ i, B (x i • f i) (∑ j, x j • f j) :=
      LinearMap.map_sum₂ B Finset.univ (fun i => x i • f i)
        (∑ j, x j • f j)
    _ = ∑ i, (B.flip (∑ j, x j • f j)) (x i • f i) := by
      simp only [LinearMap.flip_apply]
    _ = ∑ i, ∑ j, (B.flip (x j • f j)) (x i • f i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact LinearMap.map_sum₂ B.flip Finset.univ
        (fun j => x j • f j) (x i • f i)
    _ = ∑ i, ∑ j, B (x i • f i) (x j • f j) := by
      simp only [LinearMap.flip_apply]
    _ = ∑ i, ∑ j, x i * x j * B (f i) (f j) := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem costaIndexCoordinateTestMap_pairing_expansion
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W)
    (B : LinearMap.BilinMap ℝ costaC1CompactTestSpace ℝ)
    (x : Fin n → ℝ) :
    B (costaIndexCoordinateTestMap W b x)
      (costaIndexCoordinateTestMap W b x) =
      ∑ i, ∑ j, x i * x j * B (W.subtype (b i)) (W.subtype (b j)) := by
  rw [costaIndexCoordinateTestMap_apply_eq_sum]
  exact costaIndex_bilin_double_sum B (fun i => W.subtype (b i)) x

theorem costaIndex_cutoffBaseForm_coordinate_expansion
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ < 1)
    (x : Fin n → ℝ) :
    costaIndexGlobalCutoffBaseForm δ (costaIndexCoordinateTestMap W b x) =
      ∑ i, ∑ j, x i * x j *
        costaIndexGlobalCutoffPairing δ hδ hδone
          (W.subtype (b i)) (W.subtype (b j)) := by
  rw [← costaIndexGlobalCutoffPairing_self δ hδ hδone
      (costaIndexCoordinateTestMap W b x)]
  exact costaIndexCoordinateTestMap_pairing_expansion W b
    (costaIndexGlobalCutoffPairing δ hδ hδone) x

theorem costaIndex_baseForm_coordinate_expansion
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) (x : Fin n → ℝ) :
    costaSecondVariationForm
        (costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ) =
      ∑ i, ∑ j, x i * x j *
        costaSecondVariationPairing (W.subtype (b i)) (W.subtype (b j)) := by
  rw [← costaSecondVariationPairing_self (costaIndexCoordinateTestMap W b x)]
  exact costaIndexCoordinateTestMap_pairing_expansion W b
    costaSecondVariationPairing x

theorem costaIndexGlobalCutoffPairing_entry_tendsto
    (u v : costaC1CompactTestSpace) :
    Tendsto (fun δ : ℝ => ∫ q,
        (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 *
          costaSecondVariationPairingDensity
            (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ) q
          ∂costaInducedAreaMeasure)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (𝓝 (costaSecondVariationPairing u v)) :=
  costaIndexGlobalCutoffPairing_integral_tendsto u v

theorem costaIndexGlobalCutoffPairing_entry_eventually_close
    (u v : costaC1CompactTestSpace) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
      |(∫ q, (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 *
          costaSecondVariationPairingDensity
            (u : costaRegularTorusOpen → ℝ) (v : costaRegularTorusOpen → ℝ) q
          ∂costaInducedAreaMeasure) - costaSecondVariationPairing u v| < ε := by
  have hconv := costaIndexGlobalCutoffPairing_entry_tendsto u v
  have hevent := hconv.eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [hevent] with δ hδ
  simpa [Real.dist_eq, abs_sub_comm] using hδ

/-- The cutoff-squared original Costa form converges uniformly on the
coordinate unit sphere of every finite-dimensional subspace of the actual
C¹ compactly supported test space. The proof uses the finite polarized
matrix of the genuine Costa form and the actual induced-area DCT. -/
theorem costaIndexGlobalCutoffBaseForm_uniform_tendsto_on_basis_sphere
    (W : Submodule ℝ costaC1CompactTestSpace)
    (b : Module.Basis (Fin n) ℝ W) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
        ∀ x ∈ Metric.sphere (0 : Fin n → ℝ) 1,
          |costaIndexGlobalCutoffBaseForm δ
              (costaIndexCoordinateTestMap W b x) -
            costaSecondVariationForm
              (costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ)| < ε := by
  intro ε hε
  let e : Fin n → costaC1CompactTestSpace := fun i => W.subtype (b i)
  have hentry (i j : Fin n) :
      ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
        |(∫ q, (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 *
            costaSecondVariationPairingDensity
              (e i : costaRegularTorusOpen → ℝ)
              (e j : costaRegularTorusOpen → ℝ) q
            ∂costaInducedAreaMeasure) - costaSecondVariationPairing (e i) (e j)| <
          ε / (2 * (n:ℝ)^2) :=
    costaIndexGlobalCutoffPairing_entry_eventually_close (e i) (e j)
      (by
        have h0 : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
        positivity)
  have hall : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ i j : Fin n,
        |(∫ q, (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 *
            costaSecondVariationPairingDensity
              (e i : costaRegularTorusOpen → ℝ)
              (e j : costaRegularTorusOpen → ℝ) q
            ∂costaInducedAreaMeasure) - costaSecondVariationPairing (e i) (e j)| <
          ε / (2 * (n:ℝ)^2) := by
    exact Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hentry i j
  have hltOne : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Ioi 0), δ < 1 := by
    have hlt' : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), δ < 1 :=
      Iio_mem_nhds (a := (1 : ℝ)) (b := 0) (by norm_num)
    exact hlt'.filter_mono nhdsWithin_le_nhds
  filter_upwards [hall, self_mem_nhdsWithin, hltOne] with δ hentries hδ hδone
  intro x hx
  have hδpos : 0 < δ := hδ
  have hxnorm : ‖x‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hx
  have hxcoord (i : Fin n) : |x i| ≤ 1 := by
    have hcoord : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
    simpa [Real.norm_eq_abs, hxnorm] using hcoord
  have hcut := costaIndex_cutoffBaseForm_coordinate_expansion
    W b δ hδpos hδone x
  have hbase := costaIndex_baseForm_coordinate_expansion W b x
  have hdiff :
      costaIndexGlobalCutoffBaseForm δ (costaIndexCoordinateTestMap W b x) -
        costaSecondVariationForm
          (costaIndexCoordinateTestMap W b x : costaRegularTorusOpen → ℝ) =
        ∑ i, ∑ j, x i * x j *
          ((∫ q, (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 *
              costaSecondVariationPairingDensity
                (e i : costaRegularTorusOpen → ℝ)
                (e j : costaRegularTorusOpen → ℝ) q
              ∂costaInducedAreaMeasure) - costaSecondVariationPairing (e i) (e j)) := by
    rw [hcut, hbase]
    simp only [costaIndexGlobalCutoffPairing_apply,
      costaIndexGlobalCutoffPairingDensity]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [e]
    ring
  have hterm (i j : Fin n) :
      |x i * x j *
          ((∫ q, (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 *
              costaSecondVariationPairingDensity
                (e i : costaRegularTorusOpen → ℝ)
                (e j : costaRegularTorusOpen → ℝ) q
              ∂costaInducedAreaMeasure) - costaSecondVariationPairing (e i) (e j))| ≤
        ε / (2 * (n:ℝ)^2) := by
    have hprod : |x i * x j| ≤ 1 := by
      rw [abs_mul]
      calc
        |x i| * |x j| ≤ 1 * 1 :=
          mul_le_mul (hxcoord i) (hxcoord j) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    calc
      _ = |x i * x j| *
          |(∫ q, (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 *
              costaSecondVariationPairingDensity
                (e i : costaRegularTorusOpen → ℝ)
                (e j : costaRegularTorusOpen → ℝ) q
              ∂costaInducedAreaMeasure) - costaSecondVariationPairing (e i) (e j)| := by
        rw [abs_mul]
      _ ≤ |(∫ q, (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 *
              costaSecondVariationPairingDensity
                (e i : costaRegularTorusOpen → ℝ)
                (e j : costaRegularTorusOpen → ℝ) q
              ∂costaInducedAreaMeasure) - costaSecondVariationPairing (e i) (e j)| :=
        mul_le_of_le_one_left (abs_nonneg _) hprod
      _ ≤ ε / (2 * (n:ℝ)^2) := (hentries i j).le
  calc
    _ = |∑ i, ∑ j, x i * x j *
          ((∫ q, (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 *
              costaSecondVariationPairingDensity
                (e i : costaRegularTorusOpen → ℝ)
                (e j : costaRegularTorusOpen → ℝ) q
              ∂costaInducedAreaMeasure) - costaSecondVariationPairing (e i) (e j))| :=
      congrArg abs hdiff
    _ ≤ ∑ i, ∑ j, |x i * x j *
          ((∫ q, (costaIndexGlobalSmoothLogCutoff δ q) ^ 2 *
              costaSecondVariationPairingDensity
                (e i : costaRegularTorusOpen → ℝ)
                (e j : costaRegularTorusOpen → ℝ) q
              ∂costaInducedAreaMeasure) - costaSecondVariationPairing (e i) (e j))| := by
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      exact Finset.sum_le_sum fun i hi => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ε / (2 * (n:ℝ)^2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact hterm i j
    _ = ε / 2 := by
      have h0 : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    _ < ε := by linarith


end SteklovLean.Costa



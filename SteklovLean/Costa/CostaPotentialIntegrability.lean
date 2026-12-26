module

public import SteklovLean.Costa.SmoothConormalScale
public import SteklovLean.MeasureFinite

@[expose] public section

/-! Compact-support integrability for the actual Costa curvature potential. -/

noncomputable section
set_option linter.style.haveILetI false
namespace SteklovLean.Costa

open Bundle MeasureTheory Manifold
open scoped Bundle Manifold Topology ContDiff

local notation "J" => 𝓘(ℝ, ℂ)
local notation "b" => Complex.basisOneI

local instance costaPotentialRiemannianBundle :
    RiemannianBundle (fun q : costaRegularTorusOpen => TangentSpace J q) :=
  costaIntrinsicRiemannianBundle

local instance costaPotentialContinuousRiemannianBundle :
    IsContinuousRiemannianBundle ℂ (fun q : costaRegularTorusOpen => TangentSpace J q) := by
  exact costaIntrinsicContinuousRiemannianBundle

/-- The canonical Riemannian area measure for the actual Costa immersion's
pullback metric on its regular punctured-torus carrier. -/
noncomputable def costaInducedAreaMeasure : Measure costaRegularTorusOpen := by
  letI := costaIntrinsicRiemannianBundle
  letI := costaIntrinsicContinuousRiemannianBundle
  exact (SteklovLean.existsUnique_riemannianMeasure J
    (Module.Basis.addHaar b) b).choose

/-- The full geometric potential is continuous on the actual Costa carrier.
The proof uses the exact compactified Gauss-normal identity
`|dN|² = g |A|²` and the strictly positive actual conformal metric factor. -/
lemma continuous_costaSquaredSecondFundamentalForm :
    Continuous costaSquaredSecondFundamentalForm := by
  have hpotential : Continuous (fun q : costaRegularTorusOpen =>
      costaCompactifiedPotential q.val) :=
    continuous_costaCompactifiedPotential.comp continuous_subtype_val
  have hfactor : Continuous costaConformalMetricFactor :=
    contMDiff_costaConformalMetricFactor.continuous
  have hratio : Continuous (fun q : costaRegularTorusOpen =>
      costaCompactifiedPotential q.val / costaConformalMetricFactor q) :=
    hpotential.div hfactor (fun q => ne_of_gt (costaConformalMetricFactor_pos q))
  have heq : (fun q : costaRegularTorusOpen =>
      costaCompactifiedPotential q.val / costaConformalMetricFactor q) =
      costaSquaredSecondFundamentalForm := by
    funext q
    rw [costaCompactifiedPotential_eq_geometric]
    field_simp [ne_of_gt (costaConformalMetricFactor_pos q)]
  exact heq ▸ hratio

/-- The canonical actual Costa area is finite on compact subsets, by local
finiteness of Riemannian volume for its genuine induced metric. -/
theorem isFiniteMeasureOnCompacts_costaInducedAreaMeasure :
    IsFiniteMeasureOnCompacts costaInducedAreaMeasure := by
  letI := costaIntrinsicRiemannianBundle
  letI := costaIntrinsicContinuousRiemannianBundle
  change IsFiniteMeasureOnCompacts
    (SteklovLean.riemannianMeasure (M := costaRegularTorusOpen) J
      (Module.Basis.addHaar b) b)
  exact SteklovLean.isFiniteMeasureOnCompacts_riemannianMeasure
    (M := costaRegularTorusOpen) J (Module.Basis.addHaar b) b

/-- Every continuous compactly supported scalar on the actual Costa carrier
is integrable for its canonical induced-area measure. -/
theorem integrable_costaInducedAreaMeasure_of_continuous_hasCompactSupport
    (f : costaRegularTorusOpen → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) : Integrable f costaInducedAreaMeasure := by
  letI : IsFiniteMeasureOnCompacts costaInducedAreaMeasure :=
    isFiniteMeasureOnCompacts_costaInducedAreaMeasure
  exact hf.integrable_of_hasCompactSupport hfc

/-- The actual squared norm `|A|²` times any continuous compactly supported
test density is integrable on the Costa surface with its induced area. -/
theorem integrable_costaSquaredSecondFundamentalForm_mul_continuous_hasCompactSupport
    (f : costaRegularTorusOpen → ℝ) (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    Integrable (fun q => costaSquaredSecondFundamentalForm q * f q)
      costaInducedAreaMeasure := by
  have hprod : Continuous (fun q : costaRegularTorusOpen =>
      costaSquaredSecondFundamentalForm q * f q) :=
    continuous_costaSquaredSecondFundamentalForm.mul hf
  exact integrable_costaInducedAreaMeasure_of_continuous_hasCompactSupport
    _ hprod hfc.mul_left

/-- The potential term in the actual Costa second variation is integrable for
every continuous compactly supported test function. -/
theorem integrable_costaPotentialTerm_of_continuous_hasCompactSupport
    (u : costaRegularTorusOpen → ℝ) (hu : Continuous u)
    (huc : HasCompactSupport u) :
    Integrable (fun q => costaSquaredSecondFundamentalForm q * u q ^ 2)
      costaInducedAreaMeasure := by
  have hu2 : Continuous (fun q => u q ^ 2) := hu.pow 2
  have huc2 : HasCompactSupport (fun q => u q ^ 2) := by
    have hEq : (fun q => u q ^ 2) = u * u := by
      funext q
      simp [pow_two]
    rw [hEq]
    exact huc.mul_left
  exact integrable_costaSquaredSecondFundamentalForm_mul_continuous_hasCompactSupport
    _ hu2 huc2

/-- The Dirichlet density in the actual Costa second variation is integrable
for every C¹ compactly supported test function. -/
theorem integrable_costaDirichletDensity_of_contMDiff_hasCompactSupport
    (u : costaRegularTorusOpen → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u)
    (huc : HasCompactSupport u) :
    Integrable (fun q => SteklovLean.Pointwise.dfNorm 𝓘(ℝ, ℂ) u q ^ 2)
      costaInducedAreaMeasure := by
  have hnorm : Continuous (SteklovLean.Pointwise.dfNorm 𝓘(ℝ, ℂ) u) :=
    SteklovLean.ContGrad.continuous_dfNorm_of_contMDiff 𝓘(ℝ, ℂ) hu
  have hnormc : HasCompactSupport (SteklovLean.Pointwise.dfNorm 𝓘(ℝ, ℂ) u) :=
    SteklovLean.ContGrad.hasCompactSupport_dfNorm 𝓘(ℝ, ℂ) huc
  have hnormsq : Continuous (fun q =>
      SteklovLean.Pointwise.dfNorm 𝓘(ℝ, ℂ) u q ^ 2) := hnorm.pow 2
  have hnormsqc : HasCompactSupport (fun q =>
      SteklovLean.Pointwise.dfNorm 𝓘(ℝ, ℂ) u q ^ 2) := by
    have heq : (fun q => SteklovLean.Pointwise.dfNorm 𝓘(ℝ, ℂ) u q ^ 2) =
        SteklovLean.Pointwise.dfNorm 𝓘(ℝ, ℂ) u * SteklovLean.Pointwise.dfNorm 𝓘(ℝ, ℂ) u := by
      funext q
      simp [pow_two]
    rw [heq]
    exact hnormc.mul_left
  have hdf : Integrable (fun q =>
      SteklovLean.Pointwise.dfNorm 𝓘(ℝ, ℂ) u q ^ 2) costaInducedAreaMeasure :=
    integrable_costaInducedAreaMeasure_of_continuous_hasCompactSupport _ hnormsq hnormsqc
  exact hdf

/-- The pointwise `dfNorm` density is exactly the squared norm of the actual
metric gradient, so it is the article's intrinsic Dirichlet density. -/
theorem costaDirichletDensity_eq_gradient_norm_sq
    (u : costaRegularTorusOpen → ℝ) (q : costaRegularTorusOpen) :
    SteklovLean.Pointwise.dfNorm 𝓘(ℝ, ℂ) u q ^ 2 =
      ‖SteklovLean.ContGrad.grad 𝓘(ℝ, ℂ) u q‖ ^ 2 := by
  rw [SteklovLean.ContGrad.norm_grad]

/-- The genuine scalar second-variation density of the Costa immersion, with
the actual induced metric, geometric |A|², and canonical area measure. -/
def costaSecondVariationDensity (u : costaRegularTorusOpen → ℝ) :
    costaRegularTorusOpen → ℝ := fun q =>
  SteklovLean.Pointwise.dfNorm 𝓘(ℝ, ℂ) u q ^ 2 -
    costaSquaredSecondFundamentalForm q * u q ^ 2

/-- The actual Costa second-variation form on a compactly supported scalar.
The base Costa surface has no boundary, so this is precisely its interior
Dirichlet-minus-curvature integral. -/
noncomputable def costaSecondVariationForm (u : costaRegularTorusOpen → ℝ) : ℝ :=
  ∫ q, costaSecondVariationDensity u q ∂costaInducedAreaMeasure

/-- The actual Costa second-variation density is integrable for every C¹
compactly supported test, so the quadratic form is finite and well-defined. -/
theorem integrable_costaSecondVariationDensity_of_contMDiff_hasCompactSupport
    (u : costaRegularTorusOpen → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u)
    (huc : HasCompactSupport u) :
    Integrable (costaSecondVariationDensity u) costaInducedAreaMeasure := by
  unfold costaSecondVariationDensity
  exact (integrable_costaDirichletDensity_of_contMDiff_hasCompactSupport u hu huc).sub
    (integrable_costaPotentialTerm_of_continuous_hasCompactSupport u hu.continuous huc)

/-- The actual Costa second-variation density is quadratic under scalar
multiplication of a C¹ test. -/
theorem costaSecondVariationDensity_smul
    (u : costaRegularTorusOpen → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u)
    (c : ℝ) (q : costaRegularTorusOpen) :
    costaSecondVariationDensity (c • u) q = c ^ 2 * costaSecondVariationDensity u q := by
  unfold costaSecondVariationDensity
  have hdf : SteklovLean.Pointwise.dfNorm 𝓘(ℝ, ℂ) (c • u) q =
      |c| * SteklovLean.Pointwise.dfNorm 𝓘(ℝ, ℂ) u q :=
    SteklovLean.MS.dfNorm_smul 𝓘(ℝ, ℂ) c (hu.mdifferentiable (by norm_num) q)
  rw [hdf]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_pow, sq_abs]
  ring

/-- The actual Costa second-variation form is homogeneous of degree two on
C¹ tests. For compactly supported tests, the form is finite by
`integrable_costaSecondVariationDensity_of_contMDiff_hasCompactSupport`. -/
theorem costaSecondVariationForm_smul
    (u : costaRegularTorusOpen → ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u)
    (c : ℝ) :
    costaSecondVariationForm (c • u) = c ^ 2 * costaSecondVariationForm u := by
  unfold costaSecondVariationForm
  have hpoint : (fun q : costaRegularTorusOpen =>
      costaSecondVariationDensity (c • u) q) = fun q =>
      c ^ 2 * costaSecondVariationDensity u q := by
    funext q
    exact costaSecondVariationDensity_smul u hu c q
  rw [hpoint, integral_const_mul]


end SteklovLean.Costa



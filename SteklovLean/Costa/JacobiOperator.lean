module

public import SteklovLean.Costa.IntrinsicCoverLaplacianIdentity
public import SteklovLean.Costa.SecondFundamentalPotential

@[expose] public section

/-! The geometric Jacobi operator of the Costa surface and the space `costaBoundedJacobiFields` of its bounded C² solutions.
The proof of Theorem A uses only that this space has no nonzero element with the symmetries of the Costa surface; this is
`costaNoEquivariantKernel` in `InputFree.KernelFree`. The dimension of the whole space (Nayatani: four) is not used and not proved. -/
noncomputable section
namespace SteklovLean.Costa

def costaJacobiOperator : costaBoundedC2ScalarDomain →ₗ[ℝ] (costaRegularTorusOpen → ℝ) where
  toFun u q := costaIntrinsicScalarLaplacian u q + costaSquaredSecondFundamentalForm q * (u : costaRegularTorusOpen → ℝ) q
  map_add' f g := by
    funext q
    change costaIntrinsicScalarLaplacian (f + g) q + costaSquaredSecondFundamentalForm q * ((f : costaRegularTorusOpen → ℝ) q + (g : costaRegularTorusOpen → ℝ) q) = _
    rw [map_add]
    change (costaIntrinsicScalarLaplacian f q + costaIntrinsicScalarLaplacian g q) + _ =
      (costaIntrinsicScalarLaplacian f q + costaSquaredSecondFundamentalForm q * (f : costaRegularTorusOpen → ℝ) q) +
      (costaIntrinsicScalarLaplacian g q + costaSquaredSecondFundamentalForm q * (g : costaRegularTorusOpen → ℝ) q)
    ring
  map_smul' c f := by
    funext q
    change costaIntrinsicScalarLaplacian (c • f) q + costaSquaredSecondFundamentalForm q * (c * (f : costaRegularTorusOpen → ℝ) q) =
      c * (costaIntrinsicScalarLaplacian f q + costaSquaredSecondFundamentalForm q * (f : costaRegularTorusOpen → ℝ) q)
    rw [map_smul]
    change c * costaIntrinsicScalarLaplacian f q + _ = _
    ring

lemma costaJacobiOperator_apply (u : costaBoundedC2ScalarDomain) (q : costaRegularTorusOpen) :
    costaJacobiOperator u q = costaIntrinsicScalarLaplacian u q +
      costaSquaredSecondFundamentalForm q * (u : costaRegularTorusOpen → ℝ) q := rfl

lemma costaJacobiOperator_conformal (u : costaBoundedC2ScalarDomain) (q : costaRegularTorusOpen) :
    costaConformalMetricFactor q * costaJacobiOperator u q = costaCoverScalarLaplacian u q +
      costaConformalMetricFactor q * costaSquaredSecondFundamentalForm q * (u : costaRegularTorusOpen → ℝ) q := by
  rw [costaJacobiOperator_apply, mul_add, costaIntrinsicScalarLaplacian_scaled]
  ring

def costaBoundedJacobiFields : Submodule ℝ (costaRegularTorusOpen → ℝ) :=
  (LinearMap.ker costaJacobiOperator).map costaBoundedC2ScalarDomain.subtype

lemma mem_costaBoundedJacobiFields_iff (u : costaRegularTorusOpen → ℝ) :
    u ∈ costaBoundedJacobiFields ↔ ∃ hu : u ∈ costaBoundedC2ScalarDomain,
      ∀ q, costaJacobiOperator ⟨u, hu⟩ q = 0 := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f.property, ?_⟩
    intro q
    exact congrFun (LinearMap.mem_ker.mp hf) q
  · rintro ⟨hu, h⟩
    exact ⟨⟨u, hu⟩, LinearMap.mem_ker.mpr (funext h), rfl⟩


end SteklovLean.Costa

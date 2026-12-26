module

public import SteklovLean.Costa.PhysicalHolePolarBulkTrace

@[expose] public section

/-! Identify the pointwise polar divergence with the article's source-space
Dirichlet pairing and weighted flat Laplacian on the exact carrier measure
density. -/

noncomputable section
namespace SteklovLean.Costa

open scoped ContDiff NNReal

/-- On the actual open physical-hole lift, the polar divergence density is
the Euclidean gradient pairing plus the weighted source times the article's
flat Laplacian, read on the exact closed carrier. This is the pointwise
measure-density adapter needed before integrating over the full carrier. -/
theorem costaPhysicalHolePolarGreen_bulkIdentity_eq_carrierDensity
    (hHM : HoffmanMeeks1985CostaEmbeddedness) (ε : ℝ) (hε : 0 < ε)
    (α : ℝ≥0) (u v : CostaPhysicalHoleWeightedSource hHM ε hε α)
    (r θ : ℝ)
    (hz : omega + r • costaPolarUnitDirection θ ∈ costaPhysicalHoleInteriorLift ε) :
    costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, r) +
        r * deriv (fun s : ℝ =>
          costaPhysicalHolePolarRadialFluxField hHM ε hε α u v (θ, s)) r +
        deriv (fun t : ℝ =>
          costaPhysicalHolePolarAngularFluxField hHM ε hε α u v (t, r)) θ =
      r * costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
        (costaPhysicalHoleInteriorReading ε
          ⟨omega + r • costaPolarUnitDirection θ, hz⟩) := by
  have harticle := costaPhysicalHolePolarGreen_bulkIdentity_eq_article
    hHM ε hε α u v r θ hz
  change _ = r * costaPhysicalHoleCarrierPolarGreenBulkDensity hHM ε hε α u v
      (costaPhysicalHoleInteriorReading ε
        ⟨omega + r • costaPolarUnitDirection θ, hz⟩)
  rw [harticle]
  rfl

end SteklovLean.Costa

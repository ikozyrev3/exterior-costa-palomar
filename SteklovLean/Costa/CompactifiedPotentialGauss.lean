module

public import Mathlib.Analysis.Normed.Module.Normalize
public import SteklovLean.Costa.CHMGenusOneChart
public import SteklovLean.Costa.CHMSphereArea
public import SteklovLean.Costa.CompactifiedPotentialCover

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Costa.CHMManifold
end SteklovLean.Costa.CHMManifold

@[expose] public section

/-!
# The compactified potential in terms of the Gauss map

In a conformal coordinate `ζ` with `|dz|² = μ²|dζ|²` the potential is
`8|g_ζ|²/(μ²(1+|g|²)²)`.
-/

noncomputable section
namespace SteklovLean.Costa
open Filter Set Metric Topology Complex CHMManifold

/-- The normal is the stereographic image of `℘'/a = 1/g`. -/
theorem costaGaussNormal_stereographic {z : ℂ} (hz : z ∉ squareLattice) :
    costaGaussNormal z = chmAmbient (chmNormal (wpPrime z / (costaA.re : ℂ))) := by
  have he := congrArg Inv.inv (chmGenusOnePoint_gauss z chmPeriodConstant_one)
  simp only [inv_div] at he
  have ha : costaA = (costaA.re : ℂ) := by apply Complex.ext <;> simp [costaA_im]
  rw [← chmGenusOne_normal hz, chmGenusOneLift_coe hz]
  change chmAmbient (chmNormal ((chmGenusOnePoint z).2 / (chmPeriodConstant 1 : ℂ))) = _
  rw [he, ← ha]

/-- The potential through any holomorphic function whose stereographic image is
the normal near the point. -/
theorem costaPotential_of_gauss {q : ℂ → ℂ} {q' z : ℂ} (hz : z ∉ squareLattice)
    (hq : HasDerivAt q q' z)
    (hN : costaGaussNormal =ᶠ[𝓝 z] chmAmbient ∘ chmNormal ∘ q) :
    costaCompactifiedPotentialCover z = 8 * ‖q'‖^2 / (1 + ‖q z‖^2)^2 := by
  have h1 : costaGaussNormalCoverEnergy z = chmNormalEnergy (chmAmbient ∘ chmNormal ∘ q) z := by
    have h : fderiv ℝ costaGaussNormal z = fderiv ℝ (chmAmbient ∘ chmNormal ∘ q) z := hN.fderiv_eq
    unfold costaGaussNormalCoverEnergy chmNormalEnergy
    exact congrArg (fun L : ℂ →L[ℝ] CostaAmbient => ‖L 1‖^2 + ‖L I‖^2) h
  exact (costaCompactifiedPotentialCover_of_nonlattice hz).trans (h1.trans (chmNormal_energy hq))

/-- The formula with `1/g = ℘'/a`, at every point other than the planar end,
in particular at both catenoidal ends. -/
theorem costaPotential_inverse_gauss {z w' : ℂ} (hz : z ∉ squareLattice)
    (hw : HasDerivAt wpPrime w' z) :
    costaCompactifiedPotentialCover z =
      8 * ‖w' / (costaA.re : ℂ)‖^2 / (1 + ‖wpPrime z / (costaA.re : ℂ)‖^2)^2 := by
  have ho : ∀ᶠ y in 𝓝 z, y ∉ squareLattice :=
    squarePeriods.isClosed_lattice.isOpen_compl.mem_nhds hz
  have hN : costaGaussNormal =ᶠ[𝓝 z]
      chmAmbient ∘ chmNormal ∘ fun y => wpPrime y / (costaA.re : ℂ) :=
    ho.mono fun y hy => by
      simp only [Function.comp_apply]
      exact costaGaussNormal_stereographic hy
  have hq : HasDerivAt (fun y => wpPrime y / (costaA.re : ℂ)) (w' / (costaA.re : ℂ)) z :=
    hw.div_const _
  have h := costaPotential_of_gauss hz hq hN
  beta_reduce at h
  exact h


end SteklovLean.Costa

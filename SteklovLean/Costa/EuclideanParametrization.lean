module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.Immersion
public import SteklovLean.Costa.GlobalConformality
public import SteklovLean.Costa.GlobalSmoothness

@[expose] public section

/-! The actual Costa maps in Euclidean three-space, with their computed differential. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Manifold
open scoped Manifold ContDiff

abbrev CostaAmbient := EuclideanSpace ℝ (Fin 3)

def costaAmbientCoordinates : (Fin 3 → ℝ) ≃L[ℝ] CostaAmbient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm

def costaEuclideanCover (z : ℂ) : CostaAmbient := costaAmbientCoordinates (costaGlobalParametrization z)

def costaEuclideanTorusMap (q : costaRegularTorusOpen) : CostaAmbient :=
  costaAmbientCoordinates (costaSmoothTorusMap q)

def costaEuclideanDifferential (z : ℂ) : ℂ →L[ℝ] CostaAmbient :=
  costaAmbientCoordinates.toContinuousLinearMap.comp (saddleRealDifferential z)

lemma costaEuclideanCover_apply (z : ℂ) (j : Fin 3) :
    costaEuclideanCover z j = costaGlobalParametrization z j := rfl

lemma costaEuclideanTorusMap_lift {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaEuclideanTorusMap ⟨(z : CostaParameterTorus), (mem_costaRegularTorusDomain z).mpr hz⟩ =
      costaEuclideanCover z := by
  unfold costaEuclideanTorusMap costaEuclideanCover
  rw [costaSmoothTorusMap_lift hz]

lemma contMDiff_costaEuclideanTorusMap :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, CostaAmbient) ∞ costaEuclideanTorusMap := by
  exact costaAmbientCoordinates.toContinuousLinearMap.contMDiff.comp contMDiff_costaSmoothTorusMap

lemma hasFDerivAt_costaEuclideanCover {z : ℂ} (hz : z ∈ costaRegularParameters) :
    HasFDerivAt costaEuclideanCover (costaEuclideanDifferential z) z :=
  costaAmbientCoordinates.toContinuousLinearMap.hasFDerivAt.comp z (hasFDerivAt_costaGlobalParametrization hz)

lemma fderiv_costaEuclideanCover {z : ℂ} (hz : z ∈ costaRegularParameters) :
    fderiv ℝ costaEuclideanCover z = costaEuclideanDifferential z :=
  (hasFDerivAt_costaEuclideanCover hz).fderiv

lemma contDiffAt_costaEuclideanCover {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ContDiffAt ℝ ∞ costaEuclideanCover z :=
  costaAmbientCoordinates.contDiff.contDiffAt.comp z (contDiffAt_costaGlobalParametrization hz)

lemma costaEuclideanDifferential_injective {z : ℂ} (hz : z ∈ costaRegularParameters) :
    Function.Injective (costaEuclideanDifferential z) :=
  costaAmbientCoordinates.injective.comp (costaRealDifferential_injective hz)

lemma costaEuclideanCover_add_period {z : ℂ} (hz : z ∉ squareLattice) (l : squareLattice) :
    costaEuclideanCover (z + l) = costaEuclideanCover z := by
  unfold costaEuclideanCover
  rw [costaGlobalParametrization_add_period hz l]

lemma costaEuclideanCover_omega : costaEuclideanCover omega = 0 := by
  simp [costaEuclideanCover, costaGlobalParametrization_omega]

/-- Extend the computed injective tangent differential by a genuine normal complement. -/
lemma exists_costa_tangent_extension {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ∃ B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient, ∀ v : ℂ, B (v, 0) = costaEuclideanDifferential z v := by
  let A := costaEuclideanDifferential z
  have hA : Function.Injective A := costaEuclideanDifferential_injective hz
  obtain ⟨K, hK⟩ := (LinearMap.range A.toLinearMap).exists_isCompl
  let eA : ℂ ≃ₗ[ℝ] LinearMap.range A.toLinearMap := LinearEquiv.ofInjective A.toLinearMap hA
  have hdim : Module.finrank ℝ K = 1 := by
    have h := Submodule.finrank_add_eq_of_isCompl hK
    rw [← eA.finrank_eq] at h
    norm_num [CostaAmbient, finrank_euclideanSpace] at h ⊢
    omega
  let eK : ℝ ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq ℝ K (by simpa using hdim.symm)
  let B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient :=
    ((eA.prodCongr eK).trans (Submodule.prodEquivOfIsCompl _ _ hK)).toContinuousLinearEquiv
  refine ⟨B, ?_⟩
  intro v
  change (eA v : CostaAmbient) + (eK 0 : K) = A v
  simp [eA]

def costaNormalAugmentation (B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient) (p : ℂ × ℝ) : CostaAmbient :=
  costaEuclideanCover p.1 + B (0, p.2)

lemma hasFDerivAt_costaNormalAugmentation {z : ℂ} (hz : z ∈ costaRegularParameters)
    (B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient) (hB : ∀ v : ℂ, B (v, 0) = costaEuclideanDifferential z v) :
    HasFDerivAt (costaNormalAugmentation B) B.toContinuousLinearMap (z, 0) := by
  have hfst : HasFDerivAt (Prod.fst : ℂ × ℝ → ℂ) (ContinuousLinearMap.fst ℝ ℂ ℝ) (z, 0) := hasFDerivAt_fst
  have h₁ := (hasFDerivAt_costaEuclideanCover hz).comp (z, (0 : ℝ)) hfst
  have h₂ := B.hasFDerivAt.comp (z, (0 : ℝ))
    ((hasFDerivAt_const (0 : ℂ) (z, (0 : ℝ))).prodMk hasFDerivAt_snd)
  convert! h₁.add h₂ using 1
  apply ContinuousLinearMap.ext
  intro p
  change B p = costaEuclideanDifferential z p.1 + B (0, p.2)
  rw [← hB p.1, ← map_add]
  congr 1
  ext <;> simp

lemma contDiffAt_costaNormalAugmentation {z : ℂ} (hz : z ∈ costaRegularParameters)
    (B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient) :
    ContDiffAt ℝ ∞ (costaNormalAugmentation B) (z, (0 : ℝ)) := by
  have h := contDiffAt_costaEuclideanCover hz
  unfold costaNormalAugmentation
  have hfst : ContDiffAt ℝ ∞ (Prod.fst : ℂ × ℝ → ℂ) (z, 0) := contDiffAt_fst
  exact (h.comp (z, (0 : ℝ)) hfst).add
    (B.contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_snd))

lemma contDiffAt_costaNormalAugmentationAt {z : ℂ} {t : ℝ}
    (hz : z ∈ costaRegularParameters) (B : (ℂ × ℝ) ≃L[ℝ] CostaAmbient) :
    ContDiffAt ℝ ∞ (costaNormalAugmentation B) (z, t) := by
  have h := contDiffAt_costaEuclideanCover hz
  unfold costaNormalAugmentation
  have hfst : ContDiffAt ℝ ∞ (Prod.fst : ℂ × ℝ → ℂ) (z, t) := contDiffAt_fst
  exact (h.comp (z, t) hfst).add
    (B.contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_snd))


end SteklovLean.Costa

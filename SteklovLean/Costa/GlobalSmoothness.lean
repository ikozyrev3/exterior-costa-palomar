module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import SteklovLean.Costa.TorusChartTransitions

@[expose] public section

/-! Smoothness of the actual Costa map, in the actual quotient charts. -/
noncomputable section
namespace SteklovLean.Costa
open Complex Set Filter Manifold
open scoped Topology Manifold ContDiff

lemma analyticAt_costaFirstPrimitive {z : ℂ} (hz : z ∈ costaRegularParameters) :
    AnalyticAt ℂ costaFirstPrimitive z :=
  DifferentiableOn.analyticAt
    (fun _ hw ↦ (hasDerivAt_costaFirstPrimitive hw).differentiableAt.differentiableWithinAt)
    (isOpen_costaRegularParameters.mem_nhds hz)

lemma analyticAt_costaSecondPrimitive {z : ℂ} (hz : z ∈ costaRegularParameters) :
    AnalyticAt ℂ costaSecondPrimitive z :=
  DifferentiableOn.analyticAt
    (fun _ hw ↦ (hasDerivAt_costaSecondPrimitive hw).differentiableAt.differentiableWithinAt)
    (isOpen_costaRegularParameters.mem_nhds hz)

lemma contDiffAt_costaVerticalLogPotential {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ContDiffAt ℝ ∞ costaVerticalLogPotential z := by
  have hQ : ContDiffAt ℝ ∞ costaVerticalQuotient z :=
    (analyticAt_costaVerticalQuotient hz).contDiffAt.restrict_scalars ℝ
  have hn := costaVerticalQuotient_ne_zero hz
  have hnorm : ContDiffAt ℝ ∞ (fun w ↦ ‖costaVerticalQuotient w‖) z := hQ.norm ℂ hn
  have hn' : ‖costaVerticalQuotient z‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  exact contDiffAt_const.mul (hnorm.log hn')

lemma contDiffAt_costaGlobalParametrization {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ContDiffAt ℝ ∞ costaGlobalParametrization z := by
  have h₀ : ContDiffAt ℝ ∞ costaFirstPrimitive z :=
    (analyticAt_costaFirstPrimitive hz).contDiffAt.restrict_scalars ℝ
  have h₁ : ContDiffAt ℝ ∞ costaSecondPrimitive z :=
    (analyticAt_costaSecondPrimitive hz).contDiffAt.restrict_scalars ℝ
  have h₂ := contDiffAt_costaVerticalLogPotential hz
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j
  · exact Complex.reCLM.contDiff.contDiffAt.comp z (h₀.sub contDiffAt_const)
  · exact Complex.reCLM.contDiff.contDiffAt.comp z (h₁.sub contDiffAt_const)
  · exact h₂

lemma contDiffAt_costaTorus_lift {z : ℂ} (hz : z ∈ costaRegularParameters) :
    ContDiffAt ℝ ∞ (costaTorusParametrization ∘ costaTorusProjection) z := by
  have he : (costaTorusParametrization ∘ costaTorusProjection) =ᶠ[nhds z] costaGlobalParametrization := by
    filter_upwards [isOpen_costaRegularParameters.mem_nhds hz] with w hw
    exact costaTorusParametrization_coe hw
  exact (contDiffAt_costaGlobalParametrization hz).congr_of_eventuallyEq he

lemma costaTorusChart_apply (q : CostaParameterTorus) : costaTorusChart q q = Quotient.out q := by
  have h := isLocalHomeomorph_costaTorusProjection.localInverseAt_apply_self (x := Quotient.out q)
  simpa only [costaTorusChart, costaTorusProjection, Quotient.out_eq] using h

lemma contMDiffAt_costaTorusParametrization {q : CostaParameterTorus} (hq : q ∈ costaRegularTorusDomain) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) ∞ costaTorusParametrization q := by
  apply contMDiffAt_iff.mpr
  refine ⟨continuousOn_costaTorusParametrization.continuousAt
    (isOpen_costaRegularTorusDomain.mem_nhds hq), ?_⟩
  have hz : Quotient.out q ∈ costaRegularParameters :=
    (mem_costaRegularTorusDomain _).mp (by simpa only [Quotient.out_eq] using hq)
  have h := contDiffAt_costaTorus_lift hz
  apply ContDiffAt.contDiffWithinAt
  convert! h using 1
  · funext w
    change costaTorusParametrization ((costaTorusChart q).symm w) = _
    rw [costaTorusChart_symm]
    rfl
  · change costaTorusChart q q = _
    exact costaTorusChart_apply q

def costaRegularTorusOpen : TopologicalSpace.Opens CostaParameterTorus :=
  ⟨costaRegularTorusDomain, isOpen_costaRegularTorusDomain⟩

def costaSmoothTorusMap (q : costaRegularTorusOpen) : Fin 3 → ℝ := costaTorusParametrization q

lemma contMDiff_costaSmoothTorusMap :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) ∞ costaSmoothTorusMap := by
  intro q
  exact contMDiffAt_subtype_iff.mpr (contMDiffAt_costaTorusParametrization q.property)

lemma costaSmoothTorusMap_lift {z : ℂ} (hz : z ∈ costaRegularParameters) :
    costaSmoothTorusMap ⟨(z : CostaParameterTorus), (mem_costaRegularTorusDomain z).mpr hz⟩ =
      costaGlobalParametrization z :=
  costaTorusParametrization_coe hz

end SteklovLean.Costa

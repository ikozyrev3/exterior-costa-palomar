module

public import SteklovLean.Costa.HaarLaplacianRealization

@[expose] public section

/-! Bounded multiplication by the actual compact geometric Costa potential
on actual real Haar L2, with exact C2 Jacobi and Laplacian adapters. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped ENNReal Topology

lemma memLp_costaCompactifiedPotential_top :
    MemLp costaCompactifiedPotential ∞ costaTorusHaarProbability :=
  ContinuousMap.memLp (p := ∞) costaTorusHaarProbability ℝ
    ⟨costaCompactifiedPotential, continuous_costaCompactifiedPotential⟩

def costaHaarPotentialMulLinear : CostaTorusHaarL2 →ₗ[ℝ] CostaTorusHaarL2 where
  toFun u := (memLp_costaCompactifiedPotential_top.mul' (r := 2) (Lp.memLp u)).toLp
    (fun q ↦ costaCompactifiedPotential q * u q)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(memLp_costaCompactifiedPotential_top.mul' (r := 2) (Lp.memLp (u + v))).coeFn_toLp,
      (memLp_costaCompactifiedPotential_top.mul' (r := 2) (Lp.memLp u)).coeFn_toLp,
      (memLp_costaCompactifiedPotential_top.mul' (r := 2) (Lp.memLp v)).coeFn_toLp,
      Lp.coeFn_add u v,
      Lp.coeFn_add
        ((memLp_costaCompactifiedPotential_top.mul' (r := 2) (Lp.memLp u)).toLp _)
        ((memLp_costaCompactifiedPotential_top.mul' (r := 2) (Lp.memLp v)).toLp _)] with q hsum hu hv hadd hR
    simp only [hsum, hR, Pi.add_apply, hu, hv, hadd, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(memLp_costaCompactifiedPotential_top.mul' (r := 2) (Lp.memLp (c • u))).coeFn_toLp,
      (memLp_costaCompactifiedPotential_top.mul' (r := 2) (Lp.memLp u)).coeFn_toLp,
      Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((memLp_costaCompactifiedPotential_top.mul' (r := 2) (Lp.memLp u)).toLp _)] with q hcu hu hc hR
    simp only [RingHom.id_apply, hcu, hR, Pi.smul_apply, smul_eq_mul, hu, hc]
    ring

lemma costaHaarPotentialMulLinear_ae (u : CostaTorusHaarL2) :
    costaHaarPotentialMulLinear u =ᵐ[costaTorusHaarProbability]
      fun q ↦ costaCompactifiedPotential q * u q :=
  (memLp_costaCompactifiedPotential_top.mul' (r := 2) (Lp.memLp u)).coeFn_toLp

lemma costaCompactifiedPotential_norm_le_sup (q : CostaParameterTorus) :
    ‖costaCompactifiedPotential q‖ ≤ costaCompactifiedPotentialSup :=
  ContinuousMap.norm_coe_le_norm
    ⟨costaCompactifiedPotential, continuous_costaCompactifiedPotential⟩ q

lemma costaHaarPotentialMulLinear_norm_bound (u : CostaTorusHaarL2) :
    ‖costaHaarPotentialMulLinear u‖ ≤ costaCompactifiedPotentialSup * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [costaHaarPotentialMulLinear_ae u] with q hq
  rw [hq, norm_mul]
  exact mul_le_mul_of_nonneg_right (costaCompactifiedPotential_norm_le_sup q) (norm_nonneg _)

def costaHaarPotentialMultiplication : CostaTorusHaarL2 →L[ℝ] CostaTorusHaarL2 :=
  costaHaarPotentialMulLinear.mkContinuous costaCompactifiedPotentialSup
    costaHaarPotentialMulLinear_norm_bound

lemma costaHaarPotentialMultiplication_ae (u : CostaTorusHaarL2) :
    costaHaarPotentialMultiplication u =ᵐ[costaTorusHaarProbability]
      fun q ↦ costaCompactifiedPotential q * u q := costaHaarPotentialMulLinear_ae u

lemma costaHaarPotentialMultiplication_opNorm_bound :
    ‖costaHaarPotentialMultiplication‖ ≤ costaCompactifiedPotentialSup :=
  costaHaarPotentialMultiplication.opNorm_le_bound costaCompactifiedPotentialSup_nonneg
    costaHaarPotentialMulLinear_norm_bound

lemma costaCompactJacobiHaarL2Operator_eq_laplacian_add_potential
    (u : costaCompactC2ScalarDomain) :
    costaCompactJacobiHaarL2Operator u = costaCompactLaplacianHaarL2Operator u +
      costaHaarPotentialMultiplication (costaCompactC2ToHaarL2 u) := by
  apply Lp.ext
  filter_upwards [costaContinuousToHaarL2_coeFn (costaCompactJacobiContinuousOperator u),
    costaContinuousToHaarL2_coeFn (costaCompactLaplacianContinuousOperator u),
    costaContinuousToHaarL2_coeFn (costaCompactC2ContinuousInclusion u),
    costaHaarPotentialMultiplication_ae (costaCompactC2ToHaarL2 u),
    Lp.coeFn_add (costaCompactLaplacianHaarL2Operator u)
      (costaHaarPotentialMultiplication (costaCompactC2ToHaarL2 u))] with q hJ hL hu hV hadd
  change costaCompactJacobiHaarL2Operator u q = costaCompactJacobiOperator u q at hJ
  change costaCompactLaplacianHaarL2Operator u q = costaCompactScalarLaplacian u q at hL
  change costaCompactC2ToHaarL2 u q = u.val q at hu
  simp only [hJ, hadd, Pi.add_apply, hL, hV, hu]
  rfl

def continuousLinearGraphShear {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (V : H →L[ℝ] H) : (H × H) ≃ₜ (H × H) where
  toFun p := (p.1, p.2 + V p.1)
  invFun p := (p.1, p.2 - V p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.add (V.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.sub (V.continuous.comp continuous_fst))

lemma costaHaarJacobiC2_graph_image_laplacian :
    continuousLinearGraphShear costaHaarPotentialMultiplication ''
      (costaHaarLaplacianC2Realization.graph : Set _) =
        (costaHaarJacobiC2Realization.graph : Set _) := by
  ext p
  constructor
  · rintro ⟨⟨f, g⟩, hfg, rfl⟩
    obtain ⟨u, rfl, rfl⟩ := (costaHaarLaplacianC2Realization_mem_graph_iff f g).mp hfg
    exact (costaHaarJacobiC2Realization_mem_graph_iff _ _).mpr
      ⟨u, rfl, costaCompactJacobiHaarL2Operator_eq_laplacian_add_potential u⟩
  · intro hp
    obtain ⟨u, hu, hug⟩ := (costaHaarJacobiC2Realization_mem_graph_iff p.1 p.2).mp hp
    refine ⟨(costaCompactC2ToHaarL2 u, costaCompactLaplacianHaarL2Operator u),
      (costaHaarLaplacianC2Realization_mem_graph_iff _ _).mpr ⟨u, rfl, rfl⟩, ?_⟩
    apply Prod.ext
    · exact hu
    · exact (costaCompactJacobiHaarL2Operator_eq_laplacian_add_potential u).symm.trans hug

lemma costaHaarJacobiClosed_graph_image_laplacian :
    continuousLinearGraphShear costaHaarPotentialMultiplication ''
      (costaHaarLaplacianClosedRealization.graph : Set _) =
        (costaHaarJacobiClosedRealization.graph : Set _) := by
  have h := (continuousLinearGraphShear costaHaarPotentialMultiplication).image_closure
    (costaHaarLaplacianC2Realization.graph : Set _)
  rw [costaHaarJacobiC2_graph_image_laplacian] at h
  have hL : closure (costaHaarLaplacianC2Realization.graph : Set (CostaTorusHaarL2 × CostaTorusHaarL2)) =
      (costaHaarLaplacianClosedRealization.graph : Set (CostaTorusHaarL2 × CostaTorusHaarL2)) := by
    rw [← Submodule.topologicalClosure_coe, costaHaarLaplacianClosedRealization_graph]
  have hJ : closure (costaHaarJacobiC2Realization.graph : Set (CostaTorusHaarL2 × CostaTorusHaarL2)) =
      (costaHaarJacobiClosedRealization.graph : Set (CostaTorusHaarL2 × CostaTorusHaarL2)) := by
    rw [← Submodule.topologicalClosure_coe, costaHaarJacobiClosedRealization_graph]
  rw [hL, hJ] at h
  exact h

lemma costaHaarJacobiClosed_graph_add_potential_iff (f g : CostaTorusHaarL2) :
    (f, g + costaHaarPotentialMultiplication f) ∈ costaHaarJacobiClosedRealization.graph ↔
      (f, g) ∈ costaHaarLaplacianClosedRealization.graph := by
  change (f, g + costaHaarPotentialMultiplication f) ∈
    (costaHaarJacobiClosedRealization.graph : Set _) ↔ _
  rw [← costaHaarJacobiClosed_graph_image_laplacian]
  constructor
  · rintro ⟨p, hp, he⟩
    have hh : p = (f, g) := (continuousLinearGraphShear costaHaarPotentialMultiplication).injective he
    rwa [hh] at hp
  · intro h
    exact ⟨(f, g), h, rfl⟩

end SteklovLean.Costa

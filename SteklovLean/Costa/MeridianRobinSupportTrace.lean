module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Liouville
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Costa.MeridianRobinEstimate
public import SteklovLean.Costa.MeridianThetaTrace

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Manifold Metric
open scoped Manifold ContDiff NNReal RealInnerProductSpace
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.style.haveILetI false

/-- A constant multiple preserves the actual scaled Robin trace bound. -/
theorem costaRobinTraceBound_smul
    (H : HoffmanMeeks1985CostaEmbeddedness) (s : ℝ) (hs : 0 < s)
    (hn : s < costaBoundaryNormalRadius H) (α : ℝ≥0)
    (f : C(CostaPhysicalHoleBoundary s,ℝ)) (A a : ℝ)
    (hf : costaRobinTraceBound H s hs hn α f A) :
    costaRobinTraceBound H s hs hn α (a • f) (‖a‖*A) := by
  let := costaPhysicalBoundaryChartedSpace H s hs (hn.trans_le (costaBoundaryNormalRadius_le H))
  obtain ⟨J,hJ,hreg,hfholder,hJholder,hbound⟩ := hf
  refine ⟨a • J,?_,?_,hfholder.smul,hJholder.smul,?_⟩
  · intro p
    rw [ContinuousMap.smul_apply,hJ]
    exact (scalarFieldDerivative_const_mul_rule (costaBoundaryCanonicalTangent H s hs hn)
      a f p ((hreg p).mdifferentiableAt (by norm_num))).symm
  · exact (show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun _ : CostaPhysicalHoleBoundary s => a)
      from contMDiff_const).mul hreg
  · rw [costaScaledHolderSize_const_smul s α f hfholder a,
      costaScaledHolderSize_const_smul s α J hJholder a]
    nlinarith only [mul_le_mul_of_nonneg_left hbound (norm_nonneg a)]

/-- The genuine undeformed support on the physical boundary has scaled
Robin-trace size O(s²), uniformly in the hole. -/
theorem costaMeridian_support_robinTraceBound
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ K > 0, ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      ∀ hn : s < costaBoundaryNormalRadius H,
      ∃ f : C(CostaPhysicalHoleBoundary s,ℝ),
        (∀ p, f p = inner ℝ (D.normal p.val) (D.position p.val)) ∧
        costaRobinTraceBound H s hs hn α f (K*s^2) := by
  obtain ⟨_,_,_,P,_,_,_,hP,a,ha',hsupport⟩ := costa_saddle_support_profiles D ha
  let R := fun p : ℝ × ℂ => P (p.1,Real.pi⁻¹ • p.2)
  have hR : ContDiff ℝ ∞ R := hP.comp (f := fun p : ℝ × ℂ => (p.1,Real.pi⁻¹ • p.2)) (by fun_prop)
  obtain ⟨K,hK,b,hb,hprofile⟩ := costaBoundary_profile_first_order H R hR
  refine ⟨K,hK,min a b,lt_min ha' hb,?_⟩
  intro s hs he hn
  obtain ⟨hsa,hsb⟩ := lt_min_iff.mp he
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  let := costaPhysicalBoundaryChartedSpace H s hs hat
  obtain ⟨g,G,hval,hreg,hd,hm⟩ := hprofile s hs hsb hn
  obtain ⟨mg,mG,hbound⟩ := hm α hα
  have hg : costaRobinTraceBound H s hs hn α g K :=
    ⟨G,hd,hreg.of_le (by simp),mg,mG,hbound⟩
  refine ⟨s^2 • g,?_,?_⟩
  · intro p
    obtain ⟨y,hy,hq,hgy⟩ := hval p
    have hy' : ‖s • (Real.pi⁻¹ • y)‖ < a := by
      rw [smul_smul,← div_eq_mul_inv,norm_smul,Real.norm_eq_abs,
        abs_of_pos (div_pos hs Real.pi_pos),div_mul_eq_mul_div,div_lt_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    rw [ContinuousMap.smul_apply,smul_eq_mul,hgy, hq,
      div_eq_mul_one_div,one_div,← smul_smul]
    exact (hsupport s (Real.pi⁻¹ • y) hy').2.2.2.symm
  · have h := costaRobinTraceBound_smul H s hs hn α g K (s^2) hg
    have hn : ‖s^2‖ = s^2 := Real.norm_of_nonneg (sq_nonneg s)
    rw [hn, mul_comm] at h
    exact h

end SteklovLean.Costa

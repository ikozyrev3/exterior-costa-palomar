module

public import SteklovLean.Costa.FlowLinearDifferentiated
public import SteklovLean.Costa.UniformJetAlgebra

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Metric Filter Set Topology Complex
open scoped NNReal ContDiff
set_option maxHeartbeats 1800000

variable {ι : Type} {l : Filter ι} {x : ℂ} {α : ℝ≥0} {u F : ι → ℂ → ℝ}
    {q : ι → ℂ → ℝ × ℝ × ℝ} {n : ℕ} {c C : ℝ}

theorem CostaUniformJet.of_directions (h : CostaLocalBound l x α u)
    (hs : CostaFamilySmooth l x u)
    (hd : ∀ v : ℂ, CostaUniformJet l x α n (fun i y => fderiv ℝ (u i) y v)) :
    CostaUniformJet l x α (n+1) u := by
  let A : (ℝ × ℝ) →L[ℝ] (ℂ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.smulRightL ℝ ℂ ℝ reCLM).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.smulRightL ℝ ℂ ℝ imCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hd' (v : ℂ) : CostaFamilySmooth l x (fun i y => fderiv ℝ (u i) y v) :=
    Filter.Eventually.mono hs.deriv fun p hp => hp.clm_apply contDiffAt_const
  refine ⟨h,(((hd 1).prod (hd I) (hd' 1) (hd' I)).post ((hd' 1).prod (hd' I)) A).congr ?_⟩
  filter_upwards with p
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v.re • (1:ℂ) + v.im • I := by simp [Complex.real_smul,Complex.re_add_im]
  conv_rhs => rw [hv]
  rw [map_add,map_smul,map_smul]
  rfl

theorem CostaLocalBound.uncurry {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ι → ℂ → V} (h : CostaLocalBound l x α (fun i => iteratedFDeriv ℝ (n+1) (f i))) :
    CostaLocalBound l x α (fun i => iteratedFDeriv ℝ n (fderiv ℝ (f i))) := by
  obtain ⟨U,hU,M,hM⟩ := h
  let A := continuousMultilinearCurryRightEquiv' ℝ n ℂ V
  refine ⟨U,hU,M,hM.mono fun i hi => ?_⟩
  have he (y : ℂ) : iteratedFDeriv ℝ n (fderiv ℝ (f i)) y = A (iteratedFDeriv ℝ (n+1) (f i) y) := by
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    exact (A.apply_symm_apply _).symm
  refine ⟨fun y hy => ?_,fun y hy z hz => ?_⟩
  · dsimp only; rw [he,A.norm_map]; exact hi.1 y hy
  · dsimp only; rw [he,he,A.isometry.edist_eq]; exact hi.2 y hy z hz

theorem CostaLocalBound.zeroOrder {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ι → ℂ → V} (h : CostaLocalBound l x α (fun i => iteratedFDeriv ℝ 0 (f i))) :
    CostaLocalBound l x α f := by
  obtain ⟨U,hU,M,hM⟩ := h
  let A := continuousMultilinearCurryFin0 ℝ ℂ V
  refine ⟨U,hU,_,hM.mono fun i hi =>
    (hi.post A.toContinuousLinearEquiv.toContinuousLinearMap).congr ?_⟩
  intro z _
  change A (iteratedFDeriv ℝ 0 (f i) z) = _
  rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
  exact A.apply_symm_apply _

def CostaLinearFamily (l : Filter ι) (x : ℂ) (c C : ℝ)
    (q : ι → ℂ → ℝ × ℝ × ℝ) (F u : ι → ℂ → ℝ) : Prop :=
  ∀ᶠ p in l ×ˢ 𝓝 x, costaPrincipalBounds c C (q p.1 p.2) ∧
    costaLinearOperator (q p.1) (F p.1) p.2 (fderiv ℝ (fderiv ℝ (u p.1)) p.2) = 0

theorem CostaLinearFamily.base (he : CostaLinearFamily l x c C q F u)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hp : 0 < α) (hl : α < 1) (hc : 0 < c) (hC : 0 < C)
    (hs : CostaFamilySmooth l x u) (hq : CostaLocalBound l x α q)
    (hF : CostaLocalBound l x α F) (hu : CostaUniformJet l x α 1 u) :
    CostaUniformJet l x α 2 u := by
  suffices h : CostaLocalBound l x α (fun i => iteratedFDeriv ℝ 2 (u i)) from
    ⟨hu.value,hu.deriv.value,h.uncurry.uncurry.zeroOrder⟩
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp (Filter.Eventually.and he hs)
  obtain ⟨Q,hQ,a,ha⟩ := hq
  obtain ⟨R,hR,b,hb⟩ := hF
  obtain ⟨U,hU,d,hd⟩ := hu.value
  obtain ⟨V,hV,e,he'⟩ := hu.deriv.value
  let M := max (max a b) (max d e)
  obtain ⟨r,hr,hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hB (inter_mem (inter_mem hQ hR) (inter_mem hU hV)))
  have hsub : closedBall x (min r (1/2)) ⊆ B ∩ ((Q ∩ R) ∩ (U ∩ V)) :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hrs
  obtain ⟨T,hT,L,hL⟩ := costaUniformInterior_schauder O α hp hl c C hc hC M x _
    (closedBall_mem_nhds x (lt_min hr (by norm_num : (0:ℝ) < 1/2)))
  refine ⟨T,hT,L,?_⟩
  filter_upwards [hA,ha,hb,hd,he'] with i hi hiq hiF hiu hiv
  apply hL (q i) (u i) (F i)
  · exact hiq.mono (fun _ hy => (hsub hy).2.1.1) ((le_max_left _ _).trans (le_max_left _ _))
  · exact hiF.mono (fun _ hy => (hsub hy).2.1.2) ((le_max_right _ _).trans (le_max_left _ _))
  · exact hiu.mono (fun _ hy => (hsub hy).2.2.1) ((le_max_left _ _).trans (le_max_right _ _))
  · exact hiv.mono (fun _ hy => (hsub hy).2.2.2) ((le_max_right _ _).trans (le_max_right _ _))
  · exact fun y hy => (hAB (show (i,y) ∈ A ×ˢ B from ⟨hi,(hsub hy).1⟩)).1.1
  · intro y hy
    have hh := hAB (show (i,y) ∈ A ×ˢ B from ⟨hi,(hsub hy).1⟩)
    exact ⟨hh.2.of_le (by simp),hh.1.2⟩
  · refine C2Holder.of_contDiffAt (isCompact_closedBall _ _) (convex_closedBall _ _)
      (closedBall_diam_le_one (min_le_right _ _)) (by exact_mod_cast hl.le) (fun y hy => ?_)
    exact (hAB (show (i,y) ∈ A ×ˢ B from ⟨hi,(hsub hy).1⟩)).2.of_le (by simp)

theorem CostaLinearFamily.direction (he : CostaLinearFamily l x c C q F u)
    (hs : CostaFamilySmooth l x u) (ht : CostaFamilySmooth l x q) (v : ℂ) :
    CostaLinearFamily l x c C q (fun i => costaLinearDifferentiatedSource (q i) (F i) (u i) v)
      (fun i y => fderiv ℝ (u i) y v) := by
  unfold CostaLinearFamily at *
  have hg := costaEventually_germ (P := fun i y => costaPrincipalBounds c C (q i y) ∧
    costaLinearOperator (q i) (F i) y (fderiv ℝ (fderiv ℝ (u i)) y) = 0) he
  filter_upwards [he,hs,ht,hg] with p hp hu hq hh
  exact ⟨hp.1,sub_eq_zero.mpr (costaLinear_differentiated_equation _ _ _ _ v
    (hq.of_le (by simp)) (hu.of_le (by simp)) (hh.mono fun _ h => sub_eq_zero.mp h.2))⟩

theorem costaUniformDifferentiatedSource (hs : CostaFamilySmooth l x u)
    (ht : CostaFamilySmooth l x q) (hF' : CostaFamilySmooth l x F)
    (hq : CostaUniformJet l x α (n+1) q) (hF : CostaUniformJet l x α (n+1) F)
    (hu : CostaUniformJet l x α (n+2) u) (v : ℂ) :
    CostaUniformJet l x α n (fun i => costaLinearDifferentiatedSource (q i) (F i) (u i) v) ∧
    CostaFamilySmooth l x (fun i => costaLinearDifferentiatedSource (q i) (F i) (u i) v) := by
  let K := fun p : (ℂ →L[ℝ] ℝ) × (ℂ →L[ℝ] ℝ × ℝ × ℝ) × (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) =>
    p.1 v - costaLinearPrincipal (p.2.1 v) p.2.2
  have hk : ContDiff ℝ ∞ K := by unfold K costaLinearPrincipal; fun_prop
  have h := hF'.deriv.prod (ht.deriv.prod hs.deriv.deriv)
  exact ⟨(hF.deriv.prod (hq.deriv.prod hu.deriv.deriv ht.deriv hs.deriv.deriv)
    hF'.deriv (ht.deriv.prod hs.deriv.deriv)).globalComp h K hk,
    Filter.Eventually.mono h fun p hp => hk.contDiffAt.comp p.2 hp⟩

/-- A common estimate at the next order for smooth scalar solutions, with
ellipticity constants unchanged under directional differentiation. -/
theorem CostaLinearFamily.gain (he : CostaLinearFamily l x c C q F u)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (hp : 0 < α) (hl : α < 1) (hc : 0 < c) (hC : 0 < C)
    (hs : CostaFamilySmooth l x u) (ht : CostaFamilySmooth l x q)
    (hF' : CostaFamilySmooth l x F) (hq : CostaUniformJet l x α n q)
    (hF : CostaUniformJet l x α n F) (hu : CostaUniformJet l x α (n+1) u) :
    CostaUniformJet l x α (n+2) u := by
  induction n generalizing F u with
  | zero => exact he.base O hp hl hc hC hs hq.value hF.value hu
  | succ n ih =>
    apply CostaUniformJet.of_directions hu.value hs
    intro v
    obtain ⟨hg,hg'⟩ := costaUniformDifferentiatedSource hs ht hF' hq hF hu v
    exact ih (he.direction hs ht v) (Filter.Eventually.mono hs.deriv fun _ h =>
      h.clm_apply contDiffAt_const) hg' hq.lower hg
      (hu.deriv.post hs.deriv (ContinuousLinearMap.apply ℝ ℝ v))

end SteklovLean.Costa

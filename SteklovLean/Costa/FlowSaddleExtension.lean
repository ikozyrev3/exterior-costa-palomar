module

public import SteklovLean.Costa.FlowSaddleDilation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Filter
open scoped Topology ContDiff RealInnerProductSpace

def costaSaddleBlowup (p : ℝ × ℂ) : CostaAmbient :=
  costaAmbientCoordinates fun j =>
    (p.2 * dslope (fun z => saddlePrimitive z j) omega (omega + p.1 • p.2)).re

lemma costaSaddleBlowup_zero (y : ℂ) :
    costaSaddleBlowup (0,y) = costaEuclideanDifferential omega y := by
  ext j
  change (y * dslope (fun z => saddlePrimitive z j) omega (omega + (0:ℝ) • y)).re =
    (saddleDifferential omega j * y).re
  rw [zero_smul,add_zero,dslope_same,(deriv_saddlePrimitive_coord j).eq_of_nhds,mul_comm]

lemma costaSaddleBlowup_smooth (y : ℂ) :
    ContDiffAt ℝ ∞ costaSaddleBlowup (0,y) := by
  apply costaAmbientCoordinates.contDiff.contDiffAt.comp (0,y)
  apply contDiffAt_pi.mpr
  intro j
  have hd : AnalyticAt ℂ (dslope (fun z => saddlePrimitive z j) omega) omega := by
    obtain ⟨p,hp⟩ := analyticAt_saddlePrimitive_coord j
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ =>
      dslope (fun z => saddlePrimitive z j) omega (omega + p.1 • p.2)) (0,y) := by
    apply ContDiffAt.comp (g := dslope (fun z => saddlePrimitive z j) omega)
      (f := fun p : ℝ × ℂ => omega + p.1 • p.2)
    · simp only [zero_smul,add_zero]
      exact hd.contDiffAt.restrict_scalars ℝ
    · fun_prop
  exact Complex.reCLM.contDiff.contDiffAt.comp (0,y) (contDiffAt_snd.mul hc)

lemma costaSaddleBlowup_eq {r : ℝ} (hr : r ≠ 0) (y : ℂ)
    (h : costaGlobalParametrization (omega + r • y) = saddleParametrization (omega + r • y)) :
    costaSaddleBlowup (r,y) = r⁻¹ • costaEuclideanCover (omega + r • y) := by
  apply (eq_inv_smul_iff₀ hr).mpr
  ext j
  rw [costaEuclideanCover_apply,h]
  have he := sub_smul_dslope (fun z => saddlePrimitive z j) omega (omega + r • y)
  rw [add_sub_cancel_left,saddlePrimitive_omega,Pi.zero_apply,sub_zero,smul_eq_mul,
    Complex.real_smul,mul_assoc] at he
  change r * (y * dslope (fun z => saddlePrimitive z j) omega (omega + r • y)).re =
    (saddlePrimitive (omega + r • y) j).re
  rw [Complex.real_smul,← he,Complex.re_ofReal_mul]

lemma costaSaddleBlowup_normal (y : ℂ) :
    ⟪costaSphericalMeridianField (costaSaddleBlowup (0,y)),costaGaussNormal omega⟫ = 1 := by
  have hv : costaSaddleBlowup (0,y) 2 = 0 := by
    rw [costaSaddleBlowup_zero]
    change saddleRealDifferential omega y 2 = 0
    rw [saddleRealDifferential_omega_apply]
    rfl
  rw [costaSphericalMeridianField,hv,zero_div,zero_smul,sub_zero,costaGaussNormal_omega]
  change ⟪costaVerticalUnitDirection,costaVerticalUnitDirection⟫ = 1
  rw [costaVerticalUnitDirection_inner]
  rfl

def costaSaddleExtendedSection (p : ℝ × ℂ × ℝ) : CostaAmbient :=
  costaMeridianKernel (costaSaddleBlowup (p.1,p.2.1),
    costaGaussNormal (omega + p.1 • p.2.1),p.2.2)

theorem costaSaddleExtendedSection_smooth {y : ℂ} (hy : y ≠ 0) (t : ℝ) :
    ContDiffAt ℝ ∞ costaSaddleExtendedSection (0,y,t) := by
  have hx : costaSaddleBlowup (0,y) ≠ 0 := by
    rw [costaSaddleBlowup_zero]
    exact fun h => hy (costaEuclideanDifferential_injective omega_mem_costaRegularParameters
      (h.trans (map_zero _).symm))
  have hk := costaMeridianKernel_smooth _ _ t hx
    (show ⟪costaSphericalMeridianField (costaSaddleBlowup (0,y)),costaGaussNormal omega⟫ ≠ 0 by
      rw [costaSaddleBlowup_normal]; norm_num)
  let f := fun p : ℝ × ℂ × ℝ => omega + p.1 • p.2.1
  have he : f (0,y,t) = omega := by simp [f]
  have hn : ContDiffAt ℝ ∞ costaGaussNormal (f (0,y,t)) := by
    rw [he]; exact contDiffAt_costaGaussNormal omega_mem_costaRegularParameters
  apply ContDiffAt.comp (g := costaMeridianKernel)
    (f := fun p : ℝ × ℂ × ℝ => (costaSaddleBlowup (p.1,p.2.1),costaGaussNormal (f p),p.2.2))
  · dsimp only
    rw [he]
    exact hk
  · refine ContDiffAt.prodMk ?_ ((hn.comp _ (by unfold f; fun_prop)).prodMk (by fun_prop))
    exact (costaSaddleBlowup_smooth y).comp (f := fun p : ℝ × ℂ × ℝ => (p.1,p.2.1))
      (g := costaSaddleBlowup) _ (by fun_prop)

theorem costaSaddleExtendedSection_germ (y : ℂ) :
    ∀ᶠ p : ℝ × ℂ in 𝓝 (0,y), p.1 ≠ 0 → ∀ t : ℝ,
      (fun q => costaSaddleExtendedSection (p.1,q)) =ᶠ[𝓝 (p.2,t)] costaSaddleSection p.1 := by
  have ht : Tendsto (fun p : ℝ × ℂ => omega + p.1 • p.2) (𝓝 (0,y)) (𝓝 omega) := by
    simpa using (show Continuous (fun p : ℝ × ℂ => omega + p.1 • p.2) by fun_prop).continuousAt
      (x := (0,y)) |>.tendsto
  filter_upwards [ht.eventually costaGlobalParametrization_eq_saddle.eventually_nhds] with p hp
  intro hr t
  have hc : ContinuousAt (fun q : ℂ × ℝ => omega + p.1 • q.1) (p.2,t) := by fun_prop
  filter_upwards [hc.eventually hp] with q hq
  simp only [costaSaddleExtendedSection,costaSaddleSection,costaSaddleBlowup_eq hr _ hq]

lemma slice_diff {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (K : ℝ × E → V) (p : ℝ × E)
    (hk : ContDiffAt ℝ ∞ K p) :
    ContDiffAt ℝ ∞ (fun x : ℝ × E => fderiv ℝ (fun y => K (x.1,y)) x.2) p := by
  apply ContDiffAt.fderiv (f := fun x : ℝ × E => fun y => K (x.1,y))
    (g := Prod.snd) (n := ∞) _ contDiffAt_snd (by simp)
  exact hk.comp (f := fun q : (ℝ × E) × E => (q.1.1,q.2)) (g := K) _ (by fun_prop)

def costaSaddleExtendedScalar (p : (ℝ × ℂ) × CostaTimeJet) : ℝ :=
  let K := fun q => costaSaddleExtendedSection (p.1.1,q)
  let z := omega + p.1.1 • p.1.2
  let j := p.2
  flowScalarCurvature (costaGaussNormal z) 1 Complex.I (fderiv ℝ K (p.1.2,j.1))
    (fderiv ℝ (fderiv ℝ K) (p.1.2,j.1)) j.2.1 j.2.2

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

theorem costaSaddleExtendedScalar_smooth {y : ℂ} (hy : y ≠ 0) (j : CostaTimeJet) :
    ContDiffAt ℝ ∞ costaSaddleExtendedScalar ((0,y),j) := by
  let p : (ℝ × ℂ) × CostaTimeJet := ((0,y),j)
  have hd := slice_diff _ _ (costaSaddleExtendedSection_smooth hy j.1)
  have hh := slice_diff _ _ hd
  have hs : ContDiffAt ℝ ∞ (fun x : (ℝ × ℂ) × CostaTimeJet => (x.1.1,x.1.2,x.2.1)) p := by fun_prop
  let z := fun x : (ℝ × ℂ) × CostaTimeJet => omega + x.1.1 • x.1.2
  have hz : z p ∈ costaRegularParameters := by simp [z,p,omega_mem_costaRegularParameters]
  have hn := (contDiffAt_costaGaussNormal hz).comp (f := z) p (by unfold z; fun_prop)
  have hu : ContDiffAt ℝ ∞ (fun x : (ℝ × ℂ) × CostaTimeJet => x.2.2) p := by fun_prop
  have he := hn.prodMk (((hd.comp p hs).prodMk (hh.comp p hs)).prodMk hu)
  have h := (flowScalarCurvature_contDiff (V := CostaAmbient) (1 : ℂ) Complex.I).contDiffAt.comp p he
  exact h

theorem costaSaddleExtendedScalar_agrees (y : ℂ) :
    ∀ᶠ p : ℝ × ℂ in 𝓝 (0,y), p.1 ≠ 0 → ∀ j : CostaTimeJet,
      costaSaddleExtendedScalar (p,j) = costaSaddleScalar p.1 p.2 j := by
  filter_upwards [costaSaddleExtendedSection_germ y] with p hp
  intro hr j
  have he := hp hr j.1
  unfold costaSaddleExtendedScalar costaSaddleScalar
  dsimp only
  rw [he.fderiv.fderiv_eq,he.fderiv_eq]

open Metric in
theorem costaSaddleExtendedScalar_compact {K : Set ℂ} (hk : IsCompact K) (h0 : 0 ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r| ≤ δ → ∀ y ∈ K,
      ContDiffAt ℝ 3 costaSaddleExtendedScalar ((r,y),0) ∧
      (r ≠ 0 → ∀ j, costaSaddleExtendedScalar ((r,y),j) = costaSaddleScalar r y j) := by
  let A := {p : ℝ × ℂ | p.1 ≠ 0 → ∀ j,
    costaSaddleExtendedScalar (p,j) = costaSaddleScalar p.1 p.2 j}
  let V := {x | ContDiffAt ℝ 3 costaSaddleExtendedScalar x}
  have hv : IsOpen V := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ 3 costaSaddleExtendedScalar x from hx).eventually (by norm_num)
  let S := ({0} : Set ℝ) ×ˢ K
  have hs : IsCompact S := isCompact_singleton.prod hk
  have ho := (hv.preimage (show Continuous (fun p : ℝ × ℂ => (p,(0 : CostaTimeJet))) by
    fun_prop)).inter (isOpen_interior (s := A))
  obtain ⟨δ,hδ,hu⟩ := hs.exists_cthickening_subset_open ho (by
    rintro ⟨r,y⟩ ⟨hr,hy⟩
    change r = 0 at hr
    subst r
    exact ⟨show ContDiffAt ℝ 3 costaSaddleExtendedScalar ((0,y),0) from (costaSaddleExtendedScalar_smooth (fun h : y = 0 => h0 (h ▸ hy)) 0).of_le (by simp),
      mem_interior_iff_mem_nhds.mpr (costaSaddleExtendedScalar_agrees y)⟩)
  refine ⟨δ,hδ,fun r hr y hy => ?_⟩
  have ht := hu (mem_cthickening_of_dist_le (r,y) (0,y) δ S ⟨rfl,hy⟩
    (by simpa [Prod.dist_eq,Real.dist_eq] using hr))
  exact ⟨ht.1,interior_subset ht.2⟩

end SteklovLean.Costa

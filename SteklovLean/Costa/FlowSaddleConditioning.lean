module

public import SteklovLean.Costa.FlowSaddleAnnulus
public import SteklovLean.Costa.FlowSaddleCarrier
public import SteklovLean.Costa.FlowSaddleExtension

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option maxHeartbeats 1600000

/-- At the blown-up saddle and zero time, the complete spatial-time section
is an immersion. The time direction is the transverse meridian field. -/
theorem costaSaddleExtendedSection_base_injective {y : ℂ} (hy : y ≠ 0) :
    Function.Injective (fderiv ℝ (fun q => costaSaddleExtendedSection (0,q)) (y,0)) := by
  let K := fun q => costaSaddleExtendedSection (0,q)
  let A := fderiv ℝ K (y,0)
  let X := costaEuclideanDifferential omega y
  have hx : X ≠ 0 := fun h => hy (costaEuclideanDifferential_injective
    omega_mem_costaRegularParameters (h.trans (map_zero _).symm))
  have hk : ContDiffAt ℝ ∞ K (y,0) :=
    (costaSaddleExtendedSection_smooth hy 0).comp (y,0) (contDiffAt_const.prodMk contDiffAt_id)
  have he : (fun w => K (w,0)) =ᶠ[𝓝 y] costaEuclideanDifferential omega := by
    filter_upwards [eventually_ne_nhds hy] with w hw
    have hw' : costaEuclideanDifferential omega w ≠ 0 := fun h =>
      hw (costaEuclideanDifferential_injective omega_mem_costaRegularParameters
        (h.trans (map_zero _).symm))
    simp [K,costaSaddleExtendedSection,costaMeridianKernel,costaSaddleBlowup_zero,
      costaSphericalMeridianPath_zero _ hw']
  have hspace : ∀ v : ℂ, A (v,0) = costaEuclideanDifferential omega v := by
    intro v
    have hd := (hk.differentiableAt (by simp)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y))
    have hd' : fderiv ℝ (fun w => K (w,0)) y =
        A.comp ((ContinuousLinearMap.id ℝ ℂ).prod 0) := by
      simpa [A,Function.comp_def] using hd.fderiv
    have heq := hd'.symm.trans (he.fderiv_eq.trans
      (costaEuclideanDifferential omega).hasFDerivAt.fderiv)
    simpa using congrArg (fun L : ℂ →L[ℝ] CostaAmbient => L v) heq
  have hn : ⟪costaSphericalMeridianField X,costaGaussNormal omega⟫ = 1 := by
    simpa [X,costaSaddleBlowup_zero] using costaSaddleBlowup_normal y
  have htime : A (0,1) = costaSphericalMeridianField X := by
    have hline : HasDerivAt (fun t : ℝ => K (y,t)) (A (0,1)) 0 := by
      have h := (hk.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) y).prodMk (hasDerivAt_id (0 : ℝ)))
      simpa [A,Function.comp_def] using h
    have hp := costaSphericalMeridianPath_hasDerivAt X hx 0
    have hp' : HasDerivAt (fun t : ℝ => K (y,t)) (costaSphericalMeridianField X) 0 := by
      simpa [K,costaSaddleExtendedSection,costaMeridianKernel,costaSaddleBlowup_zero,
        X,hn,costaSphericalMeridianPath_zero _ hx] using hp
    exact hline.unique hp'
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v,t⟩ h
  have hsplit : A (v,t) = costaEuclideanDifferential omega v + t • costaSphericalMeridianField X := by
    have heq : (v,t) = (v,0) + t • ((0,1) : ℂ × ℝ) := by simp
    rw [heq,map_add,map_smul,hspace,htime]
  rw [hsplit] at h
  have hn' : ⟪costaGaussNormal omega,costaSphericalMeridianField X⟫ = 1 := by
    simpa [real_inner_comm] using hn
  have hv := variableTime_transverse_of_covector _
    (costaEuclideanDifferential_injective omega_mem_costaRegularParameters)
    (costaSphericalMeridianField X) (innerSL ℝ (costaGaussNormal omega))
    (fun w => costaGaussNormal_orthogonal omega_mem_costaRegularParameters w)
    (by change ⟪costaGaussNormal omega,costaSphericalMeridianField X⟫ ≠ 0
        rw [hn']; norm_num) v t h
  subst v
  have ht : t = 0 := by
    have hh := congrArg (innerSL ℝ (costaGaussNormal omega)) h
    simpa [hn'] using hh
  simp [ht]

/-- The spatial-time differential of the extended section varies continuously
at every nonzero point of the limiting saddle annulus. -/
theorem costaSaddleExtendedSection_differential_continuous {y : ℂ} (hy : y ≠ 0) :
    ContinuousAt (fun p : ℝ × ℂ × ℝ =>
      fderiv ℝ (fun q => costaSaddleExtendedSection (p.1,q)) (p.2.1,p.2.2)) (0,y,0) := by
  have h : ContDiffAt ℝ 1 (fun p : ℝ × ℂ × ℝ =>
      fderiv ℝ (fun q => costaSaddleExtendedSection (p.1,q)) (p.2.1,p.2.2)) (0,y,0) := by
    apply ContDiffAt.fderiv (f := fun p : ℝ × ℂ × ℝ => fun q =>
      costaSaddleExtendedSection (p.1,q)) (g := fun p => (p.2.1,p.2.2))
      (n := ∞) _ (by fun_prop) (by simp)
    exact (costaSaddleExtendedSection_smooth hy 0).comp
      (f := fun q : (ℝ × ℂ × ℝ) × ℂ × ℝ => (q.1.1,q.2)) _ (by fun_prop)
  exact h.continuousAt

/-- A single positive constant controls all limiting saddle differentials on
its compact annulus. -/
theorem costaSaddleExtendedSection_base_uniform :
    ∃ m > 0, ∀ y ∈ costaSaddleAnnulus, ∀ w : ℂ × ℝ,
      m * ‖w‖ ≤ ‖fderiv ℝ (fun q => costaSaddleExtendedSection (0,q)) (y,0) w‖ := by
  let A := fun y : ℂ => fderiv ℝ (fun q => costaSaddleExtendedSection (0,q)) (y,0)
  let S := costaSaddleAnnulus ×ˢ Metric.sphere (0 : ℂ × ℝ) 1
  have hs : IsCompact S := costaSaddleAnnulus_compact.prod (isCompact_sphere _ _)
  have hne : S.Nonempty := by
    refine ⟨((1 : ℂ),((1 : ℂ),0)), ?_⟩
    norm_num [S,costaSaddleAnnulus,Metric.mem_sphere,Prod.norm_def]
  have hcont : ContinuousOn (fun p : ℂ × (ℂ × ℝ) => ‖A p.1 p.2‖) S := by
    intro p hp
    have hy : p.1 ≠ 0 := fun h => costaSaddleAnnulus_avoids (h ▸ hp.1)
    have hA : ContinuousAt A p.1 := by
      have h := (costaSaddleExtendedSection_differential_continuous hy).comp
        (f := fun z : ℂ => ((0 : ℝ),z,(0 : ℝ))) (by fun_prop)
      simpa [A,Function.comp_def] using h
    exact (hA.comp continuousAt_fst |>.clm_apply continuousAt_snd |>.norm).continuousWithinAt
  obtain ⟨p,hp,hmin⟩ := hs.exists_isMinOn hne hcont
  have hpone : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hp.2
  have hpos : 0 < ‖A p.1 p.2‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hy : p.1 ≠ 0 := fun h => costaSaddleAnnulus_avoids (h ▸ hp.1)
    have hw := costaSaddleExtendedSection_base_injective hy (hz.trans (map_zero _).symm)
    have := congrArg norm hw
    simp [hpone] at this
  refine ⟨‖A p.1 p.2‖,hpos,?_⟩
  intro y hy w
  by_cases hw : w = 0
  · simp [hw]
  · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let v : ℂ × ℝ := ‖w‖⁻¹ • w
    have hv : ‖v‖ = 1 := by simp [v,norm_smul,hn.ne']
    have hvS : (y,v) ∈ S := by
      exact ⟨hy,by simpa [Metric.mem_sphere,dist_zero_right] using hv⟩
    have hmin' := hmin hvS
    change ‖A p.1 p.2‖ ≤ ‖A y v‖ at hmin'
    have heq : ‖A y v‖ = ‖w‖⁻¹ * ‖A y w‖ := by
      simp [v,norm_smul]
    rw [heq] at hmin'
    have hmul := mul_le_mul_of_nonneg_right hmin' hn.le
    simpa [hn.ne',mul_assoc,mul_comm,mul_left_comm] using hmul

open Metric Set in
/-- The complete saddle-section differential has one uniform lower bound
for small positive scales and small rescaled times. -/
theorem costaSaddleSection_uniform_lower :
    ∃ m > 0, ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ y ∈ costaSaddleAnnulus, ∀ t : ℝ, |t| ≤ δ → ∀ w : ℂ × ℝ,
      m * ‖w‖ ≤ ‖fderiv ℝ (costaSaddleSection r) (y,t) w‖ := by
  obtain ⟨m,hm,hbase⟩ := costaSaddleExtendedSection_base_uniform
  let A := fun p : ℝ × ℂ × ℝ =>
    fderiv ℝ (fun q => costaSaddleExtendedSection (p.1,q)) (p.2.1,p.2.2)
  let S := ({0} : Set ℝ) ×ˢ (costaSaddleAnnulus ×ˢ ({0} : Set ℝ))
  have hs : IsCompact S := isCompact_singleton.prod (costaSaddleAnnulus_compact.prod isCompact_singleton)
  let U := {p : ℝ × ℂ × ℝ | p.1 ≠ 0 → ∀ w : ℂ × ℝ,
    (m/2) * ‖w‖ ≤ ‖fderiv ℝ (costaSaddleSection p.1) (p.2.1,p.2.2) w‖}
  have hsu : S ⊆ interior U := by
    rintro ⟨r,y,t⟩ ⟨hr,hy,ht⟩
    change r = 0 at hr
    change t = 0 at ht
    subst r t
    have hy0 : y ≠ 0 := fun h => costaSaddleAnnulus_avoids (h ▸ hy)
    have hm2 : 0 < m/2 := by positivity
    apply mem_interior_iff_mem_nhds.mpr
    have hcont := (costaSaddleExtendedSection_differential_continuous hy0).eventually
      (Metric.ball_mem_nhds (A (0,y,0)) hm2)
    have hgerm := (show ContinuousAt (fun p : ℝ × ℂ × ℝ => (p.1,p.2.1)) (0,y,0) by
      fun_prop).eventually (costaSaddleExtendedSection_germ y)
    filter_upwards [hcont,hgerm] with p hp hg
    intro hr w
    have hd := (hg hr p.2.2).fderiv_eq (𝕜 := ℝ)
    have hb := hbase y hy w
    have hop : ‖A p w - A (0,y,0) w‖ ≤ (m/2) * ‖w‖ := by
      have hh := (A p - A (0,y,0)).le_opNorm w
      have he : ‖A p - A (0,y,0)‖ ≤ m/2 := by
        simpa [Metric.mem_ball,dist_eq_norm] using (Metric.mem_ball.mp hp).le
      exact hh.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    have hbound : (m/2) * ‖w‖ ≤ ‖A p w‖ := by
      have ht := norm_sub_norm_le (A (0,y,0) w) (A p w)
      have hn := norm_sub_rev (A p w) (A (0,y,0) w)
      change m * ‖w‖ ≤ ‖A (0,y,0) w‖ at hb
      linarith
    change (m/2) * ‖w‖ ≤ ‖A p w‖ at hbound
    change fderiv ℝ (fun q => costaSaddleExtendedSection (p.1,q)) (p.2.1,p.2.2) = _ at hd
    simpa [A,hd] using hbound
  obtain ⟨δ,hδ,hδU⟩ := hs.exists_cthickening_subset_open (isOpen_interior (s := U)) hsu
  refine ⟨m/2,by positivity,δ,hδ,?_⟩
  intro r hr hrδ y hy t ht w
  have hdist : dist (r,y,t) (0,y,0) ≤ δ := by
    simp only [Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs]
    exact max_le (by simpa [abs_of_pos hr] using hrδ) (max_le hδ.le ht)
  have hp : (r,y,t) ∈ U := interior_subset (hδU (mem_cthickening_of_dist_le _
    (0,y,0) δ S ⟨rfl,hy,rfl⟩ hdist))
  exact hp hr.ne' w

/-- Periodicity of the full height-kernel differential, including time. -/
theorem costaArticleSectionKernel_fderiv_period (D : CostaBackground) {z w : ℂ}
    (h : costaTorusProjection w = costaTorusProjection z) (t : ℝ) :
    fderiv ℝ (costaArticleSectionKernel D) (w,t) =
      fderiv ℝ (costaArticleSectionKernel D) (z,t) := by
  let l : squareLattice := ⟨w-z,QuotientAddGroup.eq_iff_sub_mem.mp h⟩
  have hw : w = z + (l : ℂ) := (add_sub_cancel z w).symm
  rw [hw]
  let K := costaArticleSectionKernel D
  let a : ℂ × ℝ := (l,0)
  have he : (fun p => K (p+a)) = K := by
    funext p
    simp only [K,a,costaArticleSectionKernel,Prod.snd_add,Prod.fst_add,add_zero,
      costaChallenge_projection,costaTorusProjection_add_period]
  have hd : (fun p => fderiv ℝ K (p+a)) = fderiv ℝ K := by
    funext p
    rw [← fderiv_comp_add_right,he]
  have hp : (z+(l:ℂ),t) = (z,t)+a := by simp [a]
  exact hp ▸ congrFun hd (z,t)

/-- The quantitative saddle bound transfers to the unscaled article kernel
on the punctured carrier. The source norm and saddle weight are required
small, exactly as in the existing Gram nondegeneracy theorem. -/
theorem costaArticleSectionKernel_near_saddle_uniform_lower
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) :
    ∃ m > 0, ∃ δ > 0, ∀ (ε : ℝ) (hε : 0 < ε)
      (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ ≤ δ → ∀ p : CostaPhysicalHoleCarrier ε, costaPhysicalHoleWeight H ε p < δ →
      ∀ z : ℂ, costaTorusProjection z = p.val → ∀ w : ℂ × ℝ,
      m * ‖w‖ ≤ ‖fderiv ℝ (costaArticleSectionKernel D)
        (z,(costaCarrierTimeJet H ε hε α u p).1) w‖ := by
  obtain ⟨c,hc,h⟩ := costaSaddleAnnulus_lift H D
  obtain ⟨m,hm,s,hs,hg⟩ := costaSaddleSection_uniform_lower
  let L : ℝ := 2 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨m,hm,min c (min s (s/L)),by positivity,?_⟩
  intro ε hε u hu p hp z hz w
  let r := costaPhysicalHoleWeight H ε p
  have hr : 0 < r := costaPhysicalHoleWeight_pos H ε hε p
  have hpball : p ∈ Metric.ball p (r / (8 * Real.pi)) := Metric.mem_ball_self (by positivity)
  obtain ⟨y,hy,he,_,hreg,hx,hi,_⟩ := h ε hε p (lt_min_iff.mp hp).1 p hpball
  have hsource : L * ‖u‖ ≤ s := by
    rw [mul_comm]
    exact (le_div_iff₀ hl).mp (le_min_iff.mp (le_min_iff.mp hu).2).2
  have hj := (costaCarrierTimeJet_scaled_bound H ε hε α u p p hpball).trans hsource
  let j := costaCarrierTimeJet H ε hε α u p
  have ht : |j.1/r| ≤ s := by
    have hh := norm_fst_le (costaSaddleJet r j)
    change ‖j.1/r‖ ≤ ‖costaSaddleJet r j‖ at hh
    exact (by simpa [Real.norm_eq_abs,abs_div] using hh.trans hj)
  have hbound := hg r hr (lt_min_iff.mp (lt_min_iff.mp hp).2).1.le y hy (j.1/r) ht w
  have heg := costaSaddleSection_germ D ha hr (y,j.1/r) hreg hx hi
  have hk : ContDiffAt ℝ 2 (costaArticleSectionKernel D) ((omega,0) + r • (y,j.1/r)) := by
    change ContDiffAt ℝ 2 _ (omega + r • y,0+r*(j.1/r))
    exact (costaArticleSectionKernel_smooth D ha hreg hx _).of_le (by simp)
  have hd := (costaDilation_derivatives (costaArticleSectionKernel D) (omega,0) (y,j.1/r) hr hk).1
  have hp' : ((omega,0) + r • (y,j.1/r) : ℂ × ℝ) = (omega + r • y,j.1) := by
    refine Prod.ext rfl ?_
    change 0 + r * (j.1/r) = j.1
    rw [zero_add,mul_div_cancel₀ _ hr.ne']
  rw [heg.fderiv_eq,hd,hp'] at hbound
  rw [costaArticleSectionKernel_fderiv_period D (hz.trans he.symm)]
  exact hbound

end SteklovLean.Costa

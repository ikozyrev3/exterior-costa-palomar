module

public import SteklovLean.Costa.FlowSaddleAnnulus
public import SteklovLean.Costa.FlowSaddleExtension
public import SteklovLean.Costa.FlowSaddleOscillation

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped NNReal ContDiff Topology
set_option maxHeartbeats 4000000

/-- The full second slice differential varies smoothly through the limiting
saddle section, jointly in scale, position and time. -/
theorem costaSaddleExtendedSection_secondDifferential_smooth {y : ℂ} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ =>
      fderiv ℝ (fderiv ℝ (fun q => costaSaddleExtendedSection (p.1,q))) (p.2.1,p.2.2)) (0,y,0) := by
  apply ContDiffAt.fderiv (f := fun p : ℝ × ℂ × ℝ => fun q =>
    fderiv ℝ (fun z => costaSaddleExtendedSection (p.1,z)) q)
    (g := fun p => (p.2.1,p.2.2)) (n := ∞) _ (by fun_prop) (by simp)
  apply ContDiffAt.fderiv (f := fun p : (ℝ × ℂ × ℝ) × ℂ × ℝ => fun q =>
    costaSaddleExtendedSection (p.1.1,q)) (g := fun p => p.2)
    (n := ∞) _ (by fun_prop) (by simp)
  exact (costaSaddleExtendedSection_smooth hy 0).comp
    (f := fun q : ((ℝ × ℂ × ℝ) × ℂ × ℝ) × ℂ × ℝ => (q.1.1.1,q.2)) _ (by fun_prop)

/-- Uniform Lipschitz control of the second slice differential on a compact
saddle tubular neighborhood. -/
theorem costaSaddleExtendedSection_secondDifferential_uniform_lipschitz :
    ∃ δ > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (fun p : ℝ × ℂ × ℝ =>
        fderiv ℝ (fderiv ℝ (fun q => costaSaddleExtendedSection (p.1,q))) (p.2.1,p.2.2))
        (cthickening δ (({0} : Set ℝ) ×ˢ (costaSaddleAnnulus ×ˢ ({0} : Set ℝ)))) := by
  let A := fun p : ℝ × ℂ × ℝ =>
    fderiv ℝ (fderiv ℝ (fun q => costaSaddleExtendedSection (p.1,q))) (p.2.1,p.2.2)
  let S := ({0} : Set ℝ) ×ˢ (costaSaddleAnnulus ×ˢ ({0} : Set ℝ))
  have hs : IsCompact S := isCompact_singleton.prod (costaSaddleAnnulus_compact.prod isCompact_singleton)
  let U := {p | ContDiffAt ℝ 1 A p}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp =>
    (show ContDiffAt ℝ 1 A p from hp).eventually (by norm_num)
  have hsu : S ⊆ U := by
    rintro ⟨r,y,t⟩ ⟨hr,hy,ht⟩
    change r = 0 at hr
    change t = 0 at ht
    subst r t
    have hy0 : y ≠ 0 := fun h => costaSaddleAnnulus_avoids (h ▸ hy)
    change ContDiffAt ℝ 1 A (0,y,0)
    exact (costaSaddleExtendedSection_secondDifferential_smooth hy0).of_le (by norm_num)
  obtain ⟨δ,hδ,hδU⟩ := hs.exists_cthickening_subset_open ho hsu
  let T := cthickening δ S
  have hT : IsCompact T := hs.cthickening
  have hlocal : LocallyLipschitzOn T A := by
    intro z hz
    obtain ⟨L,V,hV,hL⟩ := (show ContDiffAt ℝ 1 A z from hδU hz).exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hL⟩
  obtain ⟨L,hL⟩ := hlocal.exists_lipschitzOnWith_of_compact hT
  exact ⟨δ,hδ,L,hL⟩


/-- Uniform second-derivative Lipschitz estimate for actual rescaled
saddle sections at a common positive scale. -/
theorem costaSaddleSection_secondDifferential_uniform_lipschitz :
    ∃ δ > 0, ∃ L : ℝ≥0, ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ y ∈ costaSaddleAnnulus, ∀ z ∈ costaSaddleAnnulus,
      ∀ t v : ℝ, |t| ≤ δ → |v| ≤ δ →
      ‖fderiv ℝ (fderiv ℝ (costaSaddleSection r)) (y,t) - fderiv ℝ (fderiv ℝ (costaSaddleSection r)) (z,v)‖ ≤
        (L : ℝ) * ‖(y,t) - (z,v)‖ := by
  obtain ⟨δ₁,hδ₁,L,hL⟩ := costaSaddleExtendedSection_secondDifferential_uniform_lipschitz
  let S := ({0} : Set ℝ) ×ˢ costaSaddleAnnulus
  have hs : IsCompact S := isCompact_singleton.prod costaSaddleAnnulus_compact
  let U := {p : ℝ × ℂ | p.1 ≠ 0 → ∀ t : ℝ,
    (fun q => costaSaddleExtendedSection (p.1,q)) =ᶠ[𝓝 (p.2,t)] costaSaddleSection p.1}
  have hsu : S ⊆ interior U := by
    rintro ⟨r,y⟩ ⟨hr,hy⟩
    change r = 0 at hr
    subst r
    exact mem_interior_iff_mem_nhds.mpr (costaSaddleExtendedSection_germ y)
  obtain ⟨δ₂,hδ₂,hδ₂U⟩ := hs.exists_cthickening_subset_open (isOpen_interior (s := U)) hsu
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,L,?_⟩
  intro r hr hrδ y hy z hz t v ht hv
  have hr1 : r ≤ δ₁ := hrδ.trans (min_le_left _ _)
  have hr2 : r ≤ δ₂ := hrδ.trans (min_le_right _ _)
  have hpair (a : ℂ) (ha : a ∈ costaSaddleAnnulus) : (r,a) ∈ U := by
    apply interior_subset (hδ₂U (mem_cthickening_of_dist_le _ (0,a) δ₂ S ⟨rfl,ha⟩ ?_))
    simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hr, hδ₂.le] using hr2
  have htube (a : ℂ) (ha : a ∈ costaSaddleAnnulus) (b : ℝ) (hb : |b| ≤ δ) :
      (r,a,b) ∈ cthickening δ₁ (({0} : Set ℝ) ×ˢ (costaSaddleAnnulus ×ˢ ({0} : Set ℝ))) := by
    have hmem : (0,a,0) ∈ (({0} : Set ℝ) ×ˢ (costaSaddleAnnulus ×ˢ ({0} : Set ℝ))) :=
      ⟨rfl,ha,rfl⟩
    apply mem_cthickening_of_dist_le _ (0,a,0) δ₁ _ hmem
    simp only [Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs]
    exact max_le (by simpa [abs_of_pos hr] using hr1)
      (max_le hδ₁.le (hb.trans (min_le_left _ _)))
  have hg1 := ((hpair y hy) hr.ne' t).fderiv (𝕜 := ℝ) |>.fderiv_eq (𝕜 := ℝ)
  have hg2 := ((hpair z hz) hr.ne' v).fderiv (𝕜 := ℝ) |>.fderiv_eq (𝕜 := ℝ)
  have hh := hL.dist_le_mul (r,y,t) (htube y hy t ht) (r,z,v) (htube z hz v hv)
  rw [dist_eq_norm,dist_eq_norm] at hh
  change ‖fderiv ℝ (fderiv ℝ (fun q => costaSaddleExtendedSection (r,q))) (y,t) -
    fderiv ℝ (fderiv ℝ (fun q => costaSaddleExtendedSection (r,q))) (z,v)‖ ≤ _ at hh
  rw [hg1,hg2] at hh
  simpa [Prod.norm_def] using hh


/-- The exact blow-up identity transfers second-differential variation to
the article kernel, with the positive blow-up scale retained. -/
theorem costaArticleSectionKernel_secondDifferential_saddle_lipschitz
    (D : CostaBackground) (ha : costaChallengeIsArticleBackground D) :
    ∃ δ > 0, ∃ L : ℝ≥0, ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ y ∈ costaSaddleAnnulus, ∀ z ∈ costaSaddleAnnulus,
      ∀ t v : ℝ, |t| ≤ δ → |v| ≤ δ →
      (∀ w ∈ ({y,z} : Set ℂ), omega + r • w ∈ costaRegularParameters ∧
        costaEuclideanCover (omega + r • w) ≠ 0 ∧
        ‖costaEuclideanCover (omega + r • w)‖ < 2 * D.radius) →
      ‖r • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D)) (omega + r • y,r*t) -
        r • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D)) (omega + r • z,r*v)‖ ≤
          (L : ℝ) * ‖(y,t) - (z,v)‖ := by
  obtain ⟨δ,hδ,L,hL⟩ := costaSaddleSection_secondDifferential_uniform_lipschitz
  refine ⟨δ,hδ,L,?_⟩
  intro r hr hrδ y hy z hz t v ht hv hreg
  have hderiv (w : ℂ) (a : ℝ) (hw : w ∈ ({y,z} : Set ℂ)) :
      fderiv ℝ (fderiv ℝ (costaSaddleSection r)) (w,a) =
        r • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D)) (omega+r • w,r*a) := by
    obtain ⟨hz',hx,hi⟩ := hreg w hw
    have hg := costaSaddleSection_germ D ha hr (w,a) hz' hx hi
    have hk : ContDiffAt ℝ 2 (costaArticleSectionKernel D) ((omega,0) + r • (w,a)) := by
      change ContDiffAt ℝ 2 _ (omega + r • w,0+r*a)
      exact (costaArticleSectionKernel_smooth D ha hz' hx _).of_le (by simp)
    have hd := (costaDilation_derivatives (costaArticleSectionKernel D) (omega,0) (w,a) hr hk).2
    have hp : ((omega,0) + r • (w,a) : ℂ × ℝ) = (omega+r • w,r*a) := by
      ext <;> simp
    rw [(hg.fderiv (𝕜 := ℝ)).fderiv_eq,hd,hp]
  have hh := hL r hr hrδ y hy z hz t v ht hv
  rw [hderiv y t (by simp),hderiv z v (by simp)] at hh
  exact hh


/-- Periodicity also holds for the full spatial-time second differential. -/
theorem costaArticleSectionKernel_secondDifferential_period (D : CostaBackground) {z w : ℂ}
    (h : costaTorusProjection w = costaTorusProjection z) (t : ℝ) :
    fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D)) (w,t) =
      fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D)) (z,t) := by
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
  have hh : (fun p => fderiv ℝ (fderiv ℝ K) (p+a)) = fderiv ℝ (fderiv ℝ K) := by
    funext p
    rw [← fderiv_comp_add_right,hd]
  have hp : (z+(l:ℂ),t) = (z,t)+a := by simp [a]
  exact hp ▸ congrFun hh (z,t)

/-- The scale times the article-kernel second differential has uniform
Hölder oscillation along the source jet on a near-saddle carrier ball. -/
theorem costaArticleSectionKernel_scaledSecondDifferential_carrier_holder_near_saddle
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) :
    ∃ C > 0, ∃ δ > 0, ∃ e > 0, ∀ (ε : ℝ) (hε : 0 < ε), ε < e →
      ∀ (α : ℝ≥0), α ≤ 1 → ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α), ‖u‖ ≤ δ →
      ∀ (p x y : CostaPhysicalHoleCarrier ε),
      let r := costaPhysicalHoleWeight H ε p
      r < δ → x ∈ ball p (r / (8 * Real.pi)) → y ∈ ball p (r / (8 * Real.pi)) →
      ∀ a b : ℂ, costaTorusProjection a = x.val → costaTorusProjection b = y.val →
      ‖r • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D)) (a,(costaCarrierTimeJet H ε hε α u x).1) -
        r • fderiv ℝ (fderiv ℝ (costaArticleSectionKernel D)) (b,(costaCarrierTimeJet H ε hε α u y).1)‖ ≤
        C * (1 + ‖u‖) * (dist x y / r) ^ (α : ℝ) := by
  obtain ⟨c,hc,hgeom⟩ := costaSaddleAnnulus_lift H D
  obtain ⟨d,hd,L,hLip⟩ := costaArticleSectionKernel_secondDifferential_saddle_lipschitz D ha
  obtain ⟨A,e,hA,he,hpair⟩ := costaCarrierTimeJet_scaled_pair H
  let N : ℝ := 2 + (nnHolderNorm 1 (costaArticleSaddleWeightCMap H) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  let δ := min c (min d (d/N))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let C : ℝ := ((L : ℝ)+1) * max 1 A
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,δ,hδ,e,he,?_⟩
  intro ε hε hεe α hα u hu p x y r hrδ hx hy a b hax hby
  have hr : 0 < r := costaPhysicalHoleWeight_pos H ε hε p
  have hrc : r < c := hrδ.trans_le (min_le_left _ _)
  have hrd : r ≤ d := (hrδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have huN : N * ‖u‖ ≤ d := by
    rw [mul_comm]
    exact (le_div_iff₀ hN).mp ((le_min_iff.mp (le_min_iff.mp hu).2).2)
  obtain ⟨z,hz,hzx,hzball,hzreg,hzpos,hzinner,_⟩ := hgeom ε hε p hrc x hx
  obtain ⟨w,hw,hwy,hwball,hwreg,hwpos,hwinner,_⟩ := hgeom ε hε p hrc y hy
  let j := fun q => costaSaddleJet r (costaCarrierTimeJet H ε hε α u q)
  have hj (q : CostaPhysicalHoleCarrier ε) (hq : q ∈ ball p (r / (8 * Real.pi))) : ‖j q‖ ≤ d :=
    (costaCarrierTimeJet_scaled_bound H ε hε α u p q hq).trans huN
  have ht : |(j x).1| ≤ d := by
    simpa [Real.norm_eq_abs] using (norm_fst_le (j x)).trans (hj x hx)
  have hv : |(j y).1| ≤ d := by
    simpa [Real.norm_eq_abs] using (norm_fst_le (j y)).trans (hj y hy)
  have hreg (w' : ℂ) (hw' : w' ∈ ({z,w} : Set ℂ)) :
      omega + r • w' ∈ costaRegularParameters ∧ costaEuclideanCover (omega+r • w') ≠ 0 ∧
        ‖costaEuclideanCover (omega+r • w')‖ < 2 * D.radius := by
    simp only [mem_insert_iff,mem_singleton_iff] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨hzreg,hzpos,hzinner⟩
    · exact ⟨hwreg,hwpos,hwinner⟩
  have hk := hLip r hr hrd z hz w hw (j x).1 (j y).1 ht hv hreg
  have ht1 : r * (j x).1 = (costaCarrierTimeJet H ε hε α u x).1 := by
    change r * ((costaCarrierTimeJet H ε hε α u x).1 / r) = _
    exact mul_div_cancel₀ _ hr.ne'
  have ht2 : r * (j y).1 = (costaCarrierTimeJet H ε hε α u y).1 := by
    change r * ((costaCarrierTimeJet H ε hε α u y).1 / r) = _
    exact mul_div_cancel₀ _ hr.ne'
  rw [ht1,ht2,← costaArticleSectionKernel_secondDifferential_period D (hax.trans hzx.symm),
    ← costaArticleSectionKernel_secondDifferential_period D (hby.trans hwy.symm)] at hk
  have hspace := (costaSaddleAnnulus_distance H hε p x y z w α hα hx hy hzx hzball hwy hwball).2
  have htime := (norm_fst_le (j x - j y)).trans (hpair ε hε hεe α hα u p x y hx hy)
  have hR : 0 ≤ (dist x y / r) ^ (α : ℝ) := Real.rpow_nonneg (div_nonneg dist_nonneg hr.le) _
  have hnorm : ‖(z,(j x).1) - (w,(j y).1)‖ ≤
      (1 + A * ‖u‖) * (dist x y / r) ^ (α : ℝ) := by
    rw [Prod.norm_def]
    apply max_le
    · exact hspace.trans (le_mul_of_one_le_left hR (le_add_of_nonneg_right (mul_nonneg hA.le (norm_nonneg u))))
    · exact htime.trans (mul_le_mul_of_nonneg_right (by linarith : A * ‖u‖ ≤ 1 + A * ‖u‖) hR)
  have hC' : (L : ℝ) * (1 + A * ‖u‖) ≤ C * (1 + ‖u‖) := by
    have hL : 0 ≤ (L : ℝ) := NNReal.coe_nonneg _
    dsimp [C]
    have hmax : 1 ≤ max 1 A := le_max_left _ _
    have hmax' : A ≤ max 1 A := le_max_right _ _
    have hh : 1 + A * ‖u‖ ≤ max 1 A * (1 + ‖u‖) := by
      have hh' := mul_le_mul_of_nonneg_right hmax' (norm_nonneg u)
      nlinarith only [hmax,hh']
    have ht := mul_le_mul_of_nonneg_left hh hL
    have hpos : 0 ≤ max 1 A * (1 + ‖u‖) := by positivity
    calc
      _ ≤ (L : ℝ) * (max 1 A * (1 + ‖u‖)) := ht
      _ ≤ ((L : ℝ) + 1) * (max 1 A * (1 + ‖u‖)) :=
        mul_le_mul_of_nonneg_right (by linarith) hpos
      _ = _ := by
        change ((L : ℝ) + 1) * (max 1 A * (1 + ‖u‖)) =
          ((L : ℝ) + 1) * max 1 A * (1 + ‖u‖)
        ring
  calc
    _ ≤ (L : ℝ) * ‖(z,(j x).1) - (w,(j y).1)‖ := hk
    _ ≤ (L : ℝ) * ((1 + A * ‖u‖) * (dist x y / r) ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left hnorm (NNReal.coe_nonneg _)
    _ ≤ C * (1 + ‖u‖) * (dist x y / r) ^ (α : ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_right hC' hR]

end SteklovLean.Costa

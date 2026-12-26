module

public import SteklovLean.Costa.FlowHeightAscoli
public import SteklovLean.Costa.FlowHeightDirectionSequence
public import SteklovLean.Costa.FlowHeightLimitRegularity
public import SteklovLean.Costa.FlowHeightSchauderNeighborhood
public import SteklovLean.Costa.FlowHeightUniformCurry

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem costaMeridian_hessian_quotients_compact_corrected (D : CostaChallenge.CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x : costaPhysicalHoleInteriorLift ε, x.val ∈ costaRegularParameters →
        ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
          ∀ (a : ℕ → ℂ) (h : ℕ → ℝ),
            (∀ n, ‖a n‖ ≤ r ∧ ‖a n‖ = |h n| ∧ h n ≠ 0) →
            let T := closedBall ((0,-1/128) : CostaGTPlane) δ
            let φ := costaHeightFlatChart (costaHeightFlatOrigin x.val r) r
            let f := costaTimeReading H ε hε α u
            let Q := fun n => iteratedFDeriv ℝ 2
              ((h n)⁻¹ • ((fun y => f (y+a n)) - f) ∘ φ)
            let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
            ∃ g : BoundedContinuousFunction T
                (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => CostaGTPlane) ℝ),
              ∃ σ : ℕ → ℕ, StrictMono σ ∧
                ∀ η > 0, ∀ᶠ n in atTop, ∀ z : T, dist (Q (σ n) z.val) (g z) < η := by
  obtain ⟨s,hs,he⟩ := costaMeridian_cutoff_hessian_holder D ha H O α hα hα1
  refine ⟨s,hs,?_⟩
  intro ε hε u hu hres x hx
  obtain ⟨r,δ,hr,hδ,C,hQ⟩ := he ε hε u hu hres x hx
  refine ⟨r,δ,hr,hδ,?_⟩
  intro a h hinc T φ f Q
  let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hb (n : ℕ) (z : CostaGTPlane) (hz : z ∈ T) : dist (Q n z) 0 ≤ C := by
    rw [dist_zero_right]
    exact (hQ (a n) (h n) (hinc n).1 (hinc n).2.1 (hinc n).2.2).1 z hz
  have hh (n : ℕ) : HolderOnWith C α (Q n) T :=
    (hQ (a n) (h n) (hinc n).1 (hinc n).2.1 (hinc n).2.2).2
  obtain ⟨g,σ,hσ,hlim⟩ := costaHolderOnCompact_subsequence T (isCompact_closedBall _ _)
    α C C hα 0 Q hb hh
  refine ⟨g,σ,hσ,?_⟩
  intro η hη
  have hh' := hlim.eventually (Metric.ball_mem_nhds g hη)
  filter_upwards [hh'] with n hn z
  exact (BoundedContinuousFunction.dist_coe_le_dist z).trans_lt (Metric.mem_ball.mp hn)


theorem costaMeridian_quotient_hessian_uniform_norm_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x : costaPhysicalHoleInteriorLift ε, x.val ∈ costaRegularParameters →
        ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
          ∀ (a : ℕ → ℂ) (h : ℕ → ℝ),
            (∀ n, ‖a n‖ ≤ r ∧ ‖a n‖ = |h n| ∧ h n ≠ 0) →
            let T := closedBall ((0,-1/128) : CostaGTPlane) δ
            let φ := costaHeightFlatChart (costaHeightFlatOrigin x.val r) r
            let f := costaTimeReading H ε hε α u
            let W := fun n => ((h n)⁻¹ • ((fun y => f (y+a n)) - f)) ∘ φ
            ∃ G : T → (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ),
              ∃ σ : ℕ → ℕ, StrictMono σ ∧
                ∀ η > 0, ∀ᶠ n in atTop, ∀ z : T,
                  ‖fderiv ℝ (fderiv ℝ (W (σ n))) z.val - G z‖ < η := by
  obtain ⟨s,hs,he⟩ := costaMeridian_hessian_quotients_compact_corrected D ha H O α hα hα1
  refine ⟨s,hs,?_⟩
  intro ε hε u hu hres x hx
  obtain ⟨r,δ,hr,hδ,hcomp⟩ := he ε hε u hu hres x hx
  refine ⟨r,δ,hr,hδ,?_⟩
  intro a h ha' T φ f W
  obtain ⟨g,σ,hσ,hg⟩ := hcomp a h ha'
  refine ⟨fun z => costaPlaneHessianCurry (g z),σ,hσ,?_⟩
  intro η hη
  filter_upwards [hg η hη] with n hn z
  have heq : (W (σ n)) = (h (σ n))⁻¹ • (((fun y => f (y+a (σ n))) - f) ∘ φ) := by funext y; rfl
  rw [← costaPlaneHessianCurry_iterated,heq]
  apply (costaPlaneHessianCurry_dist _ _).trans_lt
  simpa [dist_eq_norm] using hn z


theorem costaMeridian_directional_hessian_compact_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x : costaPhysicalHoleInteriorLift ε, x.val ∈ costaRegularParameters →
        ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
          ∀ v : ℂ, ‖v‖ = 1 →
            let T := closedBall ((0,-1/128) : CostaGTPlane) δ
            let φ := costaHeightFlatChart (costaHeightFlatOrigin x.val r) r
            let f := costaTimeReading H ε hε α u
            let V := r⁻¹ • equivRealProdCLM v
            let t := costaPositiveStep r
            let W := fun n => (t n)⁻¹ • ((fun z => (f ∘ φ) (z+t n • V)) - (f ∘ φ))
            ∃ G : T → (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ),
              ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (t ∘ σ) atTop (𝓝[≠] (0:ℝ)) ∧
                ∀ η > 0, ∀ᶠ n in atTop, ∀ z : T,
                  ‖fderiv ℝ (fderiv ℝ (W (σ n))) z.val - G z‖ < η := by
  obtain ⟨s,hs,he⟩ := costaMeridian_quotient_hessian_uniform_norm_corrected D ha H O α hα hα1
  refine ⟨s,hs,?_⟩
  intro ε hε u hu hres x hx
  obtain ⟨r,δ,hr,hδ,hcomp⟩ := he ε hε u hu hres x hx
  refine ⟨r,δ,hr,hδ,?_⟩
  intro v hv T φ f V t W
  let a (n : ℕ) : ℂ := t n • v
  have hp := costaPositiveStep_properties r hr
  have ha' (n : ℕ) : ‖a n‖ ≤ r ∧ ‖a n‖ = |t n| ∧ t n ≠ 0 := by
    have hnorm : ‖a n‖ = |t n| := by simp [a,Real.norm_eq_abs,hv]
    exact ⟨by rw [hnorm,abs_of_pos (hp.1 n).1]; exact (hp.1 n).2,
      hnorm,ne_of_gt (hp.1 n).1⟩
  obtain ⟨G,σ,hσ,hG⟩ := hcomp a t ha'
  refine ⟨G,σ,hσ,hp.2.comp hσ.tendsto_atTop,?_⟩
  intro η hη
  filter_upwards [hG η hη] with n hn z
  have hw : W (σ n) = ((t (σ n))⁻¹ • ((fun y => f (y+a (σ n))) - f)) ∘ φ := by
    change ((t (σ n))⁻¹ • ((fun z => (f ∘ φ) (z+t (σ n) • V)) - (f ∘ φ))) = _
    rw [costaFlatChart_quotient]
    have hV : costaHeightFlatLinear r V = v := costaFlatChart_unit_direction r hr.ne' v
    rw [hV]
  rw [hw]
  exact hn z


theorem costaMeridian_directional_hessian_contDiffAt_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x : costaPhysicalHoleInteriorLift ε, x.val ∈ costaRegularParameters →
        ∃ r : ℝ, 0 < r ∧ ∀ v : ℂ, ‖v‖ = 1 →
          let φ := costaHeightFlatChart (costaHeightFlatOrigin x.val r) r
          let U := costaTimeReading H ε hε α u ∘ φ
          let V := r⁻¹ • equivRealProdCLM v
          ∃ ρ : ℝ, 0 < ρ ∧
            ∀ z ∈ ball ((0,-1/128) : CostaGTPlane) ρ,
              ContDiffAt ℝ 1 (fun y => fderiv ℝ (fderiv ℝ U) y V) z := by
  obtain ⟨s,hs,he⟩ := costaMeridian_directional_hessian_compact_corrected D ha H O α hα hα1
  refine ⟨s,hs,?_⟩
  intro ε hε u hu hres x hx
  obtain ⟨r,δ,hr,hδ,hcomp⟩ := he ε hε u hu hres x hx
  refine ⟨r,hr,?_⟩
  intro v hv φ U V
  obtain ⟨G,σ,hσ,ht,hG⟩ := hcomp v hv
  let z₀ : CostaGTPlane := (0,-1/128)
  have hφ : ContDiff ℝ 2 φ := by
    unfold φ costaHeightFlatChart
    fun_prop
  have hf : ContDiffAt ℝ 2 (costaTimeReading H ε hε α u) x.val :=
    (costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds x.property)
  have hcenter : φ z₀ = x.val := (costaHeightFlatOrigin_center x.val r).2
  have hU : ContDiffAt ℝ 2 U z₀ := by
    have hf' : ContDiffAt ℝ 2 (costaTimeReading H ε hε α u) (φ z₀) := by rw [hcenter]; exact hf
    exact hf'.comp z₀ hφ.contDiffAt
  obtain ⟨R,hR,hRsub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hU.eventually (by norm_num))
  let ρ := min (δ/2) (R/2)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : ρ < δ := by dsimp [ρ]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρR : ρ ≤ R/2 := min_le_right _ _
  have htzero : Tendsto (fun n => costaPositiveStep r (σ n) • V) atTop (𝓝 (0:CostaGTPlane)) := by
    have h := (tendsto_nhdsWithin_iff.mp ht).1
    simpa using h.smul_const V
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    (htzero.eventually (ball_mem_nhds (0:CostaGTPlane) (show 0 < R/2 by positivity)))
  let t (n : ℕ) := costaPositiveStep r (σ (n+N))
  have htn : Tendsto t atTop (𝓝[≠] (0:ℝ)) := ht.comp (tendsto_add_atTop_nat N)
  have hreg : ∀ n z, z ∈ ball z₀ ρ → ContDiffAt ℝ 2 U z ∧ ContDiffAt ℝ 2 U (z+t n • V) := by
    intro n z hz
    have hzR : z ∈ ball z₀ R := by
      apply mem_ball.mpr
      exact (mem_ball.mp hz).trans_le (by linarith [hρR])
    have hs : ‖t n • V‖ < R/2 := by
      have hh := hN (n+N) (by omega)
      simpa [t,mem_ball,dist_zero_right] using hh
    have hzR' : z+t n • V ∈ ball z₀ R := by
      apply mem_ball.mpr
      apply (dist_triangle _ z _).trans_lt
      rw [dist_eq_norm,add_sub_cancel_left]
      linarith [mem_ball.mp hz]
    exact ⟨hRsub hzR,hRsub hzR'⟩
  let G' : closedBall z₀ ρ → (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) :=
    fun z => G ⟨z.val,closedBall_subset_closedBall hρδ.le z.property⟩
  have hG' : ∀ η > 0, ∀ᶠ n in atTop, ∀ z : closedBall z₀ ρ,
      ‖fderiv ℝ (fderiv ℝ ((t n)⁻¹ • ((fun y => U (y+t n • V)) - U))) z.val - G' z‖ < η := by
    intro η hη
    have hh := (tendsto_add_atTop_nat N).eventually (hG η hη)
    filter_upwards [hh] with n hn z
    exact hn ⟨z.val,closedBall_subset_closedBall hρδ.le z.property⟩
  have hd := costaUniformNormLimit_contDiffAtOnBall U V z₀ ρ t htn hreg G' hG'
  exact ⟨ρ,hρ,hd⟩


theorem costaMeridian_height_contDiffAt_three_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x : costaPhysicalHoleInteriorLift ε, x.val ∈ costaRegularParameters →
        ContDiffAt ℝ 3 (costaTimeReading H ε hε α u) x.val := by
  obtain ⟨s,hs,he⟩ := costaMeridian_directional_hessian_contDiffAt_corrected D ha H O α hα hα1
  refine ⟨s,hs,?_⟩
  intro ε hε u hu hres x hx
  obtain ⟨r,hr,hdir⟩ := he ε hε u hu hres x hx
  let z₀ : CostaGTPlane := (0,-1/128)
  let φ := costaHeightFlatChart (costaHeightFlatOrigin x.val r) r
  let U := costaTimeReading H ε hε α u ∘ φ
  obtain ⟨ρ1,hρ1,h1⟩ := hdir (1:ℂ) (by simp)
  obtain ⟨ρ2,hρ2,h2⟩ := hdir I (by simp)
  have hc1 := h1 z₀ (mem_ball_self hρ1)
  have hc2 := h2 z₀ (mem_ball_self hρ2)
  have hH : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ U)) z₀ := by
    apply costaPlaneLinearField_contDiffAt _ _ r hr.ne'
    · change ContDiffAt ℝ 1 (fun y => fderiv ℝ (fderiv ℝ U) y (r⁻¹ • (1,0))) z₀ at hc1
      exact hc1
    · change ContDiffAt ℝ 1 (fun y => fderiv ℝ (fderiv ℝ U) y (r⁻¹ • (0,1))) z₀ at hc2
      exact hc2
  have hφ : ContDiff ℝ 2 φ := by unfold φ costaHeightFlatChart; fun_prop
  have hcenter : φ z₀ = x.val := (costaHeightFlatOrigin_center x.val r).2
  have hf : ContDiffAt ℝ 2 (costaTimeReading H ε hε α u) x.val :=
    (costaPhysicalHoleWeightedSource_contDiffOn H ε hε α u).contDiffAt
      ((costaPhysicalHoleInteriorLift_isOpen ε).mem_nhds x.property)
  have hU : ContDiffAt ℝ 2 U z₀ := by
    have hf' : ContDiffAt ℝ 2 (costaTimeReading H ε hε α u) (φ z₀) := by rw [hcenter]; exact hf
    exact hf'.comp z₀ hφ.contDiffAt
  have hU3 : ContDiffAt ℝ 3 U z₀ := by
    rw [show (3:ℕ∞ω) = (2:ℕ)+1 by norm_num,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fderiv ℝ U,?_,?_⟩
    · apply Filter.eventually_iff_exists_mem.mp
      filter_upwards [hU.eventually (by norm_num)] with y hy
      exact (hy.differentiableAt (by norm_num)).hasFDerivAt
    · change ContDiffAt ℝ 2 (fderiv ℝ U) z₀
      rw [show (2:ℕ∞ω) = (1:ℕ)+1 by norm_num,contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fderiv ℝ (fderiv ℝ U),?_,hH⟩
      apply Filter.eventually_iff_exists_mem.mp
      filter_upwards [hU.eventually (by norm_num)] with y hy
      exact ((hy.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  let ψ : ℂ → CostaGTPlane := fun y =>
    equivRealProdCLM (r⁻¹ • (y - costaHeightFlatOrigin x.val r))
  have hψ : ContDiff ℝ 3 ψ := by
    unfold ψ
    fun_prop
  have hright (y : ℂ) : φ (ψ y) = y := by
    change costaHeightFlatOrigin x.val r + r •
      equivRealProdCLM.symm (equivRealProdCLM (r⁻¹ •
        (y - costaHeightFlatOrigin x.val r))) = y
    rw [ContinuousLinearEquiv.symm_apply_apply,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    exact add_sub_cancel _ _
  have hleft : ψ x.val = z₀ := by
    have hinj : Function.Injective φ := by
      intro y z hyz
      have hh : r • equivRealProdCLM.symm y = r • equivRealProdCLM.symm z := add_left_cancel hyz
      have := (smul_right_injective ℂ hr.ne') hh
      exact equivRealProdCLM.symm.injective this
    apply hinj
    rw [hright,hcenter]
  have hU3' : ContDiffAt ℝ 3 U (ψ x.val) := by rw [hleft]; exact hU3
  have hcomp := hU3'.comp (x.val) hψ.contDiffAt
  have heq : U ∘ ψ = costaTimeReading H ε hε α u := by
    funext y
    change costaTimeReading H ε hε α u (φ (ψ y)) = _
    rw [hright]
  simpa [heq,hleft] using hcomp


end SteklovLean.Costa

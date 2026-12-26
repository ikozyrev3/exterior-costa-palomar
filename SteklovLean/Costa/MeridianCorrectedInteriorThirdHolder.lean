module

public import SteklovLean.Costa.FlowHeightHolderLimit
public import SteklovLean.Costa.FlowHeightThirdChart
public import SteklovLean.Costa.FlowHeightThirdHolder
public import SteklovLean.Costa.MeridianCorrectedInteriorC3

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric Set
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
local instance costaCorrectedThirdHolderInstance1 : NormedAddCommGroup (CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance costaCorrectedThirdHolderInstance2 : NormedSpace ℝ (CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance costaCorrectedThirdHolderInstance3 : NormedAddCommGroup (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance costaCorrectedThirdHolderInstance4 : NormedSpace ℝ (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

theorem costaMeridian_hessian_quotients_holder_compact_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x : costaPhysicalHoleInteriorLift ε, x.val ∈ costaRegularParameters →
        ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∃ C : ℝ≥0,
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
              HolderWith C α g ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
                ∀ η > 0, ∀ᶠ n in atTop, ∀ z : T, dist (Q (σ n) z.val) (g z) < η := by
  obtain ⟨s,hs,he⟩ := costaMeridian_cutoff_hessian_holder D ha H O α hα hα1
  refine ⟨s,hs,?_⟩
  intro ε hε u hu hres x hx
  obtain ⟨r,δ,hr,hδ,C,hQ⟩ := he ε hε u hu hres x hx
  refine ⟨r,δ,hr,hδ,C,?_⟩
  intro a h ha' T φ f Q
  let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hb (n : ℕ) (z : CostaGTPlane) (hz : z ∈ T) : dist (Q n z) 0 ≤ C := by
    rw [dist_zero_right]
    exact (hQ (a n) (h n) (ha' n).1 (ha' n).2.1 (ha' n).2.2).1 z hz
  have hh (n : ℕ) : HolderOnWith C α (Q n) T :=
    (hQ (a n) (h n) (ha' n).1 (ha' n).2.1 (ha' n).2.2).2
  obtain ⟨g,σ,hσ,hlim⟩ := costaHolderOnCompact_subsequence T (isCompact_closedBall _ _)
    α C C hα 0 Q hb hh
  have hg (z : T) : Tendsto (fun n => Q (σ n) z.val) atTop (𝓝 (g z)) :=
    (BoundedContinuousFunction.lipschitz_eval_const z).continuous.tendsto g |>.comp hlim
  have hholder : HolderWith C α g := by
    have Hh := costaHolderOnWith_of_pointwise_limit (Set.univ : Set T) α C
      (fun n z => Q (σ n) z.val) g
      (by intro n z hz w hw; exact hh (σ n) z z.property w w.property)
      (by intro z hz; exact hg z)
    intro z w
    exact Hh z (by simp) w (by simp)
  refine ⟨g,hholder,σ,hσ,?_⟩
  intro η hη
  have hh' := hlim.eventually (Metric.ball_mem_nhds g hη)
  filter_upwards [hh'] with n hn z
  exact (BoundedContinuousFunction.dist_coe_le_dist z).trans_lt (Metric.mem_ball.mp hn)


theorem costaMeridian_directional_hessian_holder_compact_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x : costaPhysicalHoleInteriorLift ε, x.val ∈ costaRegularParameters →
        ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∃ C : ℝ≥0,
          ∀ v : ℂ, ‖v‖ = 1 →
            let T := closedBall ((0,-1/128) : CostaGTPlane) δ
            let φ := costaHeightFlatChart (costaHeightFlatOrigin x.val r) r
            let f := costaTimeReading H ε hε α u
            let V := r⁻¹ • equivRealProdCLM v
            let t := costaPositiveStep r
            let W := fun n => (t n)⁻¹ • ((fun z => (f ∘ φ) (z+t n • V)) - (f ∘ φ))
            ∃ G : T → (CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ),
              HolderWith C α G ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
                Tendsto (t ∘ σ) atTop (𝓝[≠] (0:ℝ)) ∧
                ∀ η > 0, ∀ᶠ n in atTop, ∀ z : T,
                  ‖fderiv ℝ (fderiv ℝ (W (σ n))) z.val - G z‖ < η := by
  obtain ⟨s,hs,he⟩ := costaMeridian_hessian_quotients_holder_compact_corrected D ha H O α hα hα1
  refine ⟨s,hs,?_⟩
  intro ε hε u hu hres x hx
  obtain ⟨r,δ,hr,hδ,C,hcomp⟩ := he ε hε u hu hres x hx
  refine ⟨r,δ,hr,hδ,C,?_⟩
  intro v hv T φ f V t W
  let a (n : ℕ) : ℂ := t n • v
  have hp := costaPositiveStep_properties r hr
  have ha' (n : ℕ) : ‖a n‖ ≤ r ∧ ‖a n‖ = |t n| ∧ t n ≠ 0 := by
    have hnorm : ‖a n‖ = |t n| := by simp [a,Real.norm_eq_abs,hv]
    exact ⟨by rw [hnorm,abs_of_pos (hp.1 n).1]; exact (hp.1 n).2,
      hnorm,ne_of_gt (hp.1 n).1⟩
  obtain ⟨g,hg,σ,hσ,hG⟩ := hcomp a t ha'
  have hcur : HolderWith C α (fun z => costaPlaneHessianCurry (g z)) := by
    have hh := costaPlaneHessianCurry_holder (Set.univ : Set T) α C g (hg.holderOnWith Set.univ)
    intro z w
    exact hh z (by simp) w (by simp)
  refine ⟨fun z => costaPlaneHessianCurry (g z),hcur,σ,hσ,hp.2.comp hσ.tendsto_atTop,?_⟩
  intro η hη
  filter_upwards [hG η hη] with n hn z
  have hw : W (σ n) = ((t (σ n))⁻¹ • ((fun y => f (y+a (σ n))) - f)) ∘ φ := by
    change ((t (σ n))⁻¹ • ((fun z => (f ∘ φ) (z+t (σ n) • V)) - (f ∘ φ))) = _
    rw [costaFlatChart_quotient]
    have hV : costaHeightFlatLinear r V = v := costaFlatChart_unit_direction r hr.ne' v
    rw [hV]
  rw [hw,← costaPlaneHessianCurry_iterated]
  apply (costaPlaneHessianCurry_dist _ _).trans_lt
  have heq : ((t (σ n))⁻¹ • ((fun y => f (y+a (σ n))) - f)) ∘ φ = (t (σ n))⁻¹ • (((fun y => f (y+a (σ n))) - f) ∘ φ) := by funext y; rfl
  rw [heq]
  simpa [dist_eq_norm] using hn z


theorem costaMeridian_directional_hessian_holder_corrected (D : CostaBackground)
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
          ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ≥0,
            HolderOnWith C α (fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ U) y V))
              (ball ((0,-1/128) : CostaGTPlane) ρ) := by
  obtain ⟨s,hs,he⟩ := costaMeridian_directional_hessian_holder_compact_corrected D ha H O α hα hα1
  refine ⟨s,hs,?_⟩
  intro ε hε u hu hres x hx
  obtain ⟨r,δ,hr,hδ,C,hcomp⟩ := he ε hε u hu hres x hx
  refine ⟨r,hr,?_⟩
  intro v hv φ U V
  obtain ⟨G,hholder,σ,hσ,ht,hG⟩ := hcomp v hv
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
  classical
  let S := ball z₀ ρ
  let Gext : CostaGTPlane → CostaGTPlane →L[ℝ] CostaGTPlane →L[ℝ] ℝ :=
    fun z => if hz : z ∈ closedBall z₀ ρ then G' ⟨z,hz⟩ else 0
  have hconv : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ S,
      ‖fderiv ℝ (fderiv ℝ ((t n)⁻¹ • ((fun y => U (y+t n • V)) - U))) z - Gext z‖ < η := by
    intro η hη
    filter_upwards [hG' η hη] with n hn z hz
    have hz' : z ∈ closedBall z₀ ρ := ball_subset_closedBall hz
    change ‖fderiv ℝ (fderiv ℝ ((t n)⁻¹ • ((fun y => U (y+t n • V)) - U))) z - Gext z‖ < η
    rw [show Gext z = G' ⟨z,hz'⟩ from dite_eq_left hz']
    exact hn ⟨z,hz'⟩
  have hd := costaUniformNormLimit_derivative U V S isOpen_ball t htn hreg Gext hconv
  refine ⟨ρ,hρ,C,?_⟩
  intro z hz y hy
  rw [(hd z hz).fderiv,(hd y hy).fderiv]
  have hz' : z ∈ closedBall z₀ ρ := ball_subset_closedBall hz
  have hy' : y ∈ closedBall z₀ ρ := ball_subset_closedBall hy
  change edist (Gext z) (Gext y) ≤ _
  rw [show Gext z = G' ⟨z,hz'⟩ from dite_eq_left hz',
    show Gext y = G' ⟨y,hy'⟩ from dite_eq_left hy']
  exact hholder ⟨z,closedBall_subset_closedBall hρδ.le hz'⟩
    ⟨y,closedBall_subset_closedBall hρδ.le hy'⟩


theorem costaMeridian_height_third_holder_chart_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x : costaPhysicalHoleInteriorLift ε, x.val ∈ costaRegularParameters →
        ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧ ∃ C : ℝ≥0,
          let φ := costaHeightFlatChart (costaHeightFlatOrigin x.val r) r
          let U := costaTimeReading H ε hε α u ∘ φ
          HolderOnWith C α (fderiv ℝ (fderiv ℝ (fderiv ℝ U)))
            (ball ((0,-1/128) : CostaGTPlane) ρ) := by
  obtain ⟨s1,hs1,hc3⟩ := costaMeridian_height_contDiffAt_three_corrected D ha H O α hα hα1
  obtain ⟨s2,hs2,hdir⟩ := costaMeridian_directional_hessian_holder_corrected D ha H O α hα hα1
  refine ⟨min s1 s2,lt_min hs1 hs2,?_⟩
  intro ε hε u hu hres x hx
  obtain ⟨r,hr,h⟩ := hdir ε hε u (hu.trans_le (min_le_right _ _)) hres x hx
  let z₀ : CostaGTPlane := (0,-1/128)
  let φ := costaHeightFlatChart (costaHeightFlatOrigin x.val r) r
  let U := costaTimeReading H ε hε α u ∘ φ
  obtain ⟨ρ1,hρ1,C1,h1⟩ := h (1:ℂ) (by simp)
  obtain ⟨ρ2,hρ2,C2,h2⟩ := h I (by simp)
  have hφ : ContDiff ℝ 3 φ := by unfold φ costaHeightFlatChart; fun_prop
  have hcenter : φ z₀ = x.val := (costaHeightFlatOrigin_center x.val r).2
  have hf := hc3 ε hε u (hu.trans_le (min_le_left _ _)) hres x hx
  have hU : ContDiffAt ℝ 3 U z₀ := by
    have hf' : ContDiffAt ℝ 3 (costaTimeReading H ε hε α u) (φ z₀) := by rw [hcenter]; exact hf
    exact hf'.comp z₀ hφ.contDiffAt
  obtain ⟨R,hR,hRsub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hU.eventually (by norm_num))
  let ρ := min ρ1 (min ρ2 R)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1' : ρ ≤ ρ1 := min_le_left _ _
  have hρ2' : ρ ≤ ρ2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρR : ρ ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  let C := max C1 C2
  have hC1 : C1 ≤ C := le_max_left _ _
  have hC2 : C2 ≤ C := le_max_right _ _
  have hH : ∀ z ∈ ball z₀ ρ, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ U)) z := by
    intro z hz
    have hU' : ContDiffAt ℝ 3 U z := hRsub (ball_subset_ball hρR hz)
    exact (((hU'.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hg1 : HolderOnWith C α (fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ U) y (r⁻¹ • (1,0))))
      (ball z₀ ρ) := by
    have hh := h1.mono (ball_subset_ball hρ1')
    intro z hz y hy
    exact (hh z hz y hy).trans (mul_le_mul_left (by exact_mod_cast hC1) _)
  have hg2 : HolderOnWith C α (fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ U) y (r⁻¹ • (0,1))))
      (ball z₀ ρ) := by
    have hh := h2.mono (ball_subset_ball hρ2')
    intro z hz y hy
    exact (hh z hz y hy).trans (mul_le_mul_left (by exact_mod_cast hC2) _)
  refine ⟨r,ρ,hr,hρ,Real.toNNReal (2*|r| *(C:ℝ)),?_⟩
  exact costaPlaneField_derivative_holder _ _ r hr.ne' α C hH hg1 hg2


theorem costaMeridian_height_third_holder_corrected (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (O : GilbargTrudinger1983FlatObliqueSchauderHolder)
    (α : ℝ≥0) (hα : 0 < α) (hα1 : (α:ℝ) < 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x : costaPhysicalHoleInteriorLift ε, x.val ∈ costaRegularParameters →
        ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ≥0,
          HolderOnWith C α (iteratedFDeriv ℝ 3 (costaTimeReading H ε hε α u))
            (ball x.val ρ) := by
  obtain ⟨s,hs,he⟩ := costaMeridian_height_third_holder_chart_corrected D ha H O α hα hα1
  refine ⟨s,hs,?_⟩
  intro ε hε u hu hres x hx
  obtain ⟨r,δ,hr,hδ,C,hholder⟩ := he ε hε u hu hres x hx
  let z₀ : CostaGTPlane := (0,-1/128)
  let p := costaHeightFlatOrigin x.val r
  let φ := costaHeightFlatChart p r
  let U := costaTimeReading H ε hε α u ∘ φ
  let e : CostaGTPlane ≃L[ℝ] ℂ := equivRealProdCLM.symm.trans
    { toFun := fun x => r • x
      invFun := fun x => r⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ hr.ne' x
      right_inv := fun x => smul_inv_smul₀ hr.ne' x
      map_add' := fun x y => smul_add r x y
      map_smul' := fun t x => smul_comm r t x
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let ψ : ℂ → CostaGTPlane := fun y => -e.symm p + e.symm y
  have hp (y : ℂ) : φ (ψ y) = y := by
    change p + e (-e.symm p + e.symm y) = y
    rw [map_add,map_neg,e.apply_symm_apply,e.apply_symm_apply]
    abel
  have hψ : Continuous ψ := by unfold ψ; fun_prop
  have hxψ : ψ x.val = z₀ := by
    have hc : φ z₀ = x.val := (costaHeightFlatOrigin_center x.val r).2
    have hinj : Function.Injective φ := by
      intro y z hyz
      have h : e y = e z := add_left_cancel hyz
      exact e.injective h
    apply hinj
    rw [hp,hc]
  have hpre : ψ ⁻¹' ball z₀ δ ∈ 𝓝 x.val :=
    hψ.continuousAt.eventually (by rw [hxψ]; exact ball_mem_nhds _ hδ)
  obtain ⟨ρ,hρ,hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hpre
  have ht := costaPlaneThirdIterated_holder U (ball z₀ δ) α C hholder
  obtain ⟨L,hL⟩ := costaIteratedFDeriv_affine_holder e.symm (-e.symm p) U 3 α C (ball z₀ δ) ht
  have heq : (fun y : ℂ => U (-e.symm p + e.symm y)) = costaTimeReading H ε hε α u := by
    funext y
    change costaTimeReading H ε hε α u (φ (ψ y)) = _
    rw [hp]
  rw [heq] at hL
  exact ⟨ρ,hρ,L,hL.mono hsub⟩


end SteklovLean.Costa

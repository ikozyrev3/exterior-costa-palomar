module

public import SteklovLean.Costa.FlowHeightFlatAssembly
public import SteklovLean.Costa.FlowHeightFlatHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Complex Filter Metric
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1500000

theorem costaMeridian_cutoff_source (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (H : HoffmanMeeks1985CostaEmbeddedness)
    (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ s > 0, ∀ ε (hε : 0 < ε) (u : CostaPhysicalHoleWeightedSource H ε hε α),
      ‖u‖ < s →
      (∀ x : costaCarrierRegularSet ε,
        costaWeightedHoleJacobiContinuousOperator H ε hε α u x.val +
          costaRegularCarrierResidual D H ε hε α u x = 0) →
      ∀ x : costaPhysicalHoleInteriorLift ε, x.val ∈ costaRegularParameters →
        ∃ r m c C W : ℝ, ∃ k : ℝ≥0,
          0 < r ∧ 0 < m ∧ 0 < c ∧ 0 < C ∧ 0 < W ∧ ∃ B Hc : ℝ≥0,
          ∀ a : ℂ, ∀ h : ℝ, ‖a‖ ≤ r → ‖a‖ = |h| → h ≠ 0 →
            let φ := costaHeightFlatChart (costaHeightFlatOrigin x.val r) r
            let f := costaTimeReading H ε hε α u
            let q := fun z => costaHeightCoefficients (costaArticleSectionKernel D) f (φ z+a)
            let w := (h⁻¹ • ((fun y => f (y+a)) - f)) ∘ φ
            let v := fun z => costaHeightCutoff z * w z
            let P := costaGTFlatOperator (fun y => (q y).1) (fun y => (q y).2.1)
              (fun y => (q y).2.2) 0 0 0
            (∀ z ∈ costaGTOuterHalfSquare, ContDiffAt ℝ 2 v z ∧ ‖v z‖ ≤ W ∧
              ‖q z‖ ≤ m ∧ ∀ ξ : CostaGTPlane,
                c*(ξ.1^2+ξ.2^2) ≤ (q z).1*ξ.1^2+2*(q z).2.1*ξ.1*ξ.2+(q z).2.2*ξ.2^2 ∧
                (q z).1*ξ.1^2+2*(q z).2.1*ξ.1*ξ.2+(q z).2.2*ξ.2^2 ≤ C*(ξ.1^2+ξ.2^2)) ∧
            HolderOnWith k α q costaGTOuterHalfSquare ∧
            (∀ z ∈ costaGTOuterHalfSquare, ‖P v z‖ ≤ B) ∧
            HolderOnWith Hc α (P v) costaGTOuterHalfSquare ∧
            (∀ t : ℝ, fderiv ℝ v (t,0) (0,1) + v (t,0) = 0) ∧
            v =ᶠ[𝓝 ((0,-1/128) : CostaGTPlane)] w ∧
            C2Holder α v costaGTOuterHalfSquare := by
  obtain ⟨s,hs,he⟩ := costaMeridian_flat_equation_data D ha H α hα
  refine ⟨s,hs,?_⟩
  intro ε hε u hu hres x hx
  obtain ⟨r,M,c,C,N,J,W,L,B,hr,hM,hc,hC,hN,hJ,hW,hL,hdata⟩ :=
    he ε hε u hu hres x hx
  let A := costaHeightFlatLinear r
  let m : ℝ := 1 + M + r^2*N + W + W*‖A‖
  let k : ℝ := 1 + (B:ℝ)*‖A‖ + r^2*J*‖A‖^(α:ℝ) +
    W*‖A‖ + L*‖A‖^(α:ℝ)*‖A‖
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  obtain ⟨P,Q,hcut⟩ := costaHeightCutoff_uniform_of_real_estimates
    m.toNNReal k.toNNReal α hα
  refine ⟨r,M,c,C,W,((B:ℝ)*‖A‖).toNNReal,hr,hM,hc,hC,hW,P,Q,?_⟩
  intro a h ha' hh hn φ f q w v Op
  let F := fun z => r^2 * costaHeightForcing (costaArticleSectionKernel D) f a h (φ z)
  have hd := hdata a h ha' hh hn
  have hm' : (m.toNNReal:ℝ) = m := Real.coe_toNNReal m hm
  have hk' : (k.toNNReal:ℝ) = k := Real.coe_toNNReal k hk
  have hnorm (z : CostaGTPlane) (hz : z ∈ costaGTOuterHalfSquare) : ‖z‖ ≤ 1 := by
    have hz0 : (0: CostaGTPlane) ∈ costaGTOuterHalfSquare := by
      constructor <;> constructor <;> norm_num [costaGTOuterHalfSquare]
    simpa using costaGTOuterHalfSquare_diameter z hz 0 hz0
  have hcut' := hcut q w F hd.1 (by
    intro z hz
    rw [hm']
    have h1 := (hd.2.1 z hz).1
    have h2 := hd.2.2.2.1 z hz
    have h3 := hd.2.2.2.2.2.1 z hz
    change |F z| ≤ r^2*N at h2
    change |w z| ≤ W ∧ ‖fderiv ℝ w z‖ ≤ W*‖A‖ at h3
    dsimp [m]
    have : 0 ≤ r^2*N := mul_nonneg (sq_nonneg _) hN.le
    have : 0 ≤ W*‖A‖ := mul_nonneg hW.le (norm_nonneg _)
    exact ⟨by linarith [hnorm z hz],by linarith,by linarith,by linarith,by linarith⟩)
    (by intro y hy z hz; rw [hk']; have hp := hd.2.2.1 y hy z hz
        apply hp.trans; apply mul_le_mul_of_nonneg_right _ dist_nonneg
        dsimp [k]
        have h1 : 0 ≤ (B:ℝ)*‖A‖ := mul_nonneg B.coe_nonneg (norm_nonneg _)
        have h2 : 0 ≤ r^2*J*‖A‖^(α:ℝ) := by positivity
        have h3 : 0 ≤ W*‖A‖ := by positivity
        have h4 : 0 ≤ L*‖A‖^(α:ℝ)*‖A‖ := by positivity
        linarith)
    (by intro y hy z hz; rw [hk']; have hp := hd.2.2.2.2.1 y hy z hz
        apply hp.trans; apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
        dsimp [k]
        have h1 : 0 ≤ (B:ℝ)*‖A‖ := mul_nonneg B.coe_nonneg (norm_nonneg _)
        have h2 : 0 ≤ r^2*J*‖A‖^(α:ℝ) := by positivity
        have h3 : 0 ≤ W*‖A‖ := by positivity
        have h4 : 0 ≤ L*‖A‖^(α:ℝ)*‖A‖ := by positivity
        linarith)
    (by intro y hy z hz; rw [hk']; have hp := hd.2.2.2.2.2.2.1 y hy z hz
        apply hp.trans; apply mul_le_mul_of_nonneg_right _ dist_nonneg
        dsimp [k]
        have h1 : 0 ≤ (B:ℝ)*‖A‖ := mul_nonneg B.coe_nonneg (norm_nonneg _)
        have h2 : 0 ≤ r^2*J*‖A‖^(α:ℝ) := by positivity
        have h3 : 0 ≤ W*‖A‖ := by positivity
        have h4 : 0 ≤ L*‖A‖^(α:ℝ)*‖A‖ := by positivity
        linarith)
    (by intro y hy z hz; rw [hk']; have hp := hd.2.2.2.2.2.2.2.1 y hy z hz
        apply hp.trans; apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg _)
        dsimp [k]
        have h1 : 0 ≤ (B:ℝ)*‖A‖ := mul_nonneg B.coe_nonneg (norm_nonneg _)
        have h2 : 0 ≤ r^2*J*‖A‖^(α:ℝ) := by positivity
        have h3 : 0 ≤ W*‖A‖ := by positivity
        have h4 : 0 ≤ L*‖A‖^(α:ℝ)*‖A‖ := by positivity
        linarith)
  refine ⟨?_,?_,hcut'.1,hcut'.2.1,hcut'.2.2,costaHeightCutoff_center w,
    C2Holder.cutoff (by exact_mod_cast hα) hd.2.2.2.2.2.2.2.2⟩
  · intro z hz
    have hχ : ‖costaHeightCutoff z‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact costaHeightVerticalBump.le_one
      · exact costaHeightVerticalBump.nonneg
    have hv := (hd.2.2.2.2.2.1 z hz).1
    change ‖w z‖ ≤ W at hv
    constructor
    · exact (costaHeightCutoff_smooth.contDiffAt.of_le (by simp)).mul (hd.1 z hz).1
    constructor
    · change ‖costaHeightCutoff z * w z‖ ≤ W
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hχ (norm_nonneg _)).trans (by simpa only [one_mul] using hv)
    · exact hd.2.1 z hz
  · apply costaGTOuterHalfSquare_lipschitz_holder α hα
    exact hd.2.2.1

end SteklovLean.Costa

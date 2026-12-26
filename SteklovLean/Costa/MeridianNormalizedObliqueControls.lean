module

public import SteklovLean.Costa.MeridianAssembledObliqueCompleteControls
public import SteklovLean.Costa.MeridianNormalizationReciprocal
public import SteklovLean.Costa.MeridianRobinNormalizationProfile
public import SteklovLean.Costa.MeridianSmoothProfileForcing
public import SteklovLean.Costa.ScaledProductOverRadius

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open CostaChallenge Set Metric Manifold Complex
open scoped NNReal ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

/-- After the true positive Robin normalization, the actual oblique vector has
uniform first-order controls on assembled charts with a fixed radius lower
bound. Its normal component remains uniformly positive. -/
theorem costaMeridian_assembledChart_normalized_oblique_controls
    (H : HoffmanMeeks1985CostaEmbeddedness) (D : CostaBackground)
    (ha : costaChallengeIsArticleBackground D) (α : ℝ≥0) (hα : 0 < α) (hα1 : α ≤ 1)
    (K : CostaGTFlatObliqueControls) (R : ℝ) (hR : 0 < R) :
    ∃ C > 0, ∃ δ > 0, ∀ ε (hε : 0 < ε), ε < δ → ∀ hr : ε < costaExteriorAtlasRadius H,
      letI := costaExteriorChartedSpace H ε hε hr
      letI := costaExteriorChartedSpace_isManifold H ε hε hr
      ∀ (u : CostaPhysicalHoleWeightedSource H ε hε α) (t₀ : ℝ)
        (W : CostaActualGTChartAssembly H ε hε α u t₀ K), R ≤ W.rho →
      ∃ hn : ε < costaBoundaryNormalRadius H,
      let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
      letI := costaPhysicalBoundaryChartedSpace H ε hε hat
      letI := costaPhysicalBoundary_isManifold H ε hε hat
      ∃ β₁ β₂ d₁ d₂ : ℝ → ℝ,
        (∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ β₁ x ∧ ContDiffAt ℝ ∞ β₂ x) ∧
        (∀ x ∈ costaGTBoundaryInterval, |β₁ x| ≤ C ∧ |β₂ x| ≤ C ∧ (1/24:ℝ) ≤ β₂ x) ∧
        HolderOnWith (Real.toNNReal C) α β₁ costaGTBoundaryInterval ∧
        HolderOnWith (Real.toNNReal C) α β₂ costaGTBoundaryInterval ∧
        (∀ x ∈ costaGTBoundaryInterval,
          HasDerivAt β₁ (d₁ x) x ∧ HasDerivAt β₂ (d₂ x) x ∧
          |d₁ x| ≤ W.rho*C ∧ |d₂ x| ≤ W.rho*C) ∧
        (∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
          |d₁ x-d₁ y| ≤ (C*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) ∧
          |d₂ x-d₂ y| ≤ (C*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ)) ∧
        (∀ (x : ℝ) (hx : x ∈ costaGTBoundaryInterval)
          (p : costaRegularExteriorSet ε) (hp : p.val ∈ frontier (costaPhysicalHoleDomain ε)),
          p.val = costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart (x,0)) →
          ∀ v : Plane, mvfderiv SurfaceModel (fun p : costaRegularExteriorSet ε => D.position p.val) p v =
            D.position p.val - (inner ℝ (D.normal p.val) (D.position p.val) / D.theta p.val) •
              D.field (D.position p.val) →
          let E := costaGTPhysicalArticleMap_fderivEquiv ε hε W.rho W.rho_pos W.rho_le
            W.gamma W.gamma_smooth t₀ W.chart W.speed_lower W.acceleration_bound (x,0) ⟨hx,by norm_num⟩
          let V : ℂ := mfderiv SurfaceModel 𝓘(ℝ, ℂ)
            (Subtype.val : costaRegularExteriorSet ε → CostaParameterTorus) p v
          let Θ := fun a : CostaGTPlane => D.theta (costaTorusProjection (costaGTPhysicalArticleMap W.gamma t₀ ε W.rho W.chart a))
          let β : CostaGTPlane := -(W.rho • E.symm V)
          let κ := W.rho - fderiv ℝ Θ (x,0) β / D.theta p.val
          κ⁻¹ • β = (β₁ x,β₂ x)) ∧
        ∀ Q : CostaGTFlatObliqueProblem K,
          Set.EqOn Q.beta1 β₁ costaGTBoundaryInterval → Set.EqOn Q.beta2 β₂ costaGTBoundaryInterval →
          CostaGTBoundaryVectorFirstOrderControls K Q (Real.toNNReal C) (Real.toNNReal C) := by
  obtain ⟨P,hP,a,ha',hprofile⟩ := costaMeridian_assembledChart_robin_normalization_profile H D ha α K
  obtain ⟨B,hB,L,A,hA,b,hb,hbase⟩ := costaMeridian_assembledChart_oblique_complete_controls H D ha α hα hα1 K
  obtain ⟨T,hT,c,hc,hfactor⟩ := costaMeridian_assembledChart_quadraticFactor_first_order P hP H α hα1 K
  obtain ⟨N,hN,d,hd,hinv⟩ := costaMeridian_assembledChart_quadraticFactor_inverse_first_order P hP H α hα1 K
  let M : ℝ := 1+B+A+N
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB_M : B ≤ M := by dsimp [M]; linarith [hA.le,hN.le]
  have hA_M : A ≤ M := by dsimp [M]; linarith [hB.le,hN.le]
  have hN_M : N ≤ M := by dsimp [M]; linarith [hA.le,hB.le]
  obtain ⟨C,hC,hproduct⟩ := costaGTBoundary_scaledProduct_over_radius_first_order α hα1 R M hR hM
  let δ := min a (min b (min c d))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨C,hC,δ,hδ,?_⟩
  intro ε hε he hr
  letI := costaExteriorChartedSpace H ε hε hr
  letI := costaExteriorChartedSpace_isManifold H ε hε hr
  intro u t₀ W hRρ
  have hs : ε < a ∧ ε < b ∧ ε < c ∧ ε < d := by simpa [δ,lt_min_iff] using he
  obtain ⟨hn,b₁,b₂,db₁,db₂,hbsmooth,hbound,hbh₁,hbh₂,hder,hderH,hidentity,hcontrols⟩ :=
    hbase ε hε hs.2.1 hr u t₀ W
  let hat := hn.trans_le (costaBoundaryNormalRadius_le H)
  letI := costaPhysicalBoundaryChartedSpace H ε hε hat
  letI := costaPhysicalBoundary_isManifold H ε hε hat
  let f : ℝ → ℝ := fun x => 1+ε^2*P (ε,Real.pi⁻¹ • W.gamma (W.chart.parameterChart.symm (W.rho*x)))
  obtain ⟨df,hf,hfH⟩ := hfactor ε hε hs.2.2.1 u t₀ W
  obtain ⟨dg,hg,hgH⟩ := hinv ε hε hs.2.2.2 u t₀ W
  let g : ℝ → ℝ := fun x => (f x)⁻¹
  have hρ : 0 < W.rho := W.rho_pos
  have hρone : W.rho ≤ 1 := W.rho_le.trans (by norm_num)
  have hfields (b db : ℝ → ℝ)
      (hb : ∀ x ∈ costaGTBoundaryInterval, |b x| ≤ B ∧ HasDerivAt b (db x) x ∧ |db x| ≤ W.rho*A) :
      ∀ x ∈ costaGTBoundaryInterval,
        HasDerivAt g (dg x) x ∧ HasDerivAt b (db x) x ∧
        |g x| ≤ M ∧ |b x| ≤ M ∧ |dg x| ≤ W.rho*M ∧ |db x| ≤ W.rho*M := by
    intro x hx
    obtain ⟨hgd,hgb,hgdb⟩ := hg x hx
    obtain ⟨hbb,hbd,hbdb⟩ := hb x hx
    exact ⟨hgd,hbd,hgb.trans hN_M,hbb.trans hB_M,
      hgdb.trans (mul_le_mul_of_nonneg_left hN_M hρ.le),
      hbdb.trans (mul_le_mul_of_nonneg_left hA_M hρ.le)⟩
  have hb1 : ∀ x ∈ costaGTBoundaryInterval, |b₁ x| ≤ B ∧ HasDerivAt b₁ (db₁ x) x ∧ |db₁ x| ≤ W.rho*A := by
    intro x hx
    exact ⟨by simpa [Real.norm_eq_abs] using (hbound x hx).1,(hder x hx).1,(hder x hx).2.2.1⟩
  have hb2 : ∀ x ∈ costaGTBoundaryInterval, |b₂ x| ≤ B ∧ HasDerivAt b₂ (db₂ x) x ∧ |db₂ x| ≤ W.rho*A := by
    intro x hx
    exact ⟨by simpa [Real.norm_eq_abs] using (hbound x hx).2.1,(hder x hx).2.1,(hder x hx).2.2.2⟩
  have hfieldsH (db : ℝ → ℝ)
      (hb : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        |db x-db y| ≤ (A*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ)) :
      ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        |dg x-dg y| ≤ (M*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) ∧
        |db x-db y| ≤ (M*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) := by
    intro x hx y hy
    have hpos : 0 ≤ W.rho*W.rho^(α:ℝ)*|x-y|^(α:ℝ) := by positivity
    exact ⟨(hgH x hx y hy).trans (by nlinarith [mul_le_mul_of_nonneg_right hN_M hpos]),
      (hb x hx y hy).trans (by nlinarith [mul_le_mul_of_nonneg_right hA_M hpos])⟩
  obtain ⟨hp1,hp1H⟩ := hproduct W.rho hρ hRρ hρone g b₁ dg db₁ (hfields b₁ db₁ hb1)
    (hfieldsH db₁ (fun x hx y hy => (hderH x hx y hy).1))
  obtain ⟨hp2,hp2H⟩ := hproduct W.rho hρ hRρ hρone g b₂ dg db₂ (hfields b₂ db₂ hb2)
    (hfieldsH db₂ (fun x hx y hy => (hderH x hx y hy).2))
  let β₁ : ℝ → ℝ := fun x => W.rho⁻¹*(g x*b₁ x)
  let β₂ : ℝ → ℝ := fun x => W.rho⁻¹*(g x*b₂ x)
  let d₁ : ℝ → ℝ := fun x => W.rho⁻¹*(dg x*b₁ x+g x*db₁ x)
  let d₂ : ℝ → ℝ := fun x => W.rho⁻¹*(dg x*b₂ x+g x*db₂ x)
  have hder' : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt β₁ (d₁ x) x ∧ HasDerivAt β₂ (d₂ x) x ∧ |d₁ x| ≤ W.rho*C ∧ |d₂ x| ≤ W.rho*C := by
    intro x hx
    exact ⟨(hp1 x hx).1,(hp2 x hx).1,(hp1 x hx).2.2,(hp2 x hx).2.2⟩
  have hderH' : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |d₁ x-d₁ y| ≤ (C*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |d₂ x-d₂ y| ≤ (C*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) := fun x hx y hy =>
        ⟨hp1H x hx y hy,hp2H x hx y hy⟩
  have hfholder1 := costaGTBoundary_scaled_value_holder_of_derivative α hα1 W.rho C hρ hρone hC.le β₁ d₁
    (fun x hx => ⟨(hder' x hx).1,(hder' x hx).2.2.1⟩)
  have hfholder2 := costaGTBoundary_scaled_value_holder_of_derivative α hα1 W.rho C hρ hρone hC.le β₂ d₂
    (fun x hx => ⟨(hder' x hx).2.1,(hder' x hx).2.2.2⟩)
  have hpow : W.rho^(α:ℝ) ≤ 1 := Real.rpow_le_one hρ.le hρone (NNReal.coe_nonneg α)
  have hvalH (i : ℝ → ℝ) (hi : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |i x-i y| ≤ (C*W.rho^(α:ℝ))*|x-y|^(α:ℝ)) :
      HolderOnWith (Real.toNNReal C) α i costaGTBoundaryInterval := by
    apply costaHolderOnWith_of_dist_bound
    intro x hx y hy
    have hdist : 0 ≤ |x-y|^(α:ℝ) := by positivity
    have hb := hi x hx y hy
    have hc := mul_le_mul_of_nonneg_left hpow hC.le
    simpa [Real.dist_eq] using hb.trans (by nlinarith [mul_le_mul_of_nonneg_right hc hdist])
  have hβsmooth : ∀ x ∈ costaGTBoundaryInterval, ContDiffAt ℝ ∞ β₁ x ∧ ContDiffAt ℝ ∞ β₂ x := by
    intro x hx
    have hfne : f x ≠ 0 := by linarith [(hf x hx).1]
    have hgs : ContDiffAt ℝ ∞ g x :=
      costaMeridian_assembledChart_quadraticFactor_inverse_smooth P hP H α K ε hε u t₀ W x hx hfne
    exact ⟨contDiffAt_const.mul (hgs.mul (hbsmooth x hx).1),
      contDiffAt_const.mul (hgs.mul (hbsmooth x hx).2)⟩
  refine ⟨hn,β₁,β₂,d₁,d₂,hβsmooth,?_,hvalH β₁ hfholder1,hvalH β₂ hfholder2,hder',hderH',?_,?_⟩
  · intro x hx
    have hflo : 0 < f x := by linarith [(hf x hx).1]
    have hginv : (2/3:ℝ) ≤ g x := by
      change (2/3:ℝ) ≤ (f x)⁻¹
      have hh := (inv_le_inv₀ (by norm_num : (0:ℝ) < 3/2) hflo).2 (hf x hx).2.1
      simpa using hh
    have hinvρ : (1:ℝ) ≤ W.rho⁻¹ := (one_le_inv₀ hρ).2 hρone
    have hbase : (1/16:ℝ) ≤ b₂ x := (hbound x hx).2.2
    have hh := mul_le_mul hginv hbase (by norm_num : (0:ℝ) ≤ 1/16) (by linarith : 0 ≤ g x)
    have hgpos : 0 ≤ g x*b₂ x := by positivity
    have hi := mul_le_mul_of_nonneg_right hinvρ hgpos
    refine ⟨(hp1 x hx).2.1,(hp2 x hx).2.1,?_⟩
    change (1/24:ℝ) ≤ W.rho⁻¹*(g x*b₂ x)
    nlinarith
  · intro x hx p hp hpoint v hv E V Θ β κ
    have hi := hidentity x hx p hp hpoint v hv
    change β = (b₁ x,b₂ x) at hi
    have hn := hprofile ε hε hs.1 hr u t₀ W x hx p hp hpoint v hv
    change κ = W.rho*f x at hn
    rw [hn,hi]
    change (W.rho*f x)⁻¹ • (b₁ x,b₂ x) = (W.rho⁻¹*(g x*b₁ x),W.rho⁻¹*(g x*b₂ x))
    ext <;> simp [g,mul_inv_rev,smul_eq_mul] <;> ring
  · intro Q heq₁ heq₂
    have hscaled : W.rho*W.rho^(α:ℝ) ≤ 1 := by
      have hh := mul_le_mul hρone hpow (Real.rpow_nonneg hρ.le _) (by norm_num : (0:ℝ) ≤ 1)
      nlinarith
    have hduniform : ∀ x ∈ costaGTBoundaryInterval,
        HasDerivAt β₁ (d₁ x) x ∧ HasDerivAt β₂ (d₂ x) x ∧ |d₁ x| ≤ C ∧ |d₂ x| ≤ C := by
      intro x hx
      obtain ⟨h1,h2,hb1,hb2⟩ := hder' x hx
      have hc : W.rho*C ≤ C := by nlinarith
      exact ⟨h1,h2,hb1.trans hc,hb2.trans hc⟩
    have hHuniform : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
        |d₁ x-d₁ y| ≤ C*|x-y|^(K.alpha:ℝ) ∧ |d₂ x-d₂ y| ≤ C*|x-y|^(K.alpha:ℝ) := by
      intro x hx y hy
      have hh := hderH' x hx y hy
      have hdist : 0 ≤ |x-y|^(α:ℝ) := by positivity
      have hb : (C*W.rho*W.rho^(α:ℝ))*|x-y|^(α:ℝ) ≤ C*|x-y|^(α:ℝ) := by
        have ht := mul_le_mul_of_nonneg_left hscaled hC.le
        nlinarith [mul_le_mul_of_nonneg_right ht hdist]
      rw [W.alpha_eq]
      exact ⟨hh.1.trans hb,hh.2.trans hb⟩
    exact costaGTBoundaryVectorFirstOrderControls_of_components K Q C hC.le β₁ β₂ d₁ d₂ heq₁ heq₂ hduniform hHuniform

end SteklovLean.Costa

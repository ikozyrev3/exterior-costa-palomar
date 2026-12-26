module

public import SteklovLean.Costa.IndexAmbientVariation
public import SteklovLean.Costa.IndexImageAssembly

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set Filter MeasureTheory Manifold
open scoped Topology ContDiff
local notation "E" => CostaChallenge.Space
local notation "Q" => costaRegularTorusOpen
local notation "J" => 𝓘(ℝ, ℂ)

/-- Normalize the coefficient vector by rescaling time along the same ray. -/
theorem costaIndex_ray_negative {n : ℕ} (A : (Fin n → ℝ) → ℝ)
    (h : ∀ b ∈ Metric.sphere (0 : Fin n → ℝ) 1,
      deriv (deriv (fun t : ℝ => A (t • b))) 0 < 0)
    (a : Fin n → ℝ) (ha : a ≠ 0) :
    deriv (deriv (fun t : ℝ => A (t • a))) 0 < 0 := by
  have hp := norm_pos_iff.mpr ha
  let b := ‖a‖⁻¹ • a
  have hb : b ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    simp [b,norm_smul,inv_mul_cancel₀ hp.ne']
  let f (s : ℝ) := A (s • b)
  have he : (fun t : ℝ => A (t • a)) = fun t => f (‖a‖ * t) := by
    funext t
    unfold f b
    rw [smul_smul,show ‖a‖ * t * ‖a‖⁻¹ = t by field_simp]
  have hd : deriv (fun t => f (‖a‖ * t)) = fun t => ‖a‖ * deriv f (‖a‖ * t) := by
    funext t
    rw [deriv_comp_mul_left]
    rfl
  rw [he,hd,deriv_const_mul_field,deriv_comp_mul_left,mul_zero,smul_eq_mul]
  exact mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg hp (h b hb))

variable (D : CostaChallenge.CostaBackground)
  (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ)
local notation "F" => costaArticleBackgroundCoverMap D u ε
local notation "N" => costaArticleBackgroundUnitNormal D u ε
local notation "T" => costaArticleBackgroundTangentCross D u ε
local notation "X" => (fun q : Q => D.deform (u ε) (Subtype.val q))
local notation "B" => (fun x : E => ε⁻¹ • x)

theorem costaIndex_deformed_negative_of_fields
    (hε : 0 < ε) (S : Set Q) (hS : IsCompact S)
    (L : List (CostaIndexSignedPatch S)) (hl : costaIndexIntegratesCompact S L)
    (hc : ContinuousOn X S) (hi : InjOn X S)
    (hf : ∀ a ∈ L, ∀ z ∈ a.K, ContDiffAt ℝ 2 F z)
    (ht : ∀ a ∈ L, ∀ z ∈ a.K, T z ≠ 0)
    (hm : ∀ a ∈ L, ∀ z ∈ a.K, costaIndexArticleMinimalAt D u ε z)
    {n : ℕ} (v : Fin n → Q → ℝ) (hv : ∀ i, ContMDiff J 𝓘(ℝ, ℝ) 1 (v i))
    (hgap : ∀ b ∈ Metric.sphere (0 : Fin n → ℝ) 1,
      (L.map (costaIndexSignedEnergy D u ε (fun q => ∑ i, b i * v i q))).sum < 0)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold CostaChallenge.SurfaceModel ∞ M] (Y : CostaChallenge.SurfaceImmersion M)
    (hy : CostaChallenge.IsProperlyEmbeddedExteriorFBMS Y)
    (hr : B '' (X '' S) ⊆ range Y.toFun)
    (V : Fin n → E → E) (hs : ∀ i, ContDiff ℝ ∞ (V i))
    (hvc : ∀ i, HasCompactSupport (V i))
    (hsp : ∀ i x, x ∈ CostaChallenge.UnitSphere → V i x = 0)
    (hfix : ∀ i p, Y.toFun p ∉ B '' (X '' S) → V i (Y.toFun p) = 0)
    (he : ∀ i, ∀ a ∈ L, ∀ z ∈ a.K, ∀ᶠ y in 𝓝 z,
      V i (B (F y)) = v i ((chartAt ℂ a.p).symm y) • N y) :
    CostaChallenge.HasNegativeAreaSpace Y n := by
  let K := B '' (X '' S)
  have hk : IsCompact K := (hS.image_of_continuousOn hc).image (by fun_prop)
  have hp := hy.ambient_isClosedEmbedding.isProperMap.isCompact_preimage hk
  apply CostaChallenge.hasNegativeAreaSpace_of_fields Y (Y.toFun ⁻¹' K) hp V hvc hs hsp hfix
  rw [image_preimage_eq_of_subset hr]
  let A (b : Fin n → ℝ) := ((Measure.euclideanHausdorffMeasure 2)
    ((fun x : E => x + ∑ i, b i • V i x) '' K)).toReal
  apply costaIndex_ray_negative A
  intro b hb
  let w (q : Q) := ∑ i, b i * v i q
  let W (x : E) := ∑ i, b i • V i x
  have hw : ContMDiff J 𝓘(ℝ, ℝ) 1 w :=
    ContMDiff.sum (fun i _ => contMDiff_const.mul (hv i))
  have hd : ContDiff ℝ 1 W :=
    ContDiff.sum (fun i _ => ((hs i).of_le (by norm_num)).const_smul (b i))
  have hcs : HasCompactSupport W := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion (fun i => (hvc i).isCompact))
    intro x hx
    by_contra hn
    have hz (i : Fin n) : V i x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hn (mem_iUnion.mpr ⟨i,h⟩))
    apply hx
    simp [W,hz]
  have htr : ∀ a ∈ L, ∀ z ∈ a.K, ∀ᶠ y in 𝓝 z,
      W (B (F y)) = w ((chartAt ℂ a.p).symm y) • N y := by
    intro a ha z hz
    filter_upwards [Filter.eventually_all.mpr (fun i => he i a ha z hz)] with y h
    simp only [W,h,smul_smul,Finset.sum_smul,w]
  have hh := costaIndex_scaled_compact_image_hessian D u ε hε S L hl hc hi hf ht hm
    w hw W hcs hd htr
  have eq : (fun t : ℝ => A (t • b)) = fun t : ℝ =>
      (Measure.euclideanHausdorffMeasure 2).real ((fun x => x + t • W x) '' K) := by
    funext t
    simp only [A,W,Measure.real,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]
  rw [eq]
  exact hh.trans_lt (hgap b hb)

theorem costaIndex_article_continuous_of_patches
    (S : Set Q) (L : List (CostaIndexSignedPatch S)) (hl : costaIndexIntegratesCompact S L)
    (hf : ∀ a ∈ L, ∀ z ∈ a.K, ContDiffAt ℝ 2 F z) : ContinuousOn X S := by
  intro q hq
  obtain ⟨a,ha,z,hz,rfl⟩ := hl.cover hq
  let e := chartAt ℂ a.p
  have ht : z ∈ e.target := a.target hz
  have hs := e.map_target ht
  have he : F ∘ e =ᶠ[𝓝 (e.symm z)] X := by
    filter_upwards [e.open_source.mem_nhds hs] with y hy
    have h := costa_source_chart_inverse_projection a.p (e.map_source hy)
    change ((e.symm (e y) : Q) : CostaParameterTorus) = _ at h
    rw [e.left_inv hy] at h
    simp only [costaArticleBackgroundCoverMap,Function.comp_apply,costaChallenge_projection,h]
  have hc : ContinuousAt F (e (e.symm z)) := by
    rw [e.right_inv ht]
    exact (hf a ha z hz).continuousAt
  exact ((hc.comp (e.continuousAt hs)).congr he).continuousWithinAt


end SteklovLean.Costa

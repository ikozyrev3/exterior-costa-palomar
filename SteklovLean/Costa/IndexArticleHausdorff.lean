module

public import SteklovLean.Costa.IndexAreaMeasure
public import SteklovLean.Costa.IndexArticleIntegral
public import SteklovLean.Costa.IndexCostaAreaBounds
public import SteklovLean.Costa.IndexSmallField

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal
local notation "E" => CostaChallenge.Space

theorem costaIndex_normDet_cross (L : ℂ →L[ℝ] E) :
    (L.toLinearMap.normDet : ℝ) = ‖costaIndexCross (L 1) (L Complex.I)‖ := by
  have h := indexNormDet_gram L Complex.orthonormalBasisOneI
  simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h, ← indexMetricDet, costaIndexCross_gramDet, Real.sqrt_sq (norm_nonneg _)]

theorem costaIndex_compact_image_area (K : Set ℂ) (hk : IsCompact K)
    (F : ℂ → E) (hf : ∀ z ∈ K, ContDiffAt ℝ 1 F z) (hi : InjOn F K)
    (ht : ∀ z ∈ K, costaIndexCross (fderiv ℝ F z 1) (fderiv ℝ F z Complex.I) ≠ 0) :
    ((Measure.euclideanHausdorffMeasure 2) (F '' K)).toReal =
      ∫ z in K, ‖costaIndexCross (fderiv ℝ F z 1) (fderiv ℝ F z Complex.I)‖ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let j (z : ℂ) := ‖costaIndexCross (fderiv ℝ F z 1) (fderiv ℝ F z Complex.I)‖
  have hc : ContinuousOn (fderiv ℝ F) K := fun z hz =>
    ((hf z hz).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hj : ContinuousOn j K :=
    (continuous_costaIndexCross.comp_continuousOn
      ((hc.clm_apply continuousOn_const).prodMk (hc.clm_apply continuousOn_const))).norm
  have he : MeasurableEmbedding (fun z : K => F z) :=
    (show ContinuousOn F K from fun z hz =>
      (hf z hz).continuousAt.continuousWithinAt).domRestrict.measurableEmbedding
        (fun x y h => Subtype.ext (hi x.property y.property h))
  have hmin (x : K) : ∃ m : ℝ≥0, 0 < m ∧ ∀ v : ℂ, (m : ℝ) * ‖v‖ ≤ ‖fderiv ℝ F x v‖ := by
    have hp : ((fderiv ℝ F x).toLinearMap.normDet : ℝ) ≠ 0 := by
      rw [costaIndex_normDet_cross]
      exact norm_ne_zero_iff.mpr (ht x x.property)
    obtain ⟨C,hC,ha⟩ := (fderiv ℝ F x).toLinearMap.exists_antilipschitzWith
      (((fderiv ℝ F x).toLinearMap.normDet_ne_zero_tfae.out 1 2).mp (by exact_mod_cast hp))
    refine ⟨C⁻¹, inv_pos.mpr hC, fun v => ?_⟩
    have hh := ha.le_mul_dist v 0
    simp only [dist_zero_right, map_zero] at hh
    rw [NNReal.coe_inv]
    exact (inv_mul_le_iff₀ (show 0 < (C : ℝ) from hC)).mpr hh
  have h := indexAreaMeasure_of_measurable_embedding K hk.measurableSet F hf he
    (fun x => j x) hj.domRestrict (fun x => norm_pos_iff.mpr (ht x x.property))
    (fun x => costaIndex_normDet_cross _) hmin
  have hv : Measure.euclideanHausdorffMeasure 2 = (volume : Measure ℂ) := by
    rw [← Complex.finrank_real_complex]
    exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rw [hv] at h
  have hh := congrArg (fun μ : Measure K => μ univ) h
  rw [he.comap_apply, image_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_subtype_comap hk.measurableSet (fun z => ENNReal.ofReal (j z))] at hh
  rw [show range (fun z : K => F z) = F '' K by ext y; simp [Set.mem_image]] at hh
  rw [hh]
  exact (integral_eq_lintegral_of_nonneg_ae (f := j)
    (Eventually.of_forall fun _ => norm_nonneg _) (hj.aestronglyMeasurable hk.measurableSet)).symm

variable (D : CostaChallenge.CostaBackground)
  (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ)
local notation "F" => costaArticleBackgroundCoverMap D u ε
local notation "N" => costaArticleBackgroundUnitNormal D u ε
local notation "T" => costaArticleBackgroundTangentCross D u ε

/-- The ambient field must agree with the normal speed on a neighborhood
of each patch point, including points on the edge of the compact set. -/
theorem costaIndex_article_image_hessian
    (K : Set ℂ) (hk : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ 2 F z) (hi : InjOn F K)
    (ht : ∀ z ∈ K, T z ≠ 0) (hm : ∀ z ∈ K, costaIndexArticleMinimalAt D u ε z)
    (v : ℂ → ℝ) (hv : ∀ z ∈ K, ContDiffAt ℝ 1 v z)
    (W : E → E) (C : ℝ≥0) (hw : LipschitzWith C W) (hd : ContDiff ℝ 1 W)
    (he : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, W (F y) = v y • N y) :
    costaIndexTwiceAtZero (fun t : ℝ => ((Measure.euclideanHausdorffMeasure 2)
      ((fun x => x + t • W x) '' (F '' K))).toReal) ∧
    deriv (deriv (fun t : ℝ => ((Measure.euclideanHausdorffMeasure 2)
      ((fun x => x + t • W x) '' (F '' K))).toReal)) 0 =
      ∫ z in K, costaDirichletDensity (costaArticleBackgroundCurvatureCoefficients D u ε z)
        (fderiv ℝ v z 1) (fderiv ℝ v z Complex.I) -
      costaArticleBackgroundAreaWeightedCurvatureDensity D u ε z * v z ^ 2 := by
  obtain ⟨hreg,hess⟩ := costaIndex_article_integrated_hessian D u ε K hk hf ht hm v hv
  suffices eq : (fun t : ℝ => ((Measure.euclideanHausdorffMeasure 2)
      ((fun x => x + t • W x) '' (F '' K))).toReal) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => ∫ z in K,
        let G := fderiv ℝ (indexNormalPatch F N v t) z
        ‖costaIndexCross (G 1) (G Complex.I)‖) from
    ⟨hreg.congr eq.symm, eq.deriv.deriv_eq.trans hess⟩
  have hs : ∀ᶠ t : ℝ in 𝓝 0, |t| * C < 1 :=
    (continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (by simp)
  filter_upwards [hs] with t ht'
  let P (x : E) := x + t • W x
  have hp : ContDiff ℝ 1 P := contDiff_id.add (hd.const_smul t)
  have hpf (z) (hz : z ∈ K) : ContDiffAt ℝ 1 (P ∘ F) z :=
    hp.contDiffAt.comp z ((hf z hz).of_le (by norm_num))
  have hin : InjOn (P ∘ F) K := (indexField_injective W C hw t ht').injOn.comp hi
    (mapsTo_univ _ _)
  have hreg (z) (hz : z ∈ K) :
      costaIndexCross (fderiv ℝ (P ∘ F) z 1) (fderiv ℝ (P ∘ F) z Complex.I) ≠ 0 := by
    have hf' : Function.Injective (fderiv ℝ F z) := by
      apply ((fderiv ℝ F z).toLinearMap.normDet_ne_zero_tfae.out 1 5).mp
      have h : ((fderiv ℝ F z).toLinearMap.normDet : ℝ) ≠ 0 := by
        rw [costaIndex_normDet_cross]
        exact norm_ne_zero_iff.mpr (ht z hz)
      exact_mod_cast h
    have hinj : Function.Injective (fderiv ℝ (P ∘ F) z) := by
      rw [fderiv_comp z (hp.differentiable (by norm_num) _)
        ((hf z hz).differentiableAt (by norm_num))]
      exact (indexField_deriv_injective W C hw (hd.differentiable (by norm_num)) t ht' _).comp hf'
    apply norm_ne_zero_iff.mp
    rw [← costaIndex_normDet_cross]
    exact_mod_cast ((fderiv ℝ (P ∘ F) z).toLinearMap.normDet_ne_zero_tfae.out 1 5).mpr hinj
  rw [image_image]
  refine (costaIndex_compact_image_area K hk (P ∘ F) hpf hin hreg).trans ?_
  apply setIntegral_congr_fun hk.measurableSet
  intro z hz
  have eq : P ∘ F =ᶠ[𝓝 z] indexNormalPatch F N v t := by
    filter_upwards [he z hz] with y hy
    simp [P,hy,indexNormalPatch,smul_smul]
  dsimp only
  rw [eq.fderiv_eq]

end SteklovLean.Costa

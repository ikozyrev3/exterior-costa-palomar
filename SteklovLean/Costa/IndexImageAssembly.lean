module

public import SteklovLean.Costa.IndexArticleHausdorff
public import SteklovLean.Costa.IndexCompactAssembly
public import SteklovLean.Costa.IndexScaleArea

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Set MeasureTheory Manifold
open scoped Topology NNReal ENNReal
local notation "E" => CostaChallenge.Space
local notation "Q" => costaRegularTorusOpen
local notation "H" => Measure.euclideanHausdorffMeasure 2

theorem costaIndex_compact_area_finite (K : Set ℂ) (hk : IsCompact K)
    (F : ℂ → E) (hf : ∀ z ∈ K, ContDiffAt ℝ 1 F z) :
    H (F '' K) < ⊤ := by
  have hl : LocallyLipschitzOn K F := by
    intro z hz
    obtain ⟨C,U,hU,hC⟩ := (hf z hz).exists_lipschitzOnWith
    exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,hC⟩
  obtain ⟨C,hC⟩ := hl.exists_lipschitzOnWith_of_compact hk
  have h : H (F '' K) ≤ (C : ℝ≥0∞) ^ (2:ℝ) * H K := by
    simp only [Measure.euclideanHausdorffMeasure_def,Measure.smul_apply,ENNReal.smul_def,
      smul_eq_mul,Nat.cast_ofNat]
    rw [mul_left_comm ((C : ℝ≥0∞) ^ (2:ℝ))]
    gcongr
    exact hC.hausdorffMeasure_image_le (by norm_num)
  have hv : H = (volume : Measure ℂ) := by
    rw [← Complex.finrank_real_complex]
    exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rw [hv, ENNReal.rpow_two] at h
  exact h.trans_lt (ENNReal.mul_lt_top (by finiteness) hk.measure_lt_top)

theorem costaIndexTwiceAtZero.sum {ι : Type*} (L : List ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ L, costaIndexTwiceAtZero (f i)) :
    costaIndexTwiceAtZero (fun t => (L.map fun i => f i t).sum) ∧
    deriv (deriv (fun t => (L.map fun i => f i t).sum)) 0 =
      (L.map fun i => deriv (deriv (f i)) 0).sum := by
  induction L with
  | nil => simp [costaIndexTwiceAtZero]
  | cons i l ih =>
    obtain ⟨ha,hb⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hi := h i (by simp)
    let g (t : ℝ) := (l.map fun j => f j t).sum
    change costaIndexTwiceAtZero g at ha
    have he : deriv (fun t => f i t + g t) =ᶠ[𝓝 (0:ℝ)] deriv (f i) + deriv g := by
      filter_upwards [hi.1,ha.1] with t ht hu
      exact deriv_fun_add ht hu
    simp only [List.map_cons,List.sum_cons]
    refine ⟨⟨?_,he.differentiableAt_iff.mpr (hi.2.add ha.2)⟩,?_⟩
    · filter_upwards [hi.1,ha.1] with t ht hu
      exact ht.add hu
    · exact he.deriv_eq.trans ((deriv_add hi.2 ha.2).trans (congrArg (_ + ·) hb))

variable (D : CostaChallenge.CostaBackground)
  (u : ℝ → CostaChallenge.CostaSquareTorus → ℝ) (ε : ℝ)
local notation "F" => costaArticleBackgroundCoverMap D u ε
local notation "N" => costaArticleBackgroundUnitNormal D u ε
local notation "T" => costaArticleBackgroundTangentCross D u ε
local notation "X" => (fun q : Q => D.deform (u ε) (Subtype.val q))

theorem costaIndex_compact_image_hessian
    (S : Set Q) (L : List (CostaIndexSignedPatch S)) (hl : costaIndexIntegratesCompact S L)
    (hc : ContinuousOn X S) (hi : InjOn X S)
    (hf : ∀ a ∈ L, ∀ z ∈ a.K, ContDiffAt ℝ 2 F z)
    (ht : ∀ a ∈ L, ∀ z ∈ a.K, T z ≠ 0)
    (hm : ∀ a ∈ L, ∀ z ∈ a.K, costaIndexArticleMinimalAt D u ε z)
    (v : Q → ℝ) (hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 v)
    (W : E → E) (C : ℝ≥0) (hw : LipschitzWith C W) (hd : ContDiff ℝ 1 W)
    (he : ∀ a ∈ L, ∀ z ∈ a.K, ∀ᶠ y in 𝓝 z,
      W (F y) = v ((chartAt ℂ a.p).symm y) • N y) :
    deriv (deriv (fun t : ℝ => (H).real ((fun x => x + t • W x) '' (X '' S)))) 0 =
      (L.map (costaIndexSignedEnergy D u ε v)).sum := by
  classical
  let P (t : ℝ) (x : E) := x + t • W x
  let A (a : CostaIndexSignedPatch S) (t : ℝ) := (H).real (P t '' (F '' a.K))
  have hx (a : CostaIndexSignedPatch S) (z) (hz : z ∈ a.K) :
      X ((chartAt ℂ a.p).symm z) = F z := by
    unfold costaArticleBackgroundCoverMap
    simp only [Function.comp_apply,costaChallenge_projection,
      costa_source_chart_inverse_projection a.p (a.target hz)]
  have him (a : CostaIndexSignedPatch S) :
      X '' ((chartAt ℂ a.p).symm '' a.K) = F '' a.K := by
    rw [image_image]
    exact Set.EqOn.image_eq (hx a)
  have hloc (a) (ha : a ∈ L) : costaIndexTwiceAtZero (fun t => a.sign * A a t) ∧
      deriv (deriv (fun t => a.sign * A a t)) 0 = costaIndexSignedEnergy D u ε v a := by
    have hin : InjOn F a.K := by
      intro z hz w hwm eq
      apply (chartAt ℂ a.p).symm.injOn (a.target hz) (a.target hwm)
      apply hi (a.inside ⟨z,hz,rfl⟩) (a.inside ⟨w,hwm,rfl⟩)
      rwa [hx a z hz,hx a w hwm]
    have hcv : ContDiffOn ℝ 1 (v ∘ (chartAt ℂ a.p).symm) (chartAt ℂ a.p).target :=
      contMDiffOn_iff_contDiffOn.mp (hv.comp_contMDiffOn
        ((contMDiffOn_costa_source_chart_symm a.p).of_le (by norm_num)))
    obtain ⟨hr,hh⟩ := costaIndex_article_image_hessian D u ε a.K a.compact
      (hf a ha) hin (ht a ha) (hm a ha) _ (fun z hz =>
        hcv.contDiffAt ((chartAt ℂ a.p).open_target.mem_nhds (a.target hz))) W C hw hd (he a ha)
    change costaIndexTwiceAtZero (A a) at hr
    rw [deriv_const_mul_field',deriv_const_mul_field]
    refine ⟨⟨hr.1.mono fun _ h => h.const_mul _,?_⟩,congrArg (a.sign * ·) hh⟩
    rw [deriv_const_mul_field']
    exact hr.2.const_mul _
  have hs : ∀ᶠ t : ℝ in 𝓝 0, |t| * C < 1 :=
    (continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const (by simp)
  have eq : (fun t => (H).real (P t '' (X '' S))) =ᶠ[𝓝 (0:ℝ)]
      fun t => (L.map fun a => a.sign * A a t).sum := by
    filter_upwards [hs] with t ht'
    have hp : ContDiff ℝ 1 (P t) := contDiff_id.add (hd.const_smul t)
    have hfin : H ((P t ∘ X) '' S) < ⊤ := by
      have sub : (P t ∘ X) '' S ⊆ ⋃ a ∈ L, (P t ∘ F) '' a.K := by
        rintro _ ⟨q,hq,rfl⟩
        obtain ⟨a,ha,z,hz,rfl⟩ := hl.cover hq
        exact mem_iUnion₂.mpr ⟨a,ha,z,hz,by simp [hx a z hz]⟩
      apply (measure_mono sub).trans_lt
      exact measure_biUnion_lt_top L.finite_toSet fun a ha =>
        costaIndex_compact_area_finite a.K a.compact _ fun z hz =>
          hp.contDiffAt.comp z ((hf a ha z hz).of_le (by norm_num))
    have h := hl.image H (P t ∘ X) (hp.continuous.comp_continuousOn hc)
      ((indexField_injective W C hw t ht').injOn.comp hi (mapsTo_univ _ _)) hfin.ne
    simp only [Set.image_comp,him] at h
    exact h
  refine eq.deriv.deriv_eq.trans ?_
  refine (costaIndexTwiceAtZero.sum L (fun a t => a.sign * A a t)
    (fun a ha => (hloc a ha).1)).2.trans ?_
  exact congrArg List.sum (List.map_congr_left fun a ha => (hloc a ha).2)

theorem costaIndex_scaled_compact_image_hessian (hε : 0 < ε)
    (S : Set Q) (L : List (CostaIndexSignedPatch S)) (hl : costaIndexIntegratesCompact S L)
    (hc : ContinuousOn X S) (hi : InjOn X S)
    (hf : ∀ a ∈ L, ∀ z ∈ a.K, ContDiffAt ℝ 2 F z)
    (ht : ∀ a ∈ L, ∀ z ∈ a.K, T z ≠ 0)
    (hm : ∀ a ∈ L, ∀ z ∈ a.K, costaIndexArticleMinimalAt D u ε z)
    (v : Q → ℝ) (hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 v)
    (W : E → E) (hw : HasCompactSupport W) (hd : ContDiff ℝ 1 W)
    (he : ∀ a ∈ L, ∀ z ∈ a.K, ∀ᶠ y in 𝓝 z,
      W (ε⁻¹ • F y) = v ((chartAt ℂ a.p).symm y) • N y) :
    deriv (deriv (fun t : ℝ => (H).real ((fun x => x + t • W x) '' ((fun x => ε⁻¹ • x) '' (X '' S))))) 0 =
      (L.map (costaIndexSignedEnergy D u ε v)).sum := by
  let V : E → E := fun x => W (ε⁻¹ • x)
  have hvd : ContDiff ℝ 1 V := hd.comp (by fun_prop)
  have hvc : HasCompactSupport V :=
    hw.comp_homeomorph (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne'))
  obtain ⟨C,hC⟩ := hvd.lipschitzWith_of_hasCompactSupport hvc (by norm_num)
  unfold Measure.real
  simp_rw [costaIndex_scaled_area ε hε W]
  exact (index_scaled_hessian ε hε.ne' (fun s : ℝ =>
    (H).real ((fun x => x + s • V x) '' (X '' S)))).trans
      (costaIndex_compact_image_hessian D u ε S L hl hc hi hf ht hm v hv V C hC hvd he)

end SteklovLean.Costa

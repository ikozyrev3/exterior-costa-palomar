module

public import SteklovLean.Costa.UniformInteriorChart

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Metric Filter Set Topology
open scoped NNReal ContDiff
set_option maxHeartbeats 1600000

variable {ι F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {x : ℂ} {α : ℝ≥0} {f : ι → ℂ → F} {g : ι → ℂ → G} {n : ℕ}

/-- Uniform bounds for a family near a fixed interior point. -/
def CostaLocalBound (l : Filter ι) (x : ℂ) (α : ℝ≥0) (f : ι → ℂ → F) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ M : ℝ≥0, ∀ᶠ i in l, CostaHolderBound α M (f i) U

omit [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem CostaLocalBound.prod (hf : CostaLocalBound l x α f) (hg : CostaLocalBound l x α g) :
    CostaLocalBound l x α (fun i z => (f i z,g i z)) := by
  obtain ⟨U,hU,M,hM⟩ := hf
  obtain ⟨V,hV,N,hN⟩ := hg
  refine ⟨_,inter_mem hU hV,max M N,?_⟩
  filter_upwards [hM,hN] with i hi hj
  have h := hi.mono (inter_subset_left (t := V)) (le_max_left M N)
  have k := hj.mono (inter_subset_right (s := U)) (le_max_right M N)
  refine ⟨fun z hz => ?_,fun a ha b hb => ?_⟩
  · rw [Prod.norm_def]
    exact max_le (h.1 z hz) (k.1 z hz)
  · rw [Prod.edist_eq]
    exact max_le (h.2 a ha b hb) (k.2 a ha b hb)

omit [NormedSpace ℝ F] in
theorem CostaLocalBound.congr (hf : CostaLocalBound l x α f) {f' : ι → ℂ → F}
    (he : ∀ᶠ p in l ×ˢ 𝓝 x, f p.1 p.2 = f' p.1 p.2) : CostaLocalBound l x α f' := by
  obtain ⟨U,hU,M,hM⟩ := hf
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp he
  refine ⟨_,inter_mem hU hB,M,?_⟩
  filter_upwards [hM,hA] with i hi ha
  exact (hi.mono inter_subset_left le_rfl).congr fun y hy =>
    hAB (show (i,y) ∈ A ×ˢ B from ⟨ha,hy.2⟩)

theorem CostaLocalBound.comp (hf : CostaLocalBound l x α f) (K : F → G)
    {S : Set F} (hs : IsCompact S) (hk : ∀ z ∈ S, ContDiffAt ℝ ∞ K z)
    (hm : ∀ᶠ p in l ×ˢ 𝓝 x, f p.1 p.2 ∈ S) :
    CostaLocalBound l x α (fun i => K ∘ f i) := by
  have hl : LocallyLipschitzOn S K := by
    intro z hz
    obtain ⟨L,T,hT,h⟩ := ((hk z hz).of_le (show 1 ≤ ∞ by simp)).exists_lipschitzOnWith
    exact ⟨L,T,mem_nhdsWithin_of_mem_nhds hT,h⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hs
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn (f := K)
    (fun z hz => (hk z hz).continuousAt.continuousWithinAt)
  obtain ⟨U,hU,M,hM⟩ := hf
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp hm
  refine ⟨_,inter_mem hU hB,max C.toNNReal (L*M),?_⟩
  filter_upwards [hM,hA] with i hi ha
  have h : MapsTo (f i) (U ∩ B) S := fun y hy =>
    hAB (show (i,y) ∈ A ×ˢ B from ⟨ha,hy.2⟩)
  have hh : HolderOnWith (L*M) α (K ∘ f i) (U ∩ B) := by
    simpa using hL.holderOnWith.comp (hi.2.mono inter_subset_left) h
  exact ⟨fun y hy => (hC _ (h hy)).trans ((Real.le_coe_toNNReal _).trans
    (by exact_mod_cast le_max_left C.toNNReal (L*M))),hh.mono_const (le_max_right _ _)⟩

/-- Recursive form of a local uniform bound through order n. -/
def CostaUniformJet (l : Filter ι) (x : ℂ) (α : ℝ≥0) :
    ℕ → {V : Type} → [NormedAddCommGroup V] → [NormedSpace ℝ V] → (ι → ℂ → V) → Prop
  | 0, _, _, _, u => CostaLocalBound l x α u
  | k+1, _, _, _, u => CostaLocalBound l x α u ∧
      CostaUniformJet l x α k (fun i => fderiv ℝ (u i))

theorem costaEventually_germ {P : ι → ℂ → Prop} (h : ∀ᶠ p in l ×ˢ 𝓝 x, P p.1 p.2) :
    ∀ᶠ p in l ×ˢ 𝓝 x, ∀ᶠ y in 𝓝 p.2, P p.1 y := by
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp h
  filter_upwards [prod_mem_prod hA (eventually_mem_set.mpr hB).eventually_nhds] with p hp
  exact hp.2.mono fun y hy => hAB (show (p.1,y) ∈ A ×ˢ B from ⟨hp.1,hy⟩)

def CostaFamilySmooth (l : Filter ι) (x : ℂ) (f : ι → ℂ → F) : Prop :=
  ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ ∞ (f p.1) p.2

theorem CostaFamilySmooth.deriv (h : CostaFamilySmooth l x f) :
    CostaFamilySmooth l x (fun i => fderiv ℝ (f i)) :=
  Filter.Eventually.mono h fun _ hi => hi.fderiv_right (by simp)

theorem CostaFamilySmooth.prod (h : CostaFamilySmooth l x f) (k : CostaFamilySmooth l x g) :
    CostaFamilySmooth l x (fun i z => (f i z,g i z)) :=
  (Filter.Eventually.and h k).mono fun _ hi => hi.1.prodMk hi.2

namespace CostaUniformJet

theorem value (h : CostaUniformJet l x α n f) : CostaLocalBound l x α f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem deriv (h : CostaUniformJet l x α (n+1) f) :
    CostaUniformJet l x α n (fun i => fderiv ℝ (f i)) := h.2

theorem lower (h : CostaUniformJet l x α (n+1) f) : CostaUniformJet l x α n f := by
  induction n generalizing F with
  | zero => exact h.value
  | succ n ih => exact ⟨h.value,ih h.deriv⟩

theorem congr (h : CostaUniformJet l x α n f) {f' : ι → ℂ → F}
    (he : ∀ᶠ p in l ×ˢ 𝓝 x, f p.1 p.2 = f' p.1 p.2) : CostaUniformJet l x α n f' := by
  induction n generalizing F with
  | zero => exact h.value.congr he
  | succ n ih =>
    refine ⟨h.value.congr he,ih h.deriv ?_⟩
    exact (costaEventually_germ (P := fun i z => f i z = f' i z) he).mono fun _ hi =>
      Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hi

theorem post (h : CostaUniformJet l x α n f) (hs : CostaFamilySmooth l x f)
    (A : F →L[ℝ] G) : CostaUniformJet l x α n (fun i => A ∘ f i) := by
  induction n generalizing F G with
  | zero =>
    obtain ⟨U,hU,M,hM⟩ := h.value
    exact ⟨U,hU,_,hM.mono fun _ hi => hi.post A⟩
  | succ n ih =>
    obtain ⟨U,hU,M,hM⟩ := h.value
    refine ⟨⟨U,hU,_,hM.mono fun _ hi => hi.post A⟩,
      (ih h.deriv hs.deriv (ContinuousLinearMap.compL ℝ ℂ F G A)).congr ?_⟩
    filter_upwards [hs] with p hp
    exact (A.hasFDerivAt.comp p.2 (hp.differentiableAt (by simp)).hasFDerivAt).fderiv.symm

theorem prod (h : CostaUniformJet l x α n f) (k : CostaUniformJet l x α n g)
    (hs : CostaFamilySmooth l x f) (ks : CostaFamilySmooth l x g) :
    CostaUniformJet l x α n (fun i z => (f i z,g i z)) := by
  induction n generalizing F G with
  | zero => exact h.value.prod k.value
  | succ n ih =>
    let A : ((ℂ →L[ℝ] F) × (ℂ →L[ℝ] G)) →L[ℝ] ℂ →L[ℝ] F × G :=
      (ContinuousLinearMap.prodL ℝ).toContinuousLinearMap
    refine ⟨h.value.prod k.value,((ih h.deriv k.deriv hs.deriv ks.deriv).post
      (hs.deriv.prod ks.deriv) A).congr ?_⟩
    filter_upwards [hs,ks] with p hp hq
    exact ((hp.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hq.differentiableAt (by simp)).hasFDerivAt).fderiv.symm

theorem comp [FiniteDimensional ℝ F] (h : CostaUniformJet l x α n f)
    (hs : CostaFamilySmooth l x f) (K : F → G)
    {S : Set F} (hc : IsCompact S) (hk : ∀ z ∈ S, ContDiffAt ℝ ∞ K z)
    (hm : ∀ᶠ p in l ×ˢ 𝓝 x, f p.1 p.2 ∈ S) :
    CostaUniformJet l x α n (fun i => K ∘ f i) := by
  induction n generalizing F G with
  | zero => exact h.value.comp K hc hk hm
  | succ n ih =>
    let B := fun p : F × (ℂ →L[ℝ] F) => (fderiv ℝ K p.1).comp p.2
    obtain ⟨U,hU,M,hM⟩ := h.deriv.value
    have hb (p : F × (ℂ →L[ℝ] F)) (hp : p ∈ S ×ˢ closedBall 0 (M:ℝ)) :
        ContDiffAt ℝ ∞ B p :=
      (((hk _ hp.1).fderiv_right (m := ∞) (by simp)).comp p contDiffAt_fst).clm_comp contDiffAt_snd
    have ht : ∀ᶠ p in l ×ˢ 𝓝 x,
        (f p.1 p.2, fderiv ℝ (f p.1) p.2) ∈ S ×ˢ closedBall 0 (M:ℝ) := by
      filter_upwards [hm,prod_mem_prod hM hU] with p hp hq
      exact ⟨hp,mem_closedBall_zero_iff.mpr (hq.1.1 p.2 hq.2)⟩
    refine ⟨h.value.comp K hc hk hm, (ih (h.lower.prod h.deriv hs hs.deriv) (hs.prod hs.deriv)
      B (hc.prod (isCompact_closedBall _ _)) hb ht).congr ?_⟩
    filter_upwards [hs,hm] with p hp hq
    exact (fderiv_comp p.2 ((hk _ hq).differentiableAt (by simp))
      (hp.differentiableAt (by simp))).symm

theorem globalComp [FiniteDimensional ℝ F] (h : CostaUniformJet l x α n f)
    (hs : CostaFamilySmooth l x f) (K : F → G) (hk : ContDiff ℝ ∞ K) :
    CostaUniformJet l x α n (fun i => K ∘ f i) := by
  obtain ⟨U,hU,M,hM⟩ := h.value
  apply h.comp hs K (isCompact_closedBall 0 (M:ℝ)) (fun _ _ => hk.contDiffAt)
  filter_upwards [prod_mem_prod hM hU] with p hp
  exact mem_closedBall_zero_iff.mpr (hp.1.1 p.2 hp.2)

theorem iterated (h : CostaUniformJet l x α n f) :
    CostaLocalBound l x α (fun i => iteratedFDeriv ℝ n (f i)) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨U,hU,M,hM⟩ := h.value
    simp only [iteratedFDeriv_zero_eq_comp]
    exact ⟨U,hU,_,hM.mono fun _ hi =>
      hi.post (continuousMultilinearCurryFin0 ℝ ℂ F).symm.toContinuousLinearEquiv.toContinuousLinearMap⟩
  | succ n ih =>
    obtain ⟨U,hU,M,hM⟩ := ih h.deriv
    have he (i : ι) : iteratedFDeriv ℝ (n+1) (f i) =
        (continuousMultilinearCurryRightEquiv' ℝ n ℂ F).symm ∘ iteratedFDeriv ℝ n (fderiv ℝ (f i)) :=
      funext fun _ => iteratedFDeriv_succ_eq_comp_right
    simp only [he]
    exact ⟨U,hU,_,hM.mono fun _ hi =>
      hi.post (continuousMultilinearCurryRightEquiv' ℝ n ℂ F).symm.toContinuousLinearEquiv.toContinuousLinearMap⟩

end CostaUniformJet
end SteklovLean.Costa

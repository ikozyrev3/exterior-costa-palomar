module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Filter Topology Set
open scoped ContDiff
set_option maxHeartbeats 1200000

variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter ι} {x : ι → E} {y : E} {n : ℕ}

/-- Jets at moving base points, with eventual smoothness at those points. -/
def CostaMovingJet (l : Filter ι) (x : ι → E) (y : E) (n : ℕ)
    (f : ι → E → F) (g : E → F) : Prop :=
  ContDiffAt ℝ ∞ g y ∧ (∀ᶠ i in l, ContDiffAt ℝ ∞ (f i) (x i)) ∧
    ∀ k ≤ n, Tendsto (fun i => iteratedFDeriv ℝ k (f i) (x i)) l (𝓝 (iteratedFDeriv ℝ k g y))

namespace CostaMovingJet
variable {f : ι → E → F} {g : E → F}

theorem value (h : CostaMovingJet l x y n f g) :
    Tendsto (fun i => f i (x i)) l (𝓝 (g y)) := by
  have ht := (continuousMultilinearCurryFin0 ℝ E F).continuous.continuousAt.tendsto.comp
    (h.2.2 0 (Nat.zero_le _))
  simpa [Function.comp_def,iteratedFDeriv_zero_eq_comp] using ht

theorem mono (h : CostaMovingJet l x y n f g) {m : ℕ} (hm : m ≤ n) :
    CostaMovingJet l x y m f g := ⟨h.1,h.2.1,fun k hk => h.2.2 k (hk.trans hm)⟩

theorem deriv (h : CostaMovingJet l x y (n+1) f g) :
    CostaMovingJet l x y n (fun i => fderiv ℝ (f i)) (fderiv ℝ g) := by
  refine ⟨h.1.fderiv_right (by simp),h.2.1.mono (fun i hi => hi.fderiv_right (by simp)),?_⟩
  intro k hk
  have ht := (continuousMultilinearCurryRightEquiv' ℝ k E F).continuous.continuousAt.tendsto.comp
    (h.2.2 (k+1) (Nat.succ_le_succ hk))
  simpa only [Function.comp_def,iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply] using ht

theorem prod {f' : ι → E → G} {g' : E → G} (h : CostaMovingJet l x y n f g)
    (h' : CostaMovingJet l x y n f' g') :
    CostaMovingJet l x y n (fun i z => (f i z,f' i z)) (fun z => (g z,g' z)) := by
  refine ⟨h.1.prodMk h'.1,(h.2.1.and h'.2.1).mono (fun i hi => hi.1.prodMk hi.2),?_⟩
  intro k hk
  rw [iteratedFDeriv_prodMk h.1 h'.1 (by simp)]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.2.1,h'.2.1,Metric.tendsto_nhds.mp (h.2.2 k hk) ε hε,
    Metric.tendsto_nhds.mp (h'.2.2 k hk) ε hε] with i hi hi' ha hb
  rw [iteratedFDeriv_prodMk hi hi' (by simp),dist_eq_norm]
  rw [dist_eq_norm] at ha hb
  exact (ContinuousMultilinearMap.opNorm_prod _ _).trans_lt (max_lt ha hb)

theorem comp (h : CostaMovingJet l x y n f g) (K : F → G)
    (hK : ContDiffAt ℝ ∞ K (g y))
    (hKi : ∀ᶠ i in l, ContDiffAt ℝ ∞ K (f i (x i))) :
    CostaMovingJet l x y n (fun i => K ∘ f i) (K ∘ g) := by
  induction n generalizing F G with
  | zero =>
    refine ⟨hK.comp _ h.1,(h.2.1.and hKi).mono (fun i hi => hi.2.comp _ hi.1),?_⟩
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.continuous.continuousAt.tendsto.comp
      (hK.continuousAt.tendsto.comp h.value)
  | succ n ih =>
    refine ⟨hK.comp _ h.1,(h.2.1.and hKi).mono (fun i hi => hi.2.comp _ hi.1),?_⟩
    intro k hk
    cases k with
    | zero => exact (ih (h.mono (Nat.le_succ n)) K hK hKi).2.2 _ (Nat.zero_le _)
    | succ k =>
      let B := fun p : F × (E →L[ℝ] F) => (fderiv ℝ K p.1).comp p.2
      have hb (p : F × (E →L[ℝ] F)) (hp : ContDiffAt ℝ ∞ K p.1) :
          ContDiffAt ℝ ∞ B p :=
        ((hp.fderiv_right (m := ∞) (by simp)).comp p contDiffAt_fst).clm_comp contDiffAt_snd
      have he (u : E → F) (z : E) (hu : ContDiffAt ℝ ∞ u z) (hz : ContDiffAt ℝ ∞ K (u z)) :
          iteratedFDeriv ℝ (k+1) (K ∘ u) z =
          (continuousMultilinearCurryRightEquiv' ℝ k E G).symm
            (iteratedFDeriv ℝ k (B ∘ (fun t => (u t,fderiv ℝ u t))) z) := by
        have hh : fderiv ℝ (K ∘ u) =ᶠ[𝓝 z] B ∘ (fun t => (u t,fderiv ℝ u t)) := by
          filter_upwards [(hu.of_le (show 1 ≤ ∞ by simp)).eventually (by simp),
            hu.continuousAt.eventually ((hz.of_le (show 1 ≤ ∞ by simp)).eventually (by simp))]
            with t ht ht'
          exact fderiv_comp t (ht'.differentiableAt one_ne_zero) (ht.differentiableAt one_ne_zero)
        rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
          (hh.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
      have hB := ih ((h.mono (Nat.le_succ n)).prod h.deriv) B (hb _ hK)
        (hKi.mono fun i hi => hb _ hi)
      rw [he g y h.1 hK]
      exact ((continuousMultilinearCurryRightEquiv' ℝ k E G).symm.continuous.continuousAt.tendsto.comp
        (hB.2.2 k (Nat.le_of_succ_le_succ hk))).congr' ((h.2.1.and hKi).mono fun i hi =>
          (he _ _ hi.1 hi.2).symm)

theorem succ (hg : ContDiffAt ℝ ∞ g y)
    (hf : ∀ᶠ i in l, ContDiffAt ℝ ∞ (f i) (x i))
    (hv : Tendsto (fun i => f i (x i)) l (𝓝 (g y)))
    (hd : CostaMovingJet l x y n (fun i => fderiv ℝ (f i)) (fderiv ℝ g)) :
    CostaMovingJet l x y (n+1) f g := by
  refine ⟨hg,hf,?_⟩
  intro k hk
  cases k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.tendsto.comp hv
  | succ k =>
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    exact (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.continuous.continuousAt.tendsto.comp
      (hd.2.2 k (Nat.le_of_succ_le_succ hk))

theorem fixed (hx : Tendsto x l (𝓝 y)) (hg : ContDiffAt ℝ ∞ g y)
    (hi : ∀ᶠ i in l, ContDiffAt ℝ ∞ g (x i)) :
    CostaMovingJet l x y n (fun _ => g) g :=
  ⟨hg,hi,fun _ _ => (hg.continuousAt_iteratedFDeriv (by simp)).tendsto.comp hx⟩

theorem compact {K : Set E} (hK : IsCompact K)
    (h : ∀ z ∈ K, CostaMovingJet (l ×ˢ 𝓝 z) Prod.snd z n (fun p => f p.1) g)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in l, (∀ z ∈ K, ContDiffAt ℝ ∞ (f i) z) ∧
      ∀ z ∈ K, ‖iteratedFDeriv ℝ n (f i) z - iteratedFDeriv ℝ n g z‖ < δ := by
  let U : Set (ι × E) := {p | ContDiffAt ℝ ∞ (f p.1) p.2 ∧
    ‖iteratedFDeriv ℝ n (f p.1) p.2 - iteratedFDeriv ℝ n g p.2‖ < δ}
  have hm : U ∈ l ×ˢ 𝓝ˢ K := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro z hz
    have H := h z hz
    have ht := ((H.2.2 n le_rfl).sub
      ((H.1.continuousAt_iteratedFDeriv (k := n) (by simp)).tendsto.comp tendsto_snd)).norm
    exact H.2.1.and (ht.eventually (gt_mem_nhds (by simpa using hδ)))
  obtain ⟨A,hA,B,hB,hs⟩ := mem_prod_iff.mp hm
  exact eventually_of_mem hA fun i hi =>
    ⟨fun z hz => (hs (show (i,z) ∈ A ×ˢ B from ⟨hi,subset_of_mem_nhdsSet hB hz⟩)).1,
     fun z hz => (hs (show (i,z) ∈ A ×ˢ B from ⟨hi,subset_of_mem_nhdsSet hB hz⟩)).2⟩

end CostaMovingJet
end SteklovLean.Costa

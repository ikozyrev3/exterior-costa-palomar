module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import SteklovLean.Costa.CompactDerivativeGraph

@[expose] public section

/-! Full Holder first jets on a closed interval, with actual interior
scalar derivatives and a closed derivative compatibility graph. -/
noncomputable section
namespace SteklovLean.Costa
open Filter Set
open scoped Topology NNReal

section Interval
variable (a b : ℝ) (hab : a ≤ b)

def intervalScalarDerivativeGraph :
    Submodule ℝ (C(Icc a b, ℝ) × C(Icc a b, ℝ)) where
  carrier := {p | ∀ x ∈ Ioo a b, HasDerivAt
    (fun t => p.1 (projIcc a b hab t)) (p.2 (projIcc a b hab x)) x}
  zero_mem' := by intro x _; exact hasDerivAt_const x 0
  add_mem' := by intro p q hp hq x hx; exact (hp x hx).add (hq x hx)
  smul_mem' := by intro c p hp x hx; exact (hp x hx).const_smul c

lemma intervalScalarDerivativeGraph_isClosed :
    IsClosed (intervalScalarDerivativeGraph a b hab :
      Set (C(Icc a b, ℝ) × C(Icc a b, ℝ))) := by
  apply isSeqClosed_iff_isClosed.mp
  intro p q hp hq x hx
  have hD : Tendsto (fun n => (p n).2) atTop (𝓝 q.2) :=
    continuous_snd.tendsto q |>.comp hq
  have hu : Tendsto (fun n => (p n).1) atTop (𝓝 q.1) :=
    continuous_fst.tendsto q |>.comp hq
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
    (compactMap_tendstoUniformly_lift hD (projIcc a b hab)).tendstoUniformlyOn
    (Eventually.of_forall hp)
    (fun t _ => ((ContinuousMap.evalCLM (R := ℝ) (projIcc a b hab t)).continuous.tendsto q.1).comp hu)
    hx


lemma intervalScalarDerivativeGraph_derivative_unique (hlt : a < b)
    (f g h : C(Icc a b, ℝ))
    (hg : (f, g) ∈ intervalScalarDerivativeGraph a b hab)
    (hh : (f, h) ∈ intervalScalarDerivativeGraph a b hab) : g = h := by
  have he : Ioo a b ⊆ {x | g (projIcc a b hab x) = h (projIcc a b hab x)} := by
    intro x hx
    exact (hg x hx).unique (hh x hx)
  have hc : IsClosed {x | g (projIcc a b hab x) = h (projIcc a b hab x)} :=
    isClosed_eq (g.continuous.comp continuous_projIcc) (h.continuous.comp continuous_projIcc)
  have hcl := closure_minimal he hc
  apply ContinuousMap.ext
  intro x
  have hx : (x : ℝ) ∈ closure (Ioo a b) := by
    rw [closure_Ioo hlt.ne]
    exact x.property
  have heq : g (projIcc a b hab x) = h (projIcc a b hab x) := hcl hx
  simpa only [projIcc_of_mem hab x.property] using heq

abbrev IntervalHolderFirstJet (α : ℝ≥0) :=
  C(Icc a b, ℝ) × CompactHolderSpace (X := Icc a b) (F := ℝ) α

def intervalHolderFirstJetReading (α : ℝ≥0) :
    IntervalHolderFirstJet a b α →L[ℝ] (C(Icc a b, ℝ) × C(Icc a b, ℝ)) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((compactHolderToContinuous α).comp (ContinuousLinearMap.snd ℝ _ _))

def intervalHolderC1Graph (α : ℝ≥0) :
    Submodule ℝ (IntervalHolderFirstJet a b α) :=
  (intervalScalarDerivativeGraph a b hab).comap (intervalHolderFirstJetReading a b α).toLinearMap

lemma intervalHolderC1Graph_isClosed (α : ℝ≥0) :
    IsClosed (intervalHolderC1Graph a b hab α : Set (IntervalHolderFirstJet a b α)) :=
  (intervalScalarDerivativeGraph_isClosed a b hab).preimage
    (intervalHolderFirstJetReading a b α).continuous

instance intervalHolderC1Graph_complete (α : ℝ≥0) :
    CompleteSpace (intervalHolderC1Graph a b hab α) :=
  (intervalHolderC1Graph_isClosed a b hab α).completeSpace_coe

def intervalHolderC1ToContinuous (α : ℝ≥0) :
    intervalHolderC1Graph a b hab α →L[ℝ] C(Icc a b, ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (intervalHolderC1Graph a b hab α).subtypeL

def intervalHolderC1Derivative (α : ℝ≥0) :
    intervalHolderC1Graph a b hab α →L[ℝ] CompactHolderSpace (X := Icc a b) (F := ℝ) α :=
  (ContinuousLinearMap.snd ℝ _ _).comp (intervalHolderC1Graph a b hab α).subtypeL

lemma intervalHolderC1_hasDerivAt (α : ℝ≥0) (u : intervalHolderC1Graph a b hab α)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun t => intervalHolderC1ToContinuous a b hab α u (projIcc a b hab t))
      (compactHolderToContinuous α (intervalHolderC1Derivative a b hab α u)
        (projIcc a b hab x)) x :=
  u.property x hx

lemma intervalHolderC1_value_norm_le (α : ℝ≥0) (u : intervalHolderC1Graph a b hab α) :
    ‖intervalHolderC1ToContinuous a b hab α u‖ ≤ ‖u‖ := by
  change ‖u.val.1‖ ≤ ‖u.val‖
  rw [Prod.norm_def]
  exact le_max_left _ _

lemma intervalHolderC1_derivative_norm_le (α : ℝ≥0) (u : intervalHolderC1Graph a b hab α) :
    ‖intervalHolderC1Derivative a b hab α u‖ ≤ ‖u‖ := by
  change ‖u.val.2‖ ≤ ‖u.val‖
  rw [Prod.norm_def]
  exact le_max_right _ _

lemma intervalHolderC1ToContinuous_injective (hlt : a < b) (α : ℝ≥0) :
    Function.Injective (intervalHolderC1ToContinuous a b hab α) := by
  intro u v huv
  have hf : u.val.1 = v.val.1 := huv
  have hdu := u.property
  have hdv := v.property
  change (u.val.1, compactHolderToContinuous α u.val.2) ∈ intervalScalarDerivativeGraph a b hab at hdu
  change (v.val.1, compactHolderToContinuous α v.val.2) ∈ intervalScalarDerivativeGraph a b hab at hdv
  rw [← hf] at hdv
  have he := intervalScalarDerivativeGraph_derivative_unique a b hab hlt u.val.1
    (compactHolderToContinuous α u.val.2) (compactHolderToContinuous α v.val.2) hdu hdv
  apply Subtype.ext
  exact Prod.ext hf (compactHolderToContinuous_injective α he)

def intervalHolderC1OfHasDerivAt (α : ℝ≥0) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b))
    (D : CompactHolderSpace (X := Icc a b) (F := ℝ) α)
    (hD : ∀ (x : ℝ) (hx : x ∈ Ioo a b), HasDerivAt f
      (compactHolderToContinuous α D ⟨x, le_of_lt hx.1, le_of_lt hx.2⟩) x) :
    intervalHolderC1Graph a b hab α := by
  let F : C(Icc a b, ℝ) := ⟨fun x => f x, hf.domRestrict⟩
  refine ⟨(F, D), ?_⟩
  intro x hx
  change HasDerivAt (fun t => f (projIcc a b hab t))
    (compactHolderToContinuous α D (projIcc a b hab x)) x
  rw [projIcc_of_mem hab ⟨le_of_lt hx.1, le_of_lt hx.2⟩]
  apply (hD x hx).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  rw [projIcc_of_mem hab ⟨le_of_lt ht.1, le_of_lt ht.2⟩]


end Interval
end SteklovLean.Costa

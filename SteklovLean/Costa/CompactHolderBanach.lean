module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Costa.CompactHaarL2Bridge

@[expose] public section

/-! Full Holder spaces on compact metric carriers, realized as closed
actual difference-quotient graphs. No smooth-function completion is used. -/
noncomputable section
namespace SteklovLean.Costa
open MeasureTheory
open scoped Topology ENNReal NNReal

abbrev CompactHolderPairs (X : Type*) := {p : X × X // p.1 ≠ p.2}

section Generic
variable {X F : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def compactHolderDifferenceReading (α : ℝ≥0) (p : CompactHolderPairs X) : C(X, F) →L[ℝ] F :=
  (dist p.val.1 p.val.2 ^ (α : ℝ))⁻¹ •
    (ContinuousMap.evalCLM (R := ℝ) p.val.1 - ContinuousMap.evalCLM (R := ℝ) p.val.2)

omit [CompactSpace X] in
lemma compactHolderDifferenceReading_apply (α : ℝ≥0) (p : CompactHolderPairs X) (f : C(X, F)) :
    compactHolderDifferenceReading α p f =
      (dist p.val.1 p.val.2 ^ (α : ℝ))⁻¹ • (f p.val.1 - f p.val.2) := rfl

def compactHolderDifferenceGraph (α : ℝ≥0) :
    Submodule ℝ (C(X, F) × lp (fun _ : CompactHolderPairs X ↦ F) ∞) where
  carrier := {p | ∀ q, p.2 q = compactHolderDifferenceReading α q p.1}
  zero_mem' := by intro q; simp
  add_mem' := by
    intro p r hp hr q
    change p.2 q + r.2 q = compactHolderDifferenceReading α q (p.1 + r.1)
    rw [map_add, hp q, hr q]
  smul_mem' := by
    intro c p hp q
    change c • p.2 q = compactHolderDifferenceReading α q (c • p.1)
    rw [map_smul, hp q]

omit [CompactSpace X] in
lemma compactHolderDifferenceGraph_isClosed (α : ℝ≥0) :
    IsClosed (compactHolderDifferenceGraph (X := X) (F := F) α :
      Set (C(X, F) × lp (fun _ : CompactHolderPairs X ↦ F) ∞)) := by
  have he : (compactHolderDifferenceGraph (X := X) (F := F) α :
      Set (C(X, F) × lp (fun _ : CompactHolderPairs X ↦ F) ∞)) =
      ⋂ q : CompactHolderPairs X,
        {p : C(X, F) × lp (fun _ : CompactHolderPairs X ↦ F) ∞ |
          p.2 q = compactHolderDifferenceReading α q p.1} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [he]
  apply isClosed_iInter
  intro q
  exact isClosed_eq
    ((lp.evalCLM ℝ (fun _ : CompactHolderPairs X ↦ F) ∞ q).continuous.comp continuous_snd)
    ((compactHolderDifferenceReading α q).continuous.comp continuous_fst)

abbrev CompactHolderSpace (α : ℝ≥0) := compactHolderDifferenceGraph (X := X) (F := F) α

instance compactHolderSpace_complete [CompleteSpace F] (α : ℝ≥0) :
    CompleteSpace (CompactHolderSpace (X := X) (F := F) α) :=
  (compactHolderDifferenceGraph_isClosed α).completeSpace_coe

def compactHolderToContinuous (α : ℝ≥0) : CompactHolderSpace (X := X) (F := F) α →L[ℝ] C(X, F) :=
  (ContinuousLinearMap.fst ℝ C(X, F) (lp (fun _ : CompactHolderPairs X ↦ F) ∞)).comp
    (compactHolderDifferenceGraph α).subtypeL

omit [CompactSpace X] in
lemma compactHolderToContinuous_injective (α : ℝ≥0) :
    Function.Injective (compactHolderToContinuous (X := X) (F := F) α) := by
  intro p r h
  apply Subtype.ext
  apply Prod.ext
  · exact h
  · apply lp.ext
    funext q
    rw [p.property q, r.property q]
    exact congrArg (compactHolderDifferenceReading α q) h

lemma compactHolderToContinuous_norm_le (α : ℝ≥0) (p : CompactHolderSpace (X := X) (F := F) α) :
    ‖compactHolderToContinuous α p‖ ≤ ‖p‖ := by
  change ‖p.val.1‖ ≤ ‖p.val‖
  rw [Prod.norm_def]
  exact le_max_left _ _

omit [CompactSpace X] in
lemma compactHolderSpace_pair_bound (α : ℝ≥0) (p : CompactHolderSpace (X := X) (F := F) α)
    (x y : X) :
    dist (compactHolderToContinuous α p x) (compactHolderToContinuous α p y) ≤
      ‖p.val.2‖ * dist x y ^ (α : ℝ) := by
  by_cases hxy : x = y
  · subst y
    simp only [dist_self]
    positivity
  let q : CompactHolderPairs X := ⟨(x, y), hxy⟩
  have hden : 0 < dist x y ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.mpr hxy) _
  have hq := lp.norm_apply_le_norm (p := ∞) ENNReal.top_ne_zero p.val.2 q
  rw [p.property q, compactHolderDifferenceReading_apply, norm_smul] at hq
  change ‖(dist x y ^ (α : ℝ))⁻¹‖ * ‖p.val.1 x - p.val.1 y‖ ≤ ‖p.val.2‖ at hq
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden)] at hq
  rw [dist_eq_norm]
  change ‖p.val.1 x - p.val.1 y‖ ≤ ‖p.val.2‖ * dist x y ^ (α : ℝ)
  apply (div_le_iff₀ hden).mp
  simpa only [div_eq_mul_inv, mul_comm] using hq

omit [CompactSpace X] [NormedSpace ℝ F] in
lemma compactHolderWith_of_dist_bound (α C : ℝ≥0) (f : X → F)
    (hf : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ)) :
    HolderWith C α f := by
  intro x y
  rw [edist_dist, edist_dist]
  have h := ENNReal.ofReal_le_ofReal (hf x y)
  simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x y) α.coe_nonneg] using h

lemma compactHolderSpace_holderWith (α : ℝ≥0) (p : CompactHolderSpace (X := X) (F := F) α) :
    HolderWith ‖p.val.2‖₊ α (compactHolderToContinuous α p) :=
  compactHolderWith_of_dist_bound α ‖p.val.2‖₊ _ (compactHolderSpace_pair_bound α p)

lemma compactHolderSpace_memHolder (α : ℝ≥0) (p : CompactHolderSpace (X := X) (F := F) α) :
    MemHolder α (compactHolderToContinuous α p) := (compactHolderSpace_holderWith α p).memHolder

omit [CompactSpace X] in
lemma compactHolderDifferenceReading_norm_le {α C : ℝ≥0} {f : C(X, F)}
    (hf : HolderWith C α f) (p : CompactHolderPairs X) :
    ‖compactHolderDifferenceReading α p f‖ ≤ (C : ℝ) := by
  have hden : 0 < dist p.val.1 p.val.2 ^ (α : ℝ) :=
    Real.rpow_pos_of_pos (dist_pos.mpr p.property) _
  rw [compactHolderDifferenceReading_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hden)]
  have h := (div_le_iff₀ hden).mpr (hf.dist_le p.val.1 p.val.2)
  rw [dist_eq_norm] at h
  simpa only [div_eq_mul_inv, mul_comm] using h

lemma compactHolderDifferenceReading_mem_infty (α : ℝ≥0) (f : C(X, F)) (hf : MemHolder α f) :
    Memℓp (fun p : CompactHolderPairs X ↦ compactHolderDifferenceReading α p f) ∞ := by
  apply memℓp_infty
  refine ⟨(nnHolderNorm α f : ℝ), ?_⟩
  rintro b ⟨p, rfl⟩
  exact compactHolderDifferenceReading_norm_le hf.holderWith p

def compactHolderOfMemHolder (α : ℝ≥0) (f : C(X, F)) (hf : MemHolder α f) :
    CompactHolderSpace (X := X) (F := F) α :=
  ⟨(f, ⟨fun p ↦ compactHolderDifferenceReading α p f,
    compactHolderDifferenceReading_mem_infty α f hf⟩), fun _ ↦ rfl⟩

lemma compactHolderOfMemHolder_toContinuous (α : ℝ≥0) (f : C(X, F)) (hf : MemHolder α f) :
    compactHolderToContinuous α (compactHolderOfMemHolder α f hf) = f := rfl


lemma compactHolderSpace_quotient_norm (α : ℝ≥0) (p : CompactHolderSpace (X := X) (F := F) α) :
    ‖p.val.2‖ = (nnHolderNorm α (compactHolderToContinuous α p) : ℝ) := by
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (NNReal.coe_nonneg _)
    intro q
    rw [p.property q]
    exact compactHolderDifferenceReading_norm_le (compactHolderSpace_memHolder α p).holderWith q
  · have h := (compactHolderSpace_holderWith α p).nnholderNorm_le
    exact_mod_cast h

lemma compactHolderSpace_norm_eq (α : ℝ≥0) (p : CompactHolderSpace (X := X) (F := F) α) :
    ‖p‖ = max ‖compactHolderToContinuous α p‖
      (nnHolderNorm α (compactHolderToContinuous α p) : ℝ) := by
  change ‖p.val‖ = _
  rw [Prod.norm_def, compactHolderSpace_quotient_norm]
  rfl


end Generic

abbrev CostaCompactHolderTarget (α : ℝ≥0) :=
  CompactHolderSpace (X := CostaParameterTorus) (F := ℝ) α

def costaHolderTargetToContinuous (α : ℝ≥0) :
    CostaCompactHolderTarget α →L[ℝ] C(CostaParameterTorus, ℝ) := compactHolderToContinuous α

def costaHolderTargetToHaarL2 (α : ℝ≥0) : CostaCompactHolderTarget α →L[ℝ] CostaTorusHaarL2 :=
  costaContinuousToHaarL2.comp (costaHolderTargetToContinuous α)

lemma costaHolderTargetToHaarL2_injective (α : ℝ≥0) :
    Function.Injective (costaHolderTargetToHaarL2 α) :=
  costaContinuousToHaarL2_injective.comp (compactHolderToContinuous_injective α)


lemma costaContinuousToHaarL2_mem_invariants_of_equivariant (f : C(CostaParameterTorus, ℝ))
    (hf : ∀ e : costaArticleSymmetryGroup, ∀ q,
      f (costaArticleFullTorusAction e q) = costaArticleCharacter e * f q) :
    costaContinuousToHaarL2 f ∈ costaHaarL2Invariants := by
  have h := congrArg (fun L ↦ L f) costaContinuousToHaarL2_averages
  change costaContinuousToHaarL2 (costaCompactC0ArticleAverage f) =
    costaHaarL2Average (costaContinuousToHaarL2 f) at h
  rw [costaCompactC0ArticleAverage_fixed f hf] at h
  have hi := costaHaarL2Average_mem_invariants (costaContinuousToHaarL2 f)
  rwa [← h] at hi


end SteklovLean.Costa

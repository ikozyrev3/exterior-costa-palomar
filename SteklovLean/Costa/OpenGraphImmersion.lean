module

public import Mathlib.Analysis.Complex.Isometry
public import SteklovLean.ImmersionCoordinates

@[expose] public section

/-!
# Genuine graph immersions over arbitrary open planar domains

The straightening argument generalizes the inherited
`ExteriorGraphImmersionWitness.lean` (Igor Kozyrev, Apache 2.0) from its
exterior-domain carrier to an arbitrary open subset of ℂ over ℝ.
No minimality or geometric conclusion is an input to the construction.
-/
noncomputable section
namespace SteklovLean.Costa
open Manifold Set
open scoped Manifold ContDiff Topology
abbrev GraphAmbient := EuclideanSpace ℝ (Fin 3)

/-- The literal coordinate identification (q,t) ↦ (Re q, Im q,t). -/
def graphLinearEquiv : (ℂ × ℝ) ≃ₗ[ℝ] GraphAmbient where
  toFun p := WithLp.toLp 2 ![p.1.re, p.1.im, p.2]
  invFun v := ((v 0 : ℂ) + Complex.I * (v 1 : ℂ), v 2)
  left_inv p := by
    rcases p with ⟨q, t⟩
    apply Prod.ext
    · apply Complex.ext <;> simp
    · simp
  right_inv v := by
    ext j
    fin_cases j <;> simp
  map_add' p q := by
    ext j
    fin_cases j <;> simp
  map_smul' a p := by
    ext j
    fin_cases j <;> simp

def graphAmbientEquiv : (ℂ × ℝ) ≃L[ℝ] GraphAmbient := graphLinearEquiv.toContinuousLinearEquiv

def openGraphMap (U : TopologicalSpace.Opens ℂ) (f : ℂ → ℝ) (q : U) : GraphAmbient :=
  graphAmbientEquiv (q.val, f q.val)

def graphShear (f : ℂ → ℝ) (p : GraphAmbient) : GraphAmbient :=
  graphAmbientEquiv ((graphAmbientEquiv.symm p).1,
    (graphAmbientEquiv.symm p).2 - f (graphAmbientEquiv.symm p).1)

def graphUnshear (f : ℂ → ℝ) (p : GraphAmbient) : GraphAmbient :=
  graphAmbientEquiv ((graphAmbientEquiv.symm p).1,
    (graphAmbientEquiv.symm p).2 + f (graphAmbientEquiv.symm p).1)

def graphCylinder (U : TopologicalSpace.Opens ℂ) : Set GraphAmbient :=
  {p | (graphAmbientEquiv.symm p).1 ∈ U}

lemma isOpen_graphCylinder (U : TopologicalSpace.Opens ℂ) : IsOpen (graphCylinder U) :=
  U.isOpen.preimage (continuous_fst.comp graphAmbientEquiv.symm.continuous)

lemma graphUnshear_shear (f : ℂ → ℝ) (p : GraphAmbient) : graphUnshear f (graphShear f p) = p := by
  simp [graphUnshear, graphShear]

lemma graphShear_unshear (f : ℂ → ℝ) (p : GraphAmbient) : graphShear f (graphUnshear f p) = p := by
  simp [graphUnshear, graphShear]

lemma contDiffOn_graphShear (U : TopologicalSpace.Opens ℂ) (f : ℂ → ℝ)
    (hf : ContDiffOn ℝ 2 f U) : ContDiffOn ℝ 2 (graphShear f) (graphCylinder U) := by
  have hh : ContDiffOn ℝ 2 (fun p : GraphAmbient ↦ f (graphAmbientEquiv.symm p).1)
      (graphCylinder U) := hf.comp
    (contDiff_fst.comp graphAmbientEquiv.symm.contDiff).contDiffOn (fun p hp ↦ hp)
  exact graphAmbientEquiv.contDiff.comp_contDiffOn
    ((contDiff_fst.comp graphAmbientEquiv.symm.contDiff).contDiffOn.prodMk
      ((contDiff_snd.comp graphAmbientEquiv.symm.contDiff).contDiffOn.sub hh))

lemma contDiffOn_graphUnshear (U : TopologicalSpace.Opens ℂ) (f : ℂ → ℝ)
    (hf : ContDiffOn ℝ 2 f U) : ContDiffOn ℝ 2 (graphUnshear f) (graphCylinder U) := by
  have hh : ContDiffOn ℝ 2 (fun p : GraphAmbient ↦ f (graphAmbientEquiv.symm p).1)
      (graphCylinder U) := hf.comp
    (contDiff_fst.comp graphAmbientEquiv.symm.contDiff).contDiffOn (fun p hp ↦ hp)
  exact graphAmbientEquiv.contDiff.comp_contDiffOn
    ((contDiff_fst.comp graphAmbientEquiv.symm.contDiff).contDiffOn.prodMk
      ((contDiff_snd.comp graphAmbientEquiv.symm.contDiff).contDiffOn.add hh))

def openGraphStraighteningChart (U : TopologicalSpace.Opens ℂ) (f : ℂ → ℝ)
    (hf : ContDiffOn ℝ 2 f U) : OpenPartialHomeomorph GraphAmbient GraphAmbient where
  toFun := graphShear f
  invFun := graphUnshear f
  source := graphCylinder U
  target := graphCylinder U
  map_source' p hp := by simpa [graphCylinder, graphShear] using hp
  map_target' p hp := by simpa [graphCylinder, graphUnshear] using hp
  left_inv' p _ := graphUnshear_shear f p
  right_inv' p _ := graphShear_unshear f p
  open_source := isOpen_graphCylinder U
  open_target := isOpen_graphCylinder U
  continuousOn_toFun := (contDiffOn_graphShear U f hf).continuousOn
  continuousOn_invFun := (contDiffOn_graphUnshear U f hf).continuousOn

lemma openGraphStraighteningChart_mem_maximalAtlas (U : TopologicalSpace.Opens ℂ)
    (f : ℂ → ℝ) (hf : ContDiffOn ℝ 2 f U) :
    openGraphStraighteningChart U f hf ∈ IsManifold.maximalAtlas 𝓘(ℝ, GraphAmbient) 2 GraphAmbient := by
  rw [IsManifold.mem_maximalAtlas_iff]
  apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      openGraphStraighteningChart, Function.comp] using contDiffOn_graphShear U f hf
  · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      openGraphStraighteningChart, Function.comp] using contDiffOn_graphUnshear U f hf

lemma continuous_openGraphMap (U : TopologicalSpace.Opens ℂ) (f : ℂ → ℝ)
    (hf : ContinuousOn f U) : Continuous (openGraphMap U f) :=
  graphAmbientEquiv.continuous.comp
    (continuous_subtype_val.prodMk (hf.comp_continuous continuous_subtype_val (fun q ↦ q.property)))

lemma openGraphMap_isImmersion (U : TopologicalSpace.Opens ℂ) (f : ℂ → ℝ)
    (hf : ContDiffOn ℝ 2 f U) :
    IsImmersion 𝓘(ℝ, ℂ) 𝓘(ℝ, GraphAmbient) 2 (openGraphMap U f) := by
  apply IsImmersionOfComplement.isImmersion (F := ℝ)
  intro q
  let : Nonempty U := ⟨q⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (continuous_openGraphMap U f hf.continuousOn).continuousAt graphAmbientEquiv
    (chartAt ℂ q) (openGraphStraighteningChart U f hf) (mem_chart_source _ q) ?_
    (IsManifold.chart_mem_maximalAtlas q) (openGraphStraighteningChart_mem_maximalAtlas U f hf) ?_
  · change (graphAmbientEquiv.symm (graphAmbientEquiv (q.val, f q.val))).1 ∈ U
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using q.property
  · intro u hu
    have hchart : ⇑(chartAt ℂ q) = (Subtype.val : U → ℂ) :=
      Topology.IsOpenEmbedding.singletonChartedSpace_chartAt_eq (x := q) U.isOpen.isOpenEmbedding_subtypeVal
    have hut : u ∈ (chartAt ℂ q).target := by
      simpa only [OpenPartialHomeomorph.extend_target', modelWithCornersSelf_coe, Set.image_id] using hu
    have hval : ((chartAt ℂ q).symm u : ℂ) = u := by
      have h := (chartAt ℂ q).right_inv hut
      rwa [hchart] at h
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq]
    change graphShear f (graphAmbientEquiv (((chartAt ℂ q).symm u : ℂ),
      f ((chartAt ℂ q).symm u : ℂ))) = graphAmbientEquiv (u, 0)
    simp [graphShear, hval]

/-- The graph over an arbitrary open planar domain is an actual C2Immersion. -/
def openGraphC2Immersion (U : TopologicalSpace.Opens ℂ) (f : ℂ → ℝ)
    (hf : ContDiffOn ℝ 2 f U) :
    SteklovLean.ImmersionCoordinates.C2Immersion (M := U) 𝓘(ℝ, ℂ) where
  toFun := openGraphMap U f
  isImmersion := openGraphMap_isImmersion U f hf


end SteklovLean.Costa

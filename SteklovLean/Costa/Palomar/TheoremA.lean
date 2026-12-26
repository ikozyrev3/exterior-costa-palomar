module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import SteklovLean.Costa.AmbientCompactLimit
public import SteklovLean.Costa.IndexCompactInjectivity
public import SteklovLean.Costa.InputFree.EmbeddingFree
public import SteklovLean.Costa.InputFree.KernelFree
public import SteklovLean.Costa.InputFree.ObliqueFree
public import SteklovLean.Costa.InputFree.OneNegativeDirection
public import SteklovLean.Costa.InteriorSchauder
public import SteklovLean.Costa.Palomar.OrientedFamily
public import SteklovLean.Costa.SolvedSmoothLimit

@[expose] public section

/-! # Theorem A in the form of the Mathlib-only statement -/

noncomputable section
namespace SteklovLean.Costa
open Filter Set Topology
open scoped NNReal ContDiff

/-- Over an ambient compact set without the origin the two surfaces are parametrized by one compact set. -/
theorem palomarBackground_ambientLimit (D : CostaChallenge.CostaBackground)
    {u : ℝ → CostaChallenge.CostaSquareTorus → ℝ} (hu : CostaAmbientSmoothLimit D u) :
    D.AmbientLimit u := by
  intro K hK h0
  obtain ⟨U, L, -, hKU, hL, hLd, hpos, -, hdef, -⟩ := hu K hK h0
  refine ⟨L, hL, hLd, ?_⟩
  filter_upwards [hdef] with ε hε p hp hpε hpK
  rcases hpK with hpK | hpK
  · exact image_mono interior_subset (hpos ⟨hp, hKU hpK⟩)
  · exact image_mono interior_subset (hε.2.1 ⟨⟨hp, hpε⟩, hKU hpK⟩)

/-- **Theorem A** in the form of the Mathlib-only statement, without hypotheses. -/
theorem costaTheoremA_palomar : CostaChallenge.CostaTheoremA := by
  have H := costaEmbeddedness
  obtain ⟨D, ha, he, -⟩ := costaChallenge_exists_signed_background H
  obtain ⟨r, M, hr, hM, v, hv, hgeom⟩ := costaArticle_constructed_orientedFamily H (1/2)
    (by norm_num) (by norm_num) D ha he costaNoEquivariantKernel interiorSchauder obliqueSchauderHolder
  have ht := costaSolved_smoothLimit ha obliqueSchauderHolder (by norm_num) (by norm_num)
    (eventually_of_mem (Ioo_mem_nhdsGT hr) hv)
  have hamb := costaAmbient_smoothLimit ha ht (by positivity) hr (fun s hs => (hgeom s hs).1)
  obtain ⟨b, hb, hn⟩ := costaIndex_negative_area_space D v ha ht H costaCompactNegativeSpace_one
  refine ⟨D, min r b, 2 * M, lt_min hr hb, by positivity, v, ht,
    palomarBackground_ambientLimit D hamb, fun s hs => ?_⟩
  obtain ⟨hbound, N, i, j, l, c, t, a, Y, hy, hnormal, hsym, hends, heq⟩ :=
    hgeom s ⟨hs.1, (lt_min_iff.mp hs.2).1⟩
  exact ⟨hbound, N, i, j, l, c, t, a, Y, hy, hnormal, hsym, hends,
    (hn s ⟨hs.1, (lt_min_iff.mp hs.2).2⟩ N Y hy heq).unstable, heq⟩

end SteklovLean.Costa

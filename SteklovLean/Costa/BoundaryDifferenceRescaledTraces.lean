module

public import SteklovLean.Costa.ExternalObliqueSchauder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped ContDiff Topology


/-- The Hessian of a locally C² scalar function under a homothety gains
exactly two factors of the dilation. -/
theorem costaIteratedFDeriv_two_comp_dilation
    (f : CostaGTPlane → ℝ) (r : ℝ) (z : CostaGTPlane)
    (hf : ContDiffAt ℝ 2 f (costaGTSpatialDilation r z)) :
    iteratedFDeriv ℝ 2 (f ∘ costaGTSpatialDilation r) z =
      r ^ 2 • iteratedFDeriv ℝ 2 f (costaGTSpatialDilation r z) := by
  let g := costaGTSpatialDilation r
  have hg : ContDiffAt ℝ 2 g z := by
    change ContDiffAt ℝ 2 (fun x : CostaGTPlane => r • x) z
    fun_prop
  have hgc : ∀ y, fderiv ℝ g y = r • ContinuousLinearMap.id ℝ CostaGTPlane := by
    intro y
    exact ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r).fderiv
  have hcomp : ContDiffAt ℝ 2 (f ∘ g) z := hf.comp z hg
  apply ContinuousMultilinearMap.ext
  intro m
  have hv : ![m 0,m 1] = m := by
    funext i
    fin_cases i <;> rfl
  have hh := fderiv_hessian_slice_comp (f := f) (g := g) hf hg (m 1) (m 0)
  rw [hessian_slice_eq_iteratedFDeriv_two hcomp (m 0) (m 1)] at hh
  simp only [hgc,smul_apply,ContinuousLinearMap.id_apply] at hh
  have hz : fderiv ℝ (fun _ : CostaGTPlane => r • m 1) z = 0 := (hasFDerivAt_const (𝕜 := ℝ) (r • m 1) z).fderiv
  rw [hz] at hh
  simp only [zero_apply,map_zero,add_zero] at hh
  rw [hessian_slice_eq_iteratedFDeriv_two hf (r • m 0) (r • m 1)] at hh
  rw [← hv]
  calc
    _ = (iteratedFDeriv ℝ 2 f (g z)) ![r • m 0,r • m 1] := hh
    _ = (r ^ 2 • iteratedFDeriv ℝ 2 f (g z)) ![m 0,m 1] := by
      have hv' : ![r • m 0,r • m 1] = fun i : Fin 2 => r • (![m 0,m 1] i) := by
        funext i
        fin_cases i <;> rfl
      rw [hv',ContinuousMultilinearMap.map_smul_univ]
      simp [pow_two]


end SteklovLean.Costa

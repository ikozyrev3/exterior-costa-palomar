module

public import SteklovLean.Costa.ScaledBoundaryValueHolder

@[expose] public section

noncomputable section
namespace SteklovLean.Costa
open Set
open scoped NNReal
set_option maxHeartbeats 8000000

/-- The two graph-conormal component products inherit uniform scaled
first-order Hölder estimates from their scalar factor and graph slope. -/
theorem costaGTBoundary_scaledGraphConormal_components
    (α : ℝ≥0) (hα : α ≤ 1) (ρ M : ℝ) (hρ : 0 < ρ) (hρle : ρ ≤ 1) (hM : 1 ≤ M)
    (a da p dp : ℝ → ℝ)
    (hfirst : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt a (da x) x ∧ HasDerivAt p (dp x) x ∧
      |a x| ≤ M ∧ |p x| ≤ 1 ∧ |da x| ≤ ρ*M ∧ |dp x| ≤ ρ*M)
    (hdholder : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |da x-da y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |dp x-dp y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ)) :
    let N := 1+M+4*M^2
    let u : ℝ → ℝ := fun x => a x*p x
    let v : ℝ → ℝ := fun x => a x*(1+(p x)^2)
    let du : ℝ → ℝ := fun x => da x*p x+a x*dp x
    let dv : ℝ → ℝ := fun x => da x*(1+(p x)^2)+a x*(dp x*p x+p x*dp x)
    (∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt u (du x) x ∧ HasDerivAt v (dv x) x ∧
      |du x| ≤ 2*ρ*N^2 ∧ |dv x| ≤ 2*ρ*N^2) ∧
    (∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |du x-du y| ≤ (4*N^2*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ)) ∧
    ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |dv x-dv y| ≤ (4*N^2*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
  intro N u v du dv
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hMN : M ≤ N := by dsimp [N]; nlinarith [sq_nonneg M]
  have hN2 : (2:ℝ) ≤ N := by dsimp [N]; nlinarith [sq_nonneg M]
  have hN2M : 2*M^2 ≤ N := by dsimp [N]; nlinarith [sq_nonneg M]
  have hN4M : 4*M^2 ≤ N := by dsimp [N]; nlinarith [sq_nonneg M]
  have hppfirst : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt p (dp x) x ∧ HasDerivAt p (dp x) x ∧
      |p x| ≤ M ∧ |p x| ≤ M ∧ |dp x| ≤ ρ*M ∧ |dp x| ≤ ρ*M := by
    intro x hx
    obtain ⟨_,hp,_,hpv,_,hpd⟩ := hfirst x hx
    exact ⟨hp,hp,hpv.trans hM,hpv.trans hM,hpd,hpd⟩
  have hpphold : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |dp x-dp y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |dp x-dp y| ≤ (M*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
    intro x hx y hy
    exact ⟨(hdholder x hx y hy).2,(hdholder x hx y hy).2⟩
  have hpp := costaGTBoundary_scaledFirstOrder_product α hα ρ M hρ hρle hM0 p p dp dp hppfirst hpphold
  let q : ℝ → ℝ := fun x => 1+(p x)^2
  let dq : ℝ → ℝ := fun x => dp x*p x+p x*dp x
  have hq : ∀ x ∈ costaGTBoundaryInterval, HasDerivAt q (dq x) x ∧ |q x| ≤ 2 ∧ |dq x| ≤ ρ*N := by
    intro x hx
    obtain ⟨hh,hb⟩ := hpp.1 x hx
    have hv : |p x| ≤ 1 := (hfirst x hx).2.2.2.1
    refine ⟨?_,?_,?_⟩
    · change HasDerivAt (fun x => 1+(p x)^2) _ x
      simpa only [pow_two] using hh.const_add (1:ℝ)
    · change |1+(p x)^2| ≤ 2
      rw [abs_of_nonneg (by positivity)]
      have hp2 : (p x)^2 ≤ 1 := by nlinarith [abs_le.mp hv]
      linarith
    · change |dp x*p x+p x*dp x| ≤ ρ*N
      exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hN2M hρ.le])
  have hqhold : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |dq x-dq y| ≤ (N*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
    intro x hx y hy
    have hh := hpp.2 x hx y hy
    have hp : 0 ≤ ρ*ρ^(α:ℝ)*|x-y|^(α:ℝ) := by positivity
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hN4M hp])
  have hfirstU : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt a (da x) x ∧ HasDerivAt p (dp x) x ∧
      |a x| ≤ N ∧ |p x| ≤ N ∧ |da x| ≤ ρ*N ∧ |dp x| ≤ ρ*N := by
    intro x hx
    obtain ⟨ha,hp,hav,hpv,had,hpd⟩ := hfirst x hx
    exact ⟨ha,hp,hav.trans hMN,hpv.trans (hM.trans hMN),
      had.trans (mul_le_mul_of_nonneg_left hMN hρ.le),
      hpd.trans (mul_le_mul_of_nonneg_left hMN hρ.le)⟩
  have hfirstV : ∀ x ∈ costaGTBoundaryInterval,
      HasDerivAt a (da x) x ∧ HasDerivAt q (dq x) x ∧
      |a x| ≤ N ∧ |q x| ≤ N ∧ |da x| ≤ ρ*N ∧ |dq x| ≤ ρ*N := by
    intro x hx
    obtain ⟨ha,_,hav,_,had,_⟩ := hfirst x hx
    obtain ⟨hqder,hqv,hqd⟩ := hq x hx
    exact ⟨ha,hqder,hav.trans hMN,hqv.trans hN2,
      had.trans (mul_le_mul_of_nonneg_left hMN hρ.le),hqd⟩
  have huHolder : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |da x-da y| ≤ (N*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |dp x-dp y| ≤ (N*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
    intro x hx y hy
    have hp : 0 ≤ ρ*ρ^(α:ℝ)*|x-y|^(α:ℝ) := by positivity
    obtain ⟨ha,hp'⟩ := hdholder x hx y hy
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hMN hp]
  have hvHolder : ∀ x ∈ costaGTBoundaryInterval, ∀ y ∈ costaGTBoundaryInterval,
      |da x-da y| ≤ (N*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) ∧
      |dq x-dq y| ≤ (N*ρ*ρ^(α:ℝ))*|x-y|^(α:ℝ) := by
    intro x hx y hy
    exact ⟨(huHolder x hx y hy).1,hqhold x hx y hy⟩
  have hu := costaGTBoundary_scaledFirstOrder_product α hα ρ N hρ hρle hN0 a p da dp hfirstU huHolder
  have hv := costaGTBoundary_scaledFirstOrder_product α hα ρ N hρ hρle hN0 a q da dq hfirstV hvHolder
  refine ⟨?_,hu.2,hv.2⟩
  intro x hx
  exact ⟨(hu.1 x hx).1,(hv.1 x hx).1,(hu.1 x hx).2,(hv.1 x hx).2⟩

end SteklovLean.Costa

module

public import SteklovLean.Costa.TorusSimplexLift

@[expose] public section

noncomputable section
namespace SteklovLean.Costa.TorusHomology
open Convexity RationalEdge Filter Topology
set_option maxHeartbeats 1000000

def radial (z : ℂ) : C(Δ 1, ℂ) :=
  ⟨fun p => p.weights 1 • z, (StdSimplex.continuous_weights_apply ℝ 1).smul continuous_const⟩

def project {n : ℕ} (f : C(Δ n, ℂ)) : simplex S n :=
  (chart n).symm ⟨_,isCoveringMap_costaTorusProjection.continuous.comp f.continuous⟩

lemma project_apply {n : ℕ} (f : C(Δ n, ℂ)) (p : Δ n) :
    chart n (project f) p = costaTorusProjection (f p) := by
  rw [project,Equiv.apply_symm_apply]
  rfl

def ray (z : ℂ) : edges S := edge (project (radial z))

def radius (p : Δ 2) := p.weights 1 + p.weights 2

lemma radius_nonneg (p : Δ 2) : 0 ≤ radius p :=
  add_nonneg (StdSimplex.weights_nonneg _) (StdSimplex.weights_nonneg _)

def ratio (p : Δ 2) : unitInterval :=
  ⟨p.weights 2 / radius p,div_nonneg (StdSimplex.weights_nonneg _) (radius_nonneg p),by
    rcases (radius_nonneg p).eq_or_lt with h|h
    · simp [← h]
    · exact (div_le_one h).mpr (le_add_of_nonneg_left (StdSimplex.weights_nonneg _))⟩

def cone (f : C(Δ 1, ℂ)) (p : Δ 2) := radius p • f (StdSimplex.homeomorphI.symm (ratio p))

lemma continuous_cone (f : C(Δ 1, ℂ)) : Continuous (cone f) := by
  have hr : Continuous radius :=
    (StdSimplex.continuous_weights_apply ℝ 1).add (StdSimplex.continuous_weights_apply ℝ 2)
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : radius p = 0
  · obtain ⟨C,hC⟩ := isCompact_range (f.continuous.comp StdSimplex.homeomorphI.symm.continuous)
      |>.exists_bound_of_continuousOn continuousOn_id
    change Tendsto (cone f) (𝓝 p) (𝓝 (cone f p))
    rw [show cone f p = 0 by simp [cone,h]]
    refine squeeze_zero_norm (fun q => ?_) (show Tendsto (fun q => radius q * C) (𝓝 p) (𝓝 0)
      from by simpa [h] using (hr.continuousAt (x := p)).tendsto.mul_const C)
    rw [cone,norm_smul,Real.norm_eq_abs,abs_of_nonneg (radius_nonneg q)]
    exact mul_le_mul_of_nonneg_left (hC _ ⟨ratio q,rfl⟩) (radius_nonneg q)
  · have ha : ContinuousAt ratio p := by
      apply IsInducing.subtypeVal.continuousAt_iff.mpr
      exact (StdSimplex.continuous_weights_apply ℝ 2).continuousAt.div hr.continuousAt h
    exact hr.continuousAt.smul ((f.continuous.comp StdSimplex.homeomorphI.symm.continuous).continuousAt.comp ha)

lemma weights_face (p : Δ 1) (i j : Fin 3) :
    (StdSimplex.map i.succAbove p).weights j =
      (if i.succAbove 0 = j then p.weights 0 else 0) +
      (if i.succAbove 1 = j then p.weights 1 else 0) := by
  rw [StdSimplex.weights_map,Finsupp.mapDomain_fintype,Fin.sum_univ_two,Finsupp.add_apply,
    Finsupp.single_apply,Finsupp.single_apply]

lemma cone_front (f : C(Δ 1, ℂ)) (p : Δ 1) :
    cone f (StdSimplex.map (0 : Fin 3).succAbove p) = f p := by
  have hs : p.weights 0 + p.weights 1 = 1 := by
    simp
  have hr : radius (StdSimplex.map (0 : Fin 3).succAbove p) = 1 := by
    simp only [radius,weights_face]; norm_num [Fin.succAbove,hs]
  have ht : ratio (StdSimplex.map (0 : Fin 3).succAbove p) = StdSimplex.homeomorphI p := by
    apply Subtype.ext
    simp only [ratio,hr,weights_face,StdSimplex.homeomorphI_apply_coe]; norm_num [Fin.succAbove]
  rw [cone,hr,ht,Homeomorph.symm_apply_apply,one_smul]

lemma cone_right (f : C(Δ 1, ℂ)) (p : Δ 1) :
    cone f (StdSimplex.map (1 : Fin 3).succAbove p) = radial (f (.single 1)) p := by
  have hr : radius (StdSimplex.map (1 : Fin 3).succAbove p) = p.weights 1 := by
    simp only [radius,weights_face]; norm_num [Fin.succAbove]
  rw [cone,hr]
  change _ = p.weights 1 • f (.single 1)
  by_cases h : p.weights 1 = 0
  · simp [h]
  have ht : ratio (StdSimplex.map (1 : Fin 3).succAbove p) = 1 := by
    apply Subtype.ext
    simp only [ratio,hr,weights_face]; norm_num [Fin.succAbove,h]
  rw [ht,StdSimplex.homeomorphI_symm_one]

lemma cone_left (f : C(Δ 1, ℂ)) (p : Δ 1) :
    cone f (StdSimplex.map (2 : Fin 3).succAbove p) = radial (f (.single 0)) p := by
  have hr : radius (StdSimplex.map (2 : Fin 3).succAbove p) = p.weights 1 := by
    simp only [radius,weights_face]; norm_num [Fin.succAbove]
  have ht : ratio (StdSimplex.map (2 : Fin 3).succAbove p) = 0 := by
    apply Subtype.ext
    simp only [ratio,weights_face]; norm_num [Fin.succAbove]
  rw [cone,hr,ht,StdSimplex.homeomorphI_symm_zero]
  rfl

/-- Coning in the plane is legitimate even for an arbitrary continuous
lift. All three faces are computed before projecting to the quotient. -/
theorem edge_project (f : C(Δ 1, ℂ)) :
    edge (project f) = ray (f (.single 1)) - ray (f (.single 0)) := by
  let t := project (⟨cone f,continuous_cone f⟩ : C(Δ 2, ℂ))
  have h (i : Fin 3) (g : C(Δ 1, ℂ))
      (hg : ∀ p : Δ 1, cone f (StdSimplex.map i.succAbove p) = g p) : S.δ i t = project g := by
    apply (chart 1).injective
    ext p
    rw [face_chart,project_apply,project_apply]
    exact congrArg costaTorusProjection (hg p)
  have ht := triangle t
  rw [h 0 f (cone_front f),h 1 _ (cone_right f),h 2 _ (cone_left f)] at ht
  exact eq_sub_iff_add_eq.mpr ht.symm

lemma radial_zero (z : ℂ) : radial z (.single 0) = 0 := by
  simp [radial]

lemma radial_one (z : ℂ) : radial z (.single 1) = z := by
  simp [radial]

lemma ray_zero : ray 0 = 0 := by
  have h := edge_project (radial 0)
  rw [radial_zero,radial_one,sub_self] at h
  exact h

theorem ray_add_period (z : ℂ) (l : squareLattice) :
    ray (z + l.val) = ray z + ray l.val := by
  let g : C(Δ 1, ℂ) := radial z + ContinuousMap.const _ l.val
  have hproj : project g = project (radial z) := by
    apply (chart 1).injective
    ext p
    rw [project_apply,project_apply]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change radial z p + l.val - radial z p ∈ squareLattice
    rw [add_sub_cancel_left]
    exact l.property
  have h := edge_project g
  rw [hproj] at h
  change ray z = ray (radial z (.single 1) + l.val) - ray (radial z (.single 0) + l.val) at h
  rw [radial_one,radial_zero,zero_add] at h
  exact (eq_sub_iff_add_eq.mp h).symm

def periodMap : squareLattice →+ edges S where
  toFun l := ray l.val
  map_zero' := ray_zero
  map_add' a b := ray_add_period a.val b

def pointPath (v : simplex S 0) := ray (rep (vertex v))

lemma edge_wind (x : simplex S 1) :
    edge x = periodMap (wind x) + (pointPath (S.δ 0 x) - pointPath (S.δ 1 x)) := by
  have hproj : project (lift x) = x := by
    apply (chart 1).injective
    ext p
    rw [project_apply,lift_proj]
  have h := edge_project (lift x)
  rw [hproj] at h
  let a := rep (vertex (S.δ 1 x))
  let b := rep (vertex (S.δ 0 x))
  let k : squareLattice := ⟨lift x (.single 0) - a,by
    refine (QuotientAddGroup.eq_iff_sub_mem (N := squareLattice.toAddSubgroup)).mp ?_
    change costaTorusProjection (lift x (.single 0)) = costaTorusProjection (rep _)
    rw [lift_proj,rep_proj,vertex_face]
    rfl⟩
  have h0 : lift x (.single 0) = a + k.val := by dsimp [k]; abel
  have h1 : lift x (.single 1) = b + (wind x).val + k.val := by
    dsimp [wind,delta,k,a,b]
    abel
  rw [h,h1,h0,ray_add_period,ray_add_period,ray_add_period]
  change _ = ray (wind x).val + (ray b - ray a)
  abel

end SteklovLean.Costa.TorusHomology

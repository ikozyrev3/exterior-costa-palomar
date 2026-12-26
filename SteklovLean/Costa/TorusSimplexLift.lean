module

public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Costa.RationalEdgeHomology
public import SteklovLean.Costa.TorusTopology

@[expose] public section

noncomputable section
namespace SteklovLean.Costa.TorusHomology
open Convexity RationalEdge
open scoped Simplicial
set_option maxHeartbeats 1000000

abbrev S := TopCat.toSSet.obj (TopCat.of CostaParameterTorus)
abbrev Δ (n : ℕ) := StdSimplex ℝ (Fin (n+1))
variable {n : ℕ}

def chart (n : ℕ) : simplex S n ≃ C(Δ n, CostaParameterTorus) :=
  TopCat.toSSetObjEquiv _ _

lemma face_chart (x : simplex S (n+1)) (i : Fin (n+2)) (p : Δ n) :
    chart n (S.δ i x) p = chart (n+1) x (StdSimplex.map i.succAbove p) := by
  rfl

def contract (p : unitInterval × Δ n) : Δ n :=
  convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (.single 0) p.2

lemma continuous_contract : Continuous (contract (n := n)) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  apply continuous_pi
  intro i
  simp only [Function.comp_def,contract,unitInterval.coe_symm_eq,
    StdSimplex.weights_convexCombPair,Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  fun_prop

def rep (q : CostaParameterTorus) : ℂ := Quotient.out q

lemma rep_proj (q : CostaParameterTorus) : costaTorusProjection (rep q) = q :=
  Quotient.out_eq q

theorem lift_exists (x : simplex S n) :
    ∃ f : C(Δ n, ℂ), ∀ p, costaTorusProjection (f p) = chart n x p := by
  let H := (chart n x).comp (⟨contract,continuous_contract⟩ : C(unitInterval × Δ n, Δ n))
  let F := ContinuousMap.const (Δ n) (rep (chart n x (.single 0)))
  have h0 (p : Δ n) : H (0,p) = costaTorusProjection (F p) := by
    simp [H,F,contract,rep_proj]
  let L := isCoveringMap_costaTorusProjection.liftHomotopy H F h0
  refine ⟨⟨fun p => L (1,p),L.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_⟩
  intro p
  have h := congrFun (isCoveringMap_costaTorusProjection.liftHomotopy_lifts H F h0) (1,p)
  change costaTorusProjection (L (1,p)) = H (1,p) at h
  simpa [H,contract] using h

def lift (x : simplex S n) := (lift_exists x).choose

lemma lift_proj (x : simplex S n) (p : Δ n) :
    costaTorusProjection (lift x p) = chart n x p := (lift_exists x).choose_spec p

lemma lift_difference (x : simplex S n) (f : C(Δ n, ℂ))
    (hf : ∀ p, costaTorusProjection (f p) = chart n x p) (p q : Δ n) :
    lift x p - lift x q = f p - f q := by
  let g := fun t => f t - f q + lift x q
  have hg : Continuous g := (f.continuous.sub continuous_const).add continuous_const
  have he : costaTorusProjection ∘ lift x = costaTorusProjection ∘ g := by
    funext t
    change costaTorusProjection (lift x t) =
      costaTorusProjection (f t) - costaTorusProjection (f q) + costaTorusProjection (lift x q)
    rw [hf,hf,lift_proj,lift_proj,sub_add_cancel]
  have h := isCoveringMap_costaTorusProjection.eq_of_comp_eq (lift x).continuous hg he q
    (by simp [g])
  exact sub_eq_iff_eq_add.mpr (congrFun h p)

def vertex (x : simplex S 0) : CostaParameterTorus := chart 0 x (.single 0)

lemma vertex_face (x : simplex S 1) (i : Fin 2) :
    vertex (S.δ i x) = chart 1 x (.single (i.succAbove (0 : Fin 1))) := by
  rw [vertex,face_chart,StdSimplex.map_single]

lemma vertex_injective : Function.Injective vertex := by
  intro x y h
  apply (chart 0).injective
  ext p
  have : Subsingleton (Δ 0) := inferInstanceAs (Subsingleton (StdSimplex ℝ (Fin 1)))
  rw [Subsingleton.elim p (.single 0)]
  exact h

def delta (x : simplex S 1) : ℂ := lift x (.single 1) - lift x (.single 0)

lemma delta_face (t : simplex S 2) (i : Fin 3) :
    delta (S.δ i t) = lift t (.single (i.succAbove 1)) - lift t (.single (i.succAbove 0)) := by
  let f : C(Δ 1, ℂ) := (lift t).comp ⟨_,StdSimplex.continuous_map ℝ i.succAbove⟩
  have hf (p) : costaTorusProjection (f p) = chart 1 (S.δ i t) p := by
    rw [face_chart]
    exact lift_proj t _
  rw [delta,lift_difference _ f hf]
  simp only [f,ContinuousMap.comp_apply,ContinuousMap.coe_mk,StdSimplex.map_single]

def wind (x : simplex S 1) : squareLattice :=
  ⟨delta x - (rep (vertex (S.δ 0 x)) - rep (vertex (S.δ 1 x))),by
    refine (QuotientAddGroup.eq_iff_sub_mem (N := squareLattice.toAddSubgroup)).mp ?_
    change costaTorusProjection (lift x (.single 1)) - costaTorusProjection (lift x (.single 0)) =
      costaTorusProjection (rep _) - costaTorusProjection (rep _)
    rw [lift_proj,lift_proj,rep_proj,rep_proj,vertex_face,vertex_face]
    rfl⟩

theorem wind_triangle (t : simplex S 2) :
    wind (S.δ 1 t) = wind (S.δ 0 t) + wind (S.δ 2 t) := by
  apply Subtype.ext
  simp only [wind,Submodule.coe_add,delta_face,vertex_face,face_chart,StdSimplex.map_single]
  change lift t (.single 2) - lift t (.single 0) -
      (rep (chart 2 t (.single 2)) - rep (chart 2 t (.single 0))) =
    lift t (.single 2) - lift t (.single 1) -
      (rep (chart 2 t (.single 2)) - rep (chart 2 t (.single 1))) +
    (lift t (.single 1) - lift t (.single 0) -
      (rep (chart 2 t (.single 1)) - rep (chart 2 t (.single 0))))
  abel

end SteklovLean.Costa.TorusHomology

module

public import SteklovLean.Costa.TorusEdgeCone

@[expose] public section

noncomputable section
namespace SteklovLean.Costa.TorusHomology
open Convexity RationalEdge
set_option maxHeartbeats 1000000

def realPeriod : squareLattice := ⟨1,squarePeriods.ω₁_mem_lattice⟩
def imagPeriod : squareLattice := ⟨Complex.I,squarePeriods.ω₂_mem_lattice⟩

lemma lattice_expansion (l : squareLattice) :
    ∃ m n : ℤ, m • realPeriod + n • imagPeriod = l := by
  obtain ⟨m,n,h⟩ := PeriodPair.mem_lattice.mp l.property
  refine ⟨m,n,Subtype.ext ?_⟩
  change m • (1:ℂ) + n • Complex.I = l.val
  rw [zsmul_eq_mul,zsmul_eq_mul]; exact h

lemma lattice_unique (m n i j : ℤ)
    (h : m • realPeriod + n • imagPeriod = i • realPeriod + j • imagPeriod) :
    m = i ∧ n = j := by
  have he := congrArg Subtype.val h
  change m • (1:ℂ) + n • Complex.I = i • (1:ℂ) + j • Complex.I at he
  constructor
  · simpa [zsmul_eq_mul] using congrArg Complex.re he
  · simpa [zsmul_eq_mul] using congrArg Complex.im he

def coord (l : squareLattice) : Fin 2 → ℚ :=
  ![((lattice_expansion l).choose : ℚ),((lattice_expansion l).choose_spec.choose : ℚ)]

lemma coord_eq (m n : ℤ) : coord (m • realPeriod + n • imagPeriod) = ![(m:ℚ),(n:ℚ)] := by
  let l := m • realPeriod + n • imagPeriod
  obtain ⟨h₁,h₂⟩ := lattice_unique _ _ m n (lattice_expansion l).choose_spec.choose_spec
  unfold coord
  rw [h₂,h₁]

lemma coord_add (a b : squareLattice) : coord (a+b) = coord a + coord b := by
  obtain ⟨m,n,rfl⟩ := lattice_expansion a
  obtain ⟨i,j,rfl⟩ := lattice_expansion b
  rw [add_add_add_comm,← add_smul,← add_smul,coord_eq,coord_eq,coord_eq]
  funext k
  fin_cases k <;> simp

lemma periodMap_eq (l : squareLattice) :
    periodMap l = coord l 0 • periodMap realPeriod + coord l 1 • periodMap imagPeriod := by
  obtain ⟨m,n,rfl⟩ := lattice_expansion l
  rw [coord_eq,map_add,map_zsmul,map_zsmul]
  simp [Int.cast_smul_eq_zsmul]

def loop (l : squareLattice) := project (radial l.val)

lemma loop_closed (l : squareLattice) : S.δ 0 (loop l) = S.δ 1 (loop l) := by
  apply vertex_injective
  rw [vertex_face,vertex_face,loop,project_apply,project_apply]
  change costaTorusProjection (radial l.val (.single 1)) = costaTorusProjection (radial l.val (.single 0))
  rw [radial_one,radial_zero]
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (by rw [sub_zero]; exact l.property)

lemma loop_wind (l : squareLattice) : wind (loop l) = l := by
  apply Subtype.ext
  change delta (loop l) - (rep (vertex (S.δ 0 (loop l))) - rep (vertex (S.δ 1 (loop l)))) = l.val
  rw [loop_closed,sub_self,sub_zero,delta,loop,lift_difference _ (radial l.val)
    (fun p => (project_apply _ p).symm),radial_one,radial_zero,sub_zero]

/-- First rational singular homology of the actual square quotient.
The two closed edges are the projections of the segments from 0 to 1 and i. -/
theorem genus : CostaChallenge.HasHomologicalGenus CostaParameterTorus 1 := by
  apply RationalEdge.genus_one
  refine two_periods (X := S) (fun x => coord (wind x)) ?_
    (loop realPeriod) (loop imagPeriod) (loop_closed _) (loop_closed _) ?_ ?_ pointPath ?_
  · intro t
    rw [wind_triangle,coord_add]
  · rw [loop_wind]
    simpa using coord_eq 1 0
  · rw [loop_wind]
    simpa using coord_eq 0 1
  · intro x
    rw [edge_wind,periodMap_eq]
    rfl

end SteklovLean.Costa.TorusHomology

module

public import Mathlib.Topology.Covering.Quotient
public import SteklovLean.Costa.GlobalParametrization

@[expose] public section

/-! Continuity and local covering charts for the actual punctured parameter torus. -/
noncomputable section
namespace SteklovLean.Costa
open Set Topology

def costaTorusProjection : ℂ → CostaParameterTorus := fun z ↦ z

lemma costaTorusProjection_preimage_regular :
    costaTorusProjection ⁻¹' costaRegularTorusDomain = costaRegularParameters := by
  ext z
  exact mem_costaRegularTorusDomain z

lemma isOpen_costaRegularTorusDomain : IsOpen costaRegularTorusDomain := by
  apply (QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).isOpen_preimage.mp
  change IsOpen (costaTorusProjection ⁻¹' costaRegularTorusDomain)
  rw [costaTorusProjection_preimage_regular]
  exact isOpen_costaRegularParameters

lemma continuousOn_costaGlobalParametrization :
    ContinuousOn costaGlobalParametrization costaRegularParameters :=
  fun _ hz ↦ (hasFDerivAt_costaGlobalParametrization hz).continuousAt.continuousWithinAt

lemma continuousOn_costaTorusParametrization :
    ContinuousOn costaTorusParametrization costaRegularTorusDomain := by
  apply ((QuotientAddGroup.isQuotientMap_mk squareLattice.toAddSubgroup).continuousOn_isOpen_iff
    isOpen_costaRegularTorusDomain).mpr
  change ContinuousOn (costaTorusParametrization ∘ costaTorusProjection)
    (costaTorusProjection ⁻¹' costaRegularTorusDomain)
  rw [costaTorusProjection_preimage_regular]
  apply continuousOn_costaGlobalParametrization.congr
  intro z hz
  exact costaTorusParametrization_coe hz


lemma isCoveringMap_costaTorusProjection : IsCoveringMap costaTorusProjection := by
  have hd : IsDiscrete (squareLattice : Set ℂ) :=
    isDiscrete_iff_discreteTopology.mpr (by change DiscreteTopology squareLattice; infer_instance)
  exact (squareLattice.toAddSubgroup.isAddQuotientCoveringMap_of_comm hd).isCoveringMap

lemma isLocalHomeomorph_costaTorusProjection : IsLocalHomeomorph costaTorusProjection :=
  isCoveringMap_costaTorusProjection.isLocalHomeomorph


end SteklovLean.Costa

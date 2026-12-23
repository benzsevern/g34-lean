module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.CompactChartTransportDefs
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import HodgeLean.Foundations.Program.HurwitzFamilyMarkedProofs

@[expose] public section

noncomputable section
open HodgeLean.Foundations.Program AlgebraicTopology

namespace HodgeLean.Foundations.Library.Families

theorem geometricH1Transport_eq_on_overlap_aux
    {B X F G : Type} [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace F] [CompactSpace F] [TopologicalSpace G] [CompactSpace G]
    {π : X → B} {U V : Set B} (chartU : CompactFamilyChart π U F)
    (chartV : CompactFamilyChart π V G) {b c : ↥(U ∩ V)} (segment : Path b c) :
    chartU.geometricH1Transport ⟨b.val, b.property.1⟩ ⟨c.val, c.property.1⟩ =
      chartV.geometricH1Transport ⟨b.val, b.property.2⟩ ⟨c.val, c.property.2⟩ := by
  let intoU : C(↥(U ∩ V), U) :=
    ⟨fun s ↦ ⟨s.val, s.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  let intoV : C(↥(U ∩ V), V) :=
    ⟨fun s ↦ ⟨s.val, s.property.2⟩, continuous_subtype_val.subtype_mk _⟩
  let point : C(unitInterval × F, X) :=
    ⟨fun z ↦ (chartU.trivialization.symm (intoU (segment z.1), z.2)).val,
      continuous_subtype_val.comp (chartU.trivialization.symm.continuous.comp
        ((intoU.continuous.comp (segment.continuous.comp continuous_fst)).prodMk
          continuous_snd))⟩
  have hover (z : unitInterval × F) : π (point z) = (segment z.1).val := by
    have h := chartU.overBase (chartU.trivialization.symm (intoU (segment z.1), z.2))
    rw [chartU.trivialization.apply_symm_apply] at h
    exact h.symm
  let transition (s : ↥(U ∩ V)) :=
    (chartU.fibreCoordinate (intoU s)).symm.trans (chartV.fibreCoordinate (intoV s))
  let H : ContinuousMap.Homotopy
      (⟨transition b, (transition b).continuous⟩ : C(F, G))
      ⟨transition c, (transition c).continuous⟩ :=
    { toFun := fun z ↦
        (chartV.trivialization ⟨point z, (hover z).symm ▸ (segment z.1).property.2⟩).2
      continuous_toFun := continuous_snd.comp
        (chartV.trivialization.continuous.comp (point.continuous.subtype_mk _))
      map_zero_left := fun x ↦ congrArg (fun s ↦ transition s x) segment.source
      map_one_left := fun x ↦ congrArg (fun s ↦ transition s x) segment.target }
  have h : b6m_H1Equiv (transition b) = b6m_H1Equiv (transition c) := by
    apply LinearEquiv.toLinearMap_injective
    exact congrArg ModuleCat.Hom.hom
      (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor H
        (ModuleCat.of ℤ ℤ) 1)
  simp only [transition, ← b6m_H1Equiv_trans_aux, ← b6m_H1Equiv_symm_aux] at h
  apply LinearEquiv.ext
  intro x
  let ub := b6m_H1Equiv (chartU.fibreCoordinate (intoU b))
  let uc := b6m_H1Equiv (chartU.fibreCoordinate (intoU c))
  let vb := b6m_H1Equiv (chartV.fibreCoordinate (intoV b))
  let vc := b6m_H1Equiv (chartV.fibreCoordinate (intoV c))
  change uc.symm (ub x) = vc.symm (vb x)
  apply vc.injective
  rw [LinearEquiv.apply_symm_apply]
  have hx : vb (ub.symm (ub x)) = vc (uc.symm (ub x)) :=
    DFunLike.congr_fun h (ub x)
  rw [LinearEquiv.symm_apply_apply] at hx
  exact hx.symm

end HodgeLean.Foundations.Library.Families

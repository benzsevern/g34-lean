module

public import HodgeLean.Foundations.LefschetzOneOne.GagaPresentationDefs
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SheafFrames
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

@[expose] public section

/-! # Simultaneous local frames for the retained finite line sums -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace HodgeLean.Foundations.LefschetzOneOne
universe u

/-- A specified open-subsite frame restricts to every smaller open subsite. -/
def restrictOverFrame {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    {M : SheafOfModules.{u} R} {U V : Opens T}
    (e : M.over U ≅ SheafOfModules.unit (R.over U)) (hVU : V ≤ U) :
    M.over V ≅ SheafOfModules.unit (R.over V) :=
  ((SheafOfModules.overFunctorMap R (homOfLE hVU)).app M).symm ≪≫
    (SheafOfModules.overMap R (homOfLE hVU)).mapIso e ≪≫
      SheafOfModules.overMapUnitIso (R := R) (homOfLE hVU)

/-- A finite family of algebraic lines has simultaneous actual frames near each scheme point. -/
theorem finiteLineFamily_localFrames (Y : Scheme.{u}) {ι : Type u} [Finite ι]
    (L : ι → Curves.Picard.LineBundles.Line Y) (x : Y) :
    ∃ U : Y.Opens, x ∈ U ∧ Nonempty (∀ i,
      (L i).module.over U ≅ SheafOfModules.unit (Y.ringCatSheaf.over U)) := by
  classical
  choose V hxV eV using fun i ↦ (L i).trivial x
  refine ⟨⨅ i, V i, ?_, ⟨fun i ↦ restrictOverFrame
    (Curves.Picard.LineBundles.frameOver (eV i).some) (iInf_le _ i)⟩⟩
  change x ∈ (((⨅ i, V i) : Y.Opens) : Set Y)
  rw [Opens.coe_iInf]
  exact Set.mem_iInter.mpr hxV

/-- A coproduct of specified local unit frames is the actual free module on the same index type. -/
def overCoproductFramesIso {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {ι : Type u}
    (M : ι → SheafOfModules.{u} R) (U : Opens T)
    (e : ∀ i, (M i).over U ≅ SheafOfModules.unit (R.over U)) :
    (∐ M : SheafOfModules.{u} R).over U ≅ SheafOfModules.free (R := R.over U) ι := by
  letI : (SheafOfModules.overFunctor R U).IsLeftAdjoint :=
    (SheafOfModules.overPushforwardOverAdj (R := R) U).isLeftAdjoint
  exact PreservesCoproduct.iso (SheafOfModules.overFunctor R U) M ≪≫ Sigma.mapIso e

/-- Both retained line sums have simultaneous free frames near every scheme point. -/
theorem presentation_localFrames (Y : Scheme.{0}) (P Q : GagaLineSum Y) (x : Y) :
    ∃ U : Y.Opens, x ∈ U ∧
      Nonempty (P.module.over U ≅ SheafOfModules.free (R := Y.ringCatSheaf.over U) (Fin P.size)) ∧
      Nonempty (Q.module.over U ≅ SheafOfModules.free (R := Y.ringCatSheaf.over U) (Fin Q.size)) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := finiteLineFamily_localFrames Y (Sum.elim P.line Q.line) x
  exact ⟨U, hx,
    ⟨overCoproductFramesIso (fun i ↦ (P.line i).module) U (fun i ↦ e (Sum.inl i))⟩,
    ⟨overCoproductFramesIso (fun j ↦ (Q.line j).module) U (fun j ↦ e (Sum.inr j))⟩⟩

/-- Both finite line sums have simultaneous free frames on an affine neighbourhood. -/
theorem presentation_affineLocalFrames (Y : Scheme.{0}) (P Q : GagaLineSum Y) (x : Y) :
    ∃ U : Y.Opens, IsAffineOpen U ∧ x ∈ U ∧
      Nonempty (P.module.over U ≅ SheafOfModules.free (R := Y.ringCatSheaf.over U) (Fin P.size)) ∧
      Nonempty (Q.module.over U ≅ SheafOfModules.free (R := Y.ringCatSheaf.over U) (Fin Q.size)) := by
  obtain ⟨V, hxV, ⟨e⟩⟩ := finiteLineFamily_localFrames Y (Sum.elim P.line Q.line) x
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hxV
  exact ⟨U, hU, hxU,
    ⟨overCoproductFramesIso (fun i ↦ (P.line i).module) U
      (fun i ↦ restrictOverFrame (e (Sum.inl i)) hUV)⟩,
    ⟨overCoproductFramesIso (fun j ↦ (Q.line j).module) U
      (fun j ↦ restrictOverFrame (e (Sum.inr j)) hUV)⟩⟩

#print axioms presentation_affineLocalFrames
#print axioms presentation_localFrames
#print axioms overCoproductFramesIso
#print axioms finiteLineFamily_localFrames
#print axioms restrictOverFrame
end HodgeLean.Foundations.LefschetzOneOne

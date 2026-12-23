module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SheafFrames
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.InvertibleCoherence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

@[expose] public section

/-! # Quasicoherence and finite type from actual line frames

No separate coherence hypothesis on a pulled-back line is needed: the
geometric frames give local presentations and finite local generators.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles

/-- The structure module is the free sheaf on a singleton. -/
def unitFreeSingletonIso (X : Scheme) :
    SheafOfModules.free (R := X.ringCatSheaf) PUnit ≅ unit X :=
  coproductUniqueIso _

/-- The structure module has a quasicoherent presentation. -/
theorem unit_isQuasicoherent (X : Scheme) : (unit X).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (unitFreeSingletonIso X) inferInstance

/-- The structure module has a finite family of local generators. -/
theorem unit_isFiniteType (X : Scheme) : (unit X).IsFiniteType := by
  let p := SheafOfModules.free.generatingSections (R := X.ringCatSheaf) PUnit
  have h : p.localGeneratorsData.IsFiniteType := by
    constructor
    intro U
    constructor
    exact inferInstanceAs (Finite PUnit)
  have hf : (SheafOfModules.free (R := X.ringCatSheaf) PUnit).IsFiniteType :=
    ⟨p.localGeneratorsData, h⟩
  exact SheafOfModules.IsFiniteType.of_iso (unitFreeSingletonIso X) hf

/-- Geometric local line frames give quasicoherent presentations. -/
theorem Line.isQuasicoherent {X : Scheme} (L : Line X) : L.module.IsQuasicoherent := by
  let U : X → X.Opens := fun x => (L.trivial x).choose
  have hU : ∀ x, x ∈ U x := fun x => (L.trivial x).choose_spec.1
  let e : ∀ x, L.module.restrict (U x).ι ≅ unit (U x).toScheme :=
    fun x => (L.trivial x).choose_spec.2.some
  letI : (unit X).IsQuasicoherent := unit_isQuasicoherent X
  letI : ∀ x, (L.module.over (U x)).IsQuasicoherent := fun x =>
    (SheafOfModules.isQuasicoherent (X.ringCatSheaf.over (U x))).prop_of_iso
      (frameOver (e x)).symm (SheafOfModules.isQuasicoherent_over (unit X) (U x))
  exact SheafOfModules.IsQuasicoherent.of_coversTop L.module U
    ((Opens.coversTop_iff X U).mpr (by
      apply top_unique
      intro x _
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩))

/-- Geometric local line frames give finite local generating families. -/
theorem Line.isFiniteType {X : Scheme} (L : Line X) : L.module.IsFiniteType := by
  let U : X → X.Opens := fun x => (L.trivial x).choose
  have hU : ∀ x, x ∈ U x := fun x => (L.trivial x).choose_spec.1
  let e : ∀ x, L.module.restrict (U x).ι ≅ unit (U x).toScheme :=
    fun x => (L.trivial x).choose_spec.2.some
  have hu := unit_isFiniteType X
  apply SheafOfModules.IsFiniteType.of_coversTop L.module U
    ((Opens.coversTop_iff X U).mpr (by
      apply top_unique
      intro x _
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩))
  intro x
  exact SheafOfModules.IsFiniteType.of_iso (frameOver (e x)).symm
    (SheafOfModules.IsFiniteType.over (unit X) (U x) hu)

#print axioms unitFreeSingletonIso
#print axioms unit_isQuasicoherent
#print axioms unit_isFiniteType
#print axioms Line.isQuasicoherent
#print axioms Line.isFiniteType
end HodgeLean.Foundations.Curves.Picard.LineBundles

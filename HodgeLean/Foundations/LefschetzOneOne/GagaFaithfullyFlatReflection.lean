module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

@[expose] public section

/-! # Invertibility detected by specified faithfully flat scalar extension -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory
namespace HodgeLean.Foundations.LefschetzOneOne

/-- Faithfully flat scalar extension detects invertibility of actual module arrows. -/
theorem module_extendScalars_reflects_isIso {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : φ.FaithfullyFlat) {M N : ModuleCat R} (f : M ⟶ N)
    [IsIso ((ModuleCat.extendScalars φ).map f)] : IsIso f := by
  letI := φ.toAlgebra
  letI : Module.FaithfullyFlat R S := hφ
  apply (ConcreteCategory.isIso_iff_bijective f).mpr
  apply (Module.FaithfullyFlat.lTensor_bijective_iff_bijective R S f.hom).mp
  exact (ConcreteCategory.isIso_iff_bijective ((ModuleCat.extendScalars φ).map f)).mp inferInstance

/-- A further faithfully flat scalar route lets an intermediate extension detect invertibility. -/
theorem module_extendScalars_reflects_isIso_of_composite {R S T : Type}
    [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (ψ : S →+* T)
    (h : (ψ.comp φ).FaithfullyFlat) {M N : ModuleCat R} (f : M ⟶ N)
    [IsIso ((ModuleCat.extendScalars φ).map f)] : IsIso f := by
  haveI : IsIso ((ModuleCat.extendScalars φ ⋙ ModuleCat.extendScalars ψ).map f) :=
    inferInstanceAs (IsIso ((ModuleCat.extendScalars ψ).map
      ((ModuleCat.extendScalars φ).map f)))
  haveI : IsIso ((ModuleCat.extendScalars (ψ.comp φ)).map f) :=
    (NatIso.isIso_map_iff (ModuleCat.extendScalarsComp φ ψ) f).mpr inferInstance
  exact module_extendScalars_reflects_isIso (ψ.comp φ) h f

#print axioms module_extendScalars_reflects_isIso_of_composite

#print axioms module_extendScalars_reflects_isIso
end HodgeLean.Foundations.LefschetzOneOne

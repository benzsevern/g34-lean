module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

/-! # Actual homology maps on module cocycle representatives
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- An actual short-complex map takes a quotient cocycle class to the class of its middle-map image. -/
theorem moduleShortComplex_homologyMap_class {R : Type} [CommRing R]
    {S T : ShortComplex (ModuleCat R)} (f : S ⟶ T)
    (a : LinearMap.ker S.g.hom) (b : LinearMap.ker T.g.hom)
    (hab : f.τ₂.hom a.1 = b.1) :
    (ShortComplex.homologyMap f).hom (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk a)) =
      T.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk b) := by
  let ac := S.moduleCatCyclesIso.inv.hom a
  let bc := T.moduleCatCyclesIso.inv.hom b
  have ha : S.homologyπ.hom ac = S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk a) :=
    ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_π a
  have hb : T.homologyπ.hom bc = T.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk b) :=
    ConcreteCategory.congr_hom T.moduleCatCyclesIso_inv_π b
  have hx : (ShortComplex.cyclesMap f).hom ac = bc := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    have hs : S.iCycles.hom ac = a.1 :=
      ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles a
    have ht : T.iCycles.hom bc = b.1 :=
      ConcreteCategory.congr_hom T.moduleCatCyclesIso_inv_iCycles b
    have hc := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i f) ac
    change T.iCycles.hom ((ShortComplex.cyclesMap f).hom ac) = f.τ₂.hom (S.iCycles.hom ac) at hc
    change T.iCycles.hom ((ShortComplex.cyclesMap f).hom ac) = T.iCycles.hom bc
    rw [hc, hs, ht]
    exact hab
  have hm := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality f) ac
  change (ShortComplex.homologyMap f).hom (S.homologyπ.hom ac) =
    T.homologyπ.hom ((ShortComplex.cyclesMap f).hom ac) at hm
  rw [ha, hx, hb] at hm
  exact hm

end HodgeLean.Foundations.Motives

module

public import HodgeLean.Foundations.LefschetzOneOne.GagaCommutativeStalk

@[expose] public section

/-! # Comparison of the ring-valued and commutative-ring-valued scalar stalks -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u}) (x : T)

/-- Forgetting commutativity commutes with the actual scalar stalk. -/
def scalarStalkRingEquiv :
    TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T)
      (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x ≃+* R.stalk x :=
  ((preservesColimitIso (forget₂ CommRingCat.{u} RingCat.{u})
    ((OpenNhds.inclusion x).op ⋙ R)).symm).ringCatIsoToRingEquiv

/-- This scalar comparison retains each section germ. -/
theorem scalarStalkRingEquiv_germ (U : Opens T) (hx : x ∈ U) (r : R.obj (op U)) :
    scalarStalkRingEquiv R x
      (TopCat.Presheaf.germ (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) U x hx r) =
        R.germ U x hx r :=
  congr($(ι_preservesColimitIso_inv
    (G := forget₂ CommRingCat.{u} RingCat.{u})
    (F := (OpenNhds.inclusion x).op ⋙ R) (op ⟨U, hx⟩)) r)

#print axioms scalarStalkRingEquiv
#print axioms scalarStalkRingEquiv_germ
end HodgeLean.Foundations.LefschetzOneOne

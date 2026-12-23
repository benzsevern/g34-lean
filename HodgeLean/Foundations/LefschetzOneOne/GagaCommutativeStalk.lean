module

public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalStalk

@[expose] public section

/-! # Commutativity of the actual ring-valued scalar stalk -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace HodgeLean.Foundations.LefschetzOneOne
universe u
variable {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u}) (x : T)

/-- The actual ring-valued stalk retains commutativity of its section rings. -/
abbrev ringValuedStalkCommRing :
    CommRing ↑(TopCat.Presheaf.stalk (C := RingCat.{u}) (X := T)
      (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x) := by
  let A : T.Presheaf RingCat.{u} := R ⋙ forget₂ _ _
  refine { (inferInstance : Ring (A.stalk x)) with mul_comm := ?_ }
  intro r s
  obtain ⟨U, hxU, r, rfl⟩ := A.exists_germ_eq r
  obtain ⟨V, hVU, hxV, s, rfl⟩ :=
      TopCat.Presheaf.exists_le_germ_eq (C := RingCat.{u}) (X := T) A s hxU
  rw [← A.germ_res_apply (homOfLE hVU) x hxV r]
  change A.germ V x hxV (A.map (homOfLE hVU).op r) * A.germ V x hxV s = _
  rw [← map_mul, ← map_mul]
  apply congrArg (A.germ V x hxV)
  change R.obj (op U) at r
  change R.obj (op V) at s
  change R.map (homOfLE hVU).op r * s = s * R.map (homOfLE hVU).op r
  exact mul_comm _ _

#print axioms ringValuedStalkCommRing
end HodgeLean.Foundations.LefschetzOneOne

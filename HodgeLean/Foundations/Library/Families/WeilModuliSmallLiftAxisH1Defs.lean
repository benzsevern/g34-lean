module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftRosatiRigidDefs
public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.PullbackMap

/-! # Structure sheaf cochains and the two identity-axis restrictions -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1

open WeilModuliSmallLiftRosatiRigid WeilModuliSmallLiftStructure

/-- The structure sheaf with its additive group structure.
Source: Mathlib v4.36.0, `Scheme.sheaf` and `sheafCompose`. -/
abbrev structureAdditiveSheaf (X : Scheme.{u}) :=
  (sheafCompose (Opens.grothendieckTopology X)
    (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)).obj X.sheaf

/-- Sheaf cohomology in degree one of the additive structure sheaf.
Source: Stacks Project (2026), §20.2, Tag 01DZ. -/
abbrev StructureH1 (X : Scheme.{u}) := Sheaf.H (structureAdditiveSheaf X) 1

/-- Pullback in degree one followed by the map from the inverse image to the structure sheaf.
Source: Stacks Project (2026), §6.25 (Tag 0090), and the port's
`TopCat.SheafCohomology.cohomologyPullback` in `PullbackMap.lean`. -/
def structureH1Pullback {X Y : Scheme.{u}} (g : Y ⟶ X) : StructureH1 X →+ StructureH1 Y :=
  let χ : structureAdditiveSheaf X ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} g.base).obj (structureAdditiveSheaf Y) :=
    ⟨Functor.whiskerRight g.c (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)⟩
  let φ := ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g.base).homEquiv _ _).symm
    χ
  (Sheaf.H.map φ 1).comp
    (TopCat.SheafCohomology.cohomologyPullback g.base (structureAdditiveSheaf X) 1)

/-- The additive cocycle equation on triple overlaps.
Source: Stacks Project (2026), §20.9, equation 20.9.0.1. -/
def IsStructureCechCocycle {X : Scheme.{u}} {I : Type u} (U : I → X.Opens)
    (z : OneCochain U) : Prop :=
  ∀ a b c,
    restrictSection (V := U a ⊓ U b ⊓ U c) inf_le_left (z a b) +
        restrictSection (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (z b c) =
      restrictSection (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (z a c)

/-- A cochain is the difference of local sections on each overlap.
Source: Stacks Project (2026), §20.9, equation 20.9.0.1. -/
def IsStructureCechCoboundary {X : Scheme.{u}} {I : Type u} (U : I → X.Opens)
    (z : OneCochain U) : Prop :=
  ∃ s : ∀ a, Γ(X, U a),
    ∀ a b, z a b = restrictSection inf_le_right (s b) - restrictSection inf_le_left (s a)

/-- Additive Čech cocycles with coefficients in the structure sheaf.
Source: Stacks Project (2026), §20.9, equation 20.9.0.1. -/
def structureCechCocycles {X : Scheme.{u}} {I : Type u} (U : I → X.Opens) :
    AddSubgroup (OneCochain U) where
  carrier := {z | IsStructureCechCocycle U z}
  zero_mem' := by
    intro a b c
    simp only [Pi.zero_apply, map_zero, add_zero]
  add_mem' {x y} hx hy := by
    intro a b c
    let ab := restrictSection (V := U a ⊓ U b ⊓ U c) inf_le_left
    let bc := restrictSection (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
      U a ⊓ U b ⊓ U c ≤ U b ⊓ U c)
    let ac := restrictSection (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
      U a ⊓ U b ⊓ U c ≤ U a ⊓ U c)
    change ab (x a b + y a b) + bc (x b c + y b c) = ac (x a c + y a c)
    have hx' : ab (x a b) + bc (x b c) = ac (x a c) := hx a b c
    have hy' : ab (y a b) + bc (y b c) = ac (y a c) := hy a b c
    rw [map_add, map_add, map_add, add_add_add_comm, hx', hy']
  neg_mem' {x} hx := by
    intro a b c
    simp only [Pi.neg_apply, map_neg, ← neg_add]
    exact congrArg Neg.neg (hx a b c)

/-- A natural fixed-cover comparison whose kernel consists of coboundaries.
Source: Stacks Project (2026), Lemmas 20.11.2–3 and 20.24.1. -/
def StructureCechH1Comparison : Prop :=
  ∃ compare : ∀ (X : Scheme.{u}) (I : Type u) (U : I → X.Opens),
      iSup U = ⊤ → structureCechCocycles U →+ StructureH1 X,
    (∀ (X : Scheme.{u}) (I : Type u) (U : I → X.Opens) (hU : iSup U = ⊤)
        (z : structureCechCocycles U),
      compare X I U hU z = 0 ↔ IsStructureCechCoboundary U z.1) ∧
    ∀ {X Y : Scheme.{u}} (g : Y ⟶ X) (I : Type u) (U : I → X.Opens) (hU : iSup U = ⊤)
        (hV : (⨆ a, g ⁻¹ᵁ U a) = ⊤) (z : structureCechCocycles U)
        (hz : IsStructureCechCocycle (fun a => g ⁻¹ᵁ U a) (pullbackOneCochain g z.1)),
      compare Y I (fun a => g ⁻¹ᵁ U a) hV ⟨pullbackOneCochain g z.1, hz⟩ =
        structureH1Pullback g (compare X I U hU z)

/-- Restrict a structure sheaf class on the product to the two axes over an open of the base.
Source: Stacks Project (2026), Lemma 36.23.1 (Tag 0FLQ). The identity axes use
Mathlib v4.36.0 `CategoryTheory.Limits.pullback.lift`, and their restrictions over the
base open use `AlgebraicGeometry.Scheme.Hom.resLE` through `restrictOver`. -/
def structureH1AxisRestrictions {B A : Scheme.{0}} (f : A ⟶ B) (e : B ⟶ A)
    (he : e ≫ f = 𝟙 B) (W : B.Opens) :
    StructureH1 ((pullback.fst f f ≫ f) ⁻¹ᵁ W).toScheme →+
      StructureH1 (f ⁻¹ᵁ W).toScheme × StructureH1 (f ⁻¹ᵁ W).toScheme :=
  (structureH1Pullback (restrictOver (identityLeftAxis f e he) (identityLeftAxis_over f e he) W)).prod
    (structureH1Pullback (restrictOver (identityRightAxis f e he) (identityRightAxis_over f e he) W))

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftAxisH1

module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalSectionBilinear
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalSectionClosed

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Actual tensoring restricts to an integer-bilinear map on the two groups of closed sections. -/
def additiveSheafTensorClosedSectionBilinear (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ) :
    AddMonoidHom.ker ((I.d p (p + 1)).hom.app (op ⊤)).hom →ₗ[ℤ]
      AddMonoidHom.ker ((J.d q (q + 1)).hom.app (op ⊤)).hom →ₗ[ℤ]
      AddMonoidHom.ker
        (((additiveSheafTensorComplex Y I J).d (p + q) (p + q + 1)).hom.app (op ⊤)).hom := by
  let B := additiveSheafTensorGlobalSectionBilinear Y I J p q
  refine
    { toFun := fun a =>
        { toFun := fun b => ⟨B a.val b.val,
            additiveSheafTensorGlobalSection_closed Y I J p q a.val b.val a.property b.property⟩
          map_add' := fun b c => Subtype.ext (map_add (B a.val) b.val c.val)
          map_smul' := fun r b => Subtype.ext (map_smul (B a.val) r b.val) }
      map_add' := ?_
      map_smul' := ?_ }
  · intro a c
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    exact congrArg (fun f => f b.val) (map_add B a.val c.val)
  · intro r a
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    exact congrArg (fun f => f b.val) (map_smul B r a.val)

end HodgeLean.Foundations.Motives

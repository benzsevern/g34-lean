module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleSection
public import Mathlib.Algebra.Homology.ConcreteCategory

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- A closed section in a nonnegative sheaf complex gives an actual global cocycle of its integer extension. -/
def extendedGlobalCycleOfSection (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ)
    (s : (I.X n).obj.obj (op ⊤))
    (hs : (I.d n (n + 1)).hom.app (op ⊤) s = 0) :
    (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (n : ℤ) := by
  let G := TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)
  refine (G.sc (n : ℤ)).abCyclesIso.inv
    ⟨((I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv.hom.app (op ⊤)) s, ?_⟩
  change (G.d (n : ℤ) ((ComplexShape.up ℤ).next (n : ℤ)))
    (((I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv.hom.app (op ⊤)) s) = 0
  rw [(ComplexShape.up ℤ).next_eq'
    (show (ComplexShape.up ℤ).Rel (n : ℤ) ((n + 1 : ℕ) : ℤ) by change (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ); simp)]
  change ((I.extend ComplexShape.embeddingUpNat).d
    (ComplexShape.embeddingUpNat.f n) (ComplexShape.embeddingUpNat.f (n + 1))).hom.app (op ⊤)
      (((I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv.hom.app (op ⊤)) s) = 0
  rw [I.extend_d_eq ComplexShape.embeddingUpNat (i := n) (j := n + 1) rfl rfl]
  have he := ConcreteCategory.congr_hom
    (congrArg (fun f : I.X n ⟶ I.X n => f.hom.app (op ⊤))
      (I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv_hom_id) s
  change ((I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom.hom.app (op ⊤))
    (((I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv.hom.app (op ⊤)) s) = s at he
  change ((I.extendXIso ComplexShape.embeddingUpNat (i := n + 1) rfl).inv.hom.app (op ⊤))
    ((I.d n (n + 1)).hom.app (op ⊤)
      (((I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom.hom.app (op ⊤))
        (((I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv.hom.app (op ⊤)) s))) = 0
  rw [he, hs, map_zero]

end HodgeLean.Foundations.Motives

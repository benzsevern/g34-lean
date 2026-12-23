module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs

/-! The degree-zero Čech cycle of the unit section, used by the unit law of the
cup product (Unit 8.9). -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

/-- The degree-zero Čech cycle whose value on every chart is the unit section:
the augmentation of the global section `1` along the terminal open `⊤`.
Source: The Stacks Project (2026), §20.25, Eq. (20.25.3.2), Tag 07MB
(checked against source). -/
noncomputable def constantOneCycle (X : Over B) (K : X.left.OrderedAffineCover) :
    (structureCech X K).cycles 0 :=
  ((structureCech X K).liftCycles
      (Stacks.Cohomology.CechZero.aug K.U (structureSections X) Limits.isTerminalTop) 1
      (by simp)
      (Stacks.Cohomology.CechZero.aug_comp_d K.U (structureSections X)
        Limits.isTerminalTop)).hom
    (1 : Γ(X.left, ⊤))

example (X : Over B) (K : X.left.OrderedAffineCover) (s : Fin 1 → K.ι) :
    (cechπ K.U (structureSections X) 0 s).hom
      (((structureCech X K).iCycles 0).hom (constantOneCycle X K)) =
        (1 : Γ(X.left, Stacks.CategoryTheory.CechComplex.inter K.U s)) := by
  have h : (structureCech X K).liftCycles
        (Stacks.Cohomology.CechZero.aug K.U (structureSections X) Limits.isTerminalTop) 1
        (by simp)
        (Stacks.Cohomology.CechZero.aug_comp_d K.U (structureSections X)
          Limits.isTerminalTop) ≫
      (structureCech X K).iCycles 0 ≫ cechπ K.U (structureSections X) 0 s =
      (structureSections X).map
        (Limits.isTerminalTop.from (Stacks.CategoryTheory.CechComplex.inter K.U s)).op := by
    rw [← Category.assoc, HomologicalComplex.liftCycles_i,
      Stacks.Cohomology.CechZero.aug_comp_π]
  refine (congrArg (fun f => ModuleCat.Hom.hom f (1 : Γ(X.left, ⊤))) h).trans ?_
  change (X.left.presheaf.map _).hom (1 : Γ(X.left, ⊤)) = 1
  exact map_one _

#print axioms constantOneCycle

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

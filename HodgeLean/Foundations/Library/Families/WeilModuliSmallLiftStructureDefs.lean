module

public import HodgeLean.Foundations.Library.Families.WeilModuliW2Defs
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStructure

/-- An isomorphism of modules locally on the base of a scheme morphism.
Source: FLT at 6e837e75, `Polarisation.LocIsoOnBase`, extended to nonaffine bases
by the same open-neighborhood condition (checked against the port). -/
def LineIsoLocally {A B : Scheme.{0}} (f : A ⟶ B) (M N : A.Modules) : Prop :=
  ∀ b : B, ∃ U : B.Opens, b ∈ U ∧
    Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M ≅
      (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj N)

/-- The axis with the section in the second coordinate.
Source: FLT at 6e837e75, `Polarisation.sliceAt`, with the identity section
(checked against the port). -/
def identityLeftAxis {A B : Scheme.{0}} (f : A ⟶ B) (e : B ⟶ A) (he : e ≫ f = 𝟙 B) :
    A ⟶ pullback f f :=
  pullback.lift (𝟙 A) (f ≫ e) (by rw [Category.id_comp, Category.assoc, he, Category.comp_id])

/-- The axis with the section in the first coordinate.
Source: FLT at 6e837e75, `Polarisation.sliceAt`, with the projections exchanged
(checked against the port). -/
def identityRightAxis {A B : Scheme.{0}} (f : A ⟶ B) (e : B ⟶ A) (he : e ≫ f = 𝟙 B) :
    A ⟶ pullback f f :=
  pullback.lift (f ≫ e) (𝟙 A) (by rw [Category.id_comp, Category.assoc, he, Category.comp_id])

/-- The two Mumford-bundle pullbacks in the Rosati comparison for an order element.
Source: G34 v1.5, §2, Definition 2.1, and its moduli application in §2.1 (checked
against source). The Mumford-bundle formulation is FLT at 6e837e75,
`Polarisation.RosatiCompatible`. -/
def rosatiLinePair {O S : Type} [CommRing O] [CommRing S] {g d n : ℕ}
    (star : O → O) (X : PolarisedAbelianScheme g d n S)
    (i : WeilModuli.WeilAction O X.f X.L) (x : O) :
    (pullback X.f X.f).Modules × (pullback X.f X.f).Modules :=
  ((Scheme.Modules.pullback
      (pullback.lift (pullback.fst X.f X.f) (pullback.snd X.f X.f ≫ i.act x)
        (by rw [Category.assoc, i.act_over]; exact pullback.condition))).obj
      (Polarisation.mumfordBundle X.f X.L X.pol),
    (Scheme.Modules.pullback
      (pullback.lift (pullback.fst X.f X.f ≫ i.act (star x)) (pullback.snd X.f X.f)
        (by rw [Category.assoc, i.act_over]; exact pullback.condition))).obj
      (Polarisation.mumfordBundle X.f X.L X.pol))

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStructure

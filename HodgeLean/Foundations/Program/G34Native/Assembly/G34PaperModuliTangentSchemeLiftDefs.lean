module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentGraphDefs

/-! # Marked first-order scheme lifts carrying the Weil generator and presenting line -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NeronModelInfra
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSchemeLift

open G34PaperModuliTangentGraph G34PaperModuliTangentSupport
open HodgeLean.Foundations.Library.Families.WeilModuliTwistKernel (PairedGraphLifts)

/-- The Weil-pair functor with its symmetric presenting line and ordered level.
Source: G34 v1.5 §2.1 (checked against source). -/
abbrev WeilPairWithoutTheta (a b : ℤ) (sig d n : ℕ) (S : Type) [CommRing S] :=
  WeilPair (QuadraticAlgebra ℤ a b) star sig (2 * sig) d n (fun _ _ _ ↦ True) S

variable {a b : ℤ} {sig d n : ℕ}

variable {V W : Type}
  [AddCommGroup V] [Module ℂ V] [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℂᵐᵒᵖ W] [IsCentralScalar ℂ W]

/-- The underlying smooth proper lift with its specified special-fibre identification.
On this scheme the quadratic generator and the prescribed presenting line each extend.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
Cor. 2.2.4.8 and Prop. 2.2.4.9. -/
structure MarkedWeilSchemeLift (u : WeilPairWithoutTheta a b sig d n ℂ) (V : Type)
    [AddCommGroup V] [Module ℂ V] [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] where
  Y : Scheme.{0}
  f : Y ⟶ SquareZero.spec ℂ V
  mark : u.1.val.A ⟶ Y
  fibre : IsPullback mark u.1.val.f f (SquareZero.basePoint ℂ V)
  smooth : Smooth f
  proper : IsProper f
  line : ∃ L : Y.Modules, Scheme.Modules.IsInvertible L ∧
    Polarisation.LocIsoOnBase u.1.val.f ((Scheme.Modules.pullback mark).obj L) u.1.val.pol
  generator : ∃ j : Y ⟶ Y, j ≫ f = f ∧ u.2.act ⟨0, 1⟩ ≫ mark = mark ≫ j

variable {u : WeilPairWithoutTheta a b sig d n ℂ}

/-- A scheme isomorphism of lifts respects the base and the specified special-fibre mark.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
Cor. 2.2.4.8. -/
def MarkedWeilSchemeLift.Isomorphic (x y : MarkedWeilSchemeLift u V) : Prop :=
  ∃ e : x.Y ≅ y.Y, e.hom ≫ y.f = x.f ∧ x.mark ≫ e.hom = y.mark

set_option maxHeartbeats 400000 in
/-- Isomorphisms over the coefficient base that preserve the mark define equivalence classes.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
Cor. 2.2.4.8. -/
instance MarkedWeilSchemeLift.instSetoid : Setoid (MarkedWeilSchemeLift u V) where
  r := MarkedWeilSchemeLift.Isomorphic
  iseqv := by
    constructor
    · intro x
      exact ⟨Iso.refl x.Y, Category.id_comp _, Category.comp_id _⟩
    · intro x y h
      obtain ⟨e, hbase, hmark⟩ := h
      refine ⟨e.symm, ?_, ?_⟩
      · change e.inv ≫ x.f = y.f
        exact (congrArg (fun f : x.Y ⟶ SquareZero.spec ℂ V ↦ e.inv ≫ f) hbase.symm).trans
          (e.inv_hom_id_assoc y.f)
      · change y.mark ≫ e.inv = x.mark
        calc
          y.mark ≫ e.inv = (x.mark ≫ e.hom) ≫ e.inv :=
            congrArg (fun c : u.1.val.A ⟶ y.Y ↦ c ≫ e.inv) hmark.symm
          _ = x.mark ≫ e.hom ≫ e.inv := Category.assoc _ _ _
          _ = x.mark ≫ 𝟙 x.Y := congrArg (fun f : x.Y ⟶ x.Y ↦ x.mark ≫ f) e.hom_inv_id
          _ = x.mark := Category.comp_id x.mark
    · intro x y z h h'
      obtain ⟨e, he, hem⟩ := h
      obtain ⟨e', he', he'm⟩ := h'
      refine ⟨e.trans e', ?_, ?_⟩
      · change (e.hom ≫ e'.hom) ≫ z.f = x.f
        calc
          _ = e.hom ≫ e'.hom ≫ z.f := Category.assoc _ _ _
          _ = e.hom ≫ y.f := congrArg (fun f : y.Y ⟶ SquareZero.spec ℂ V ↦ e.hom ≫ f) he'
          _ = x.f := he
      · change x.mark ≫ e.hom ≫ e'.hom = z.mark
        calc
          _ = (x.mark ≫ e.hom) ≫ e'.hom := (Category.assoc _ _ _).symm
          _ = y.mark ≫ e'.hom := congrArg (fun c : u.1.val.A ⟶ y.Y ↦ c ≫ e'.hom) hem
          _ = z.mark := he'm

/-- Coefficient base change uses a pullback square compatible with the special-fibre marks.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
Cor. 2.2.4.8. -/
def MarkedWeilSchemeLift.IsBaseChange (φ : V →ₗ[ℂ] W)
    (x : MarkedWeilSchemeLift u V) (y : MarkedWeilSchemeLift u W) : Prop :=
  ∃ c : y.Y ⟶ x.Y, IsPullback c y.f x.f (SquareZero.specMap ℂ φ) ∧ y.mark ≫ c = x.mark

set_option maxHeartbeats 400000 in
/-- The pointed pair gives a marked scheme lift by retaining its underlying
scheme and the existence of its presenting line and action generator.
Source: G34 v1.5 §2.1 (checked against source) and the FLT port at 6e837e75 (2026),
`PolarisedAbelianScheme` and `PolarisedAbelianScheme.IsPullback`. -/
def toMarkedWeilSchemeLift (v : PointedWeilPairs u V) : MarkedWeilSchemeLift u V :=
  let Y := v.1.1.val
  let c : u.1.val.A ⟶ Y.A := v.2.choose
  have hc : SatisfyingUniversalFamily.IsLocalPullbackHom (SquareZero.basePoint ℂ V)
      Y u.1.val c :=
    v.2.choose_spec.1
  let j : QuadraticAlgebra ℤ a b := ⟨0, 1⟩
  { Y := Y.A
    f := Y.f
    mark := c
    fibre := hc.choose
    smooth := Y.bundle.smooth
    proper := Y.bundle.proper
    line := ⟨Y.pol, Y.pol_isInvertible, hc.choose_spec.2.2⟩
    generator := ⟨v.1.2.act j, v.1.2.act_over j, v.2.choose_spec.2 j⟩ }

/-- The marked scheme lift of a pointed pair keeps the pair's scheme and structure
map, and its mark is a local pullback morphism from the reference pair onto the
special fibre that commutes with the actions of the quadratic order on the
reference pair and on the pointed pair: this is what the choice in
`toMarkedWeilSchemeLift` delivers.
Source: G34 v1.5 §2.1 (checked against source) and the FLT port at 6e837e75 (2026),
`PolarisedAbelianScheme` and `PolarisedAbelianScheme.IsPullback`. -/
theorem toMarkedWeilSchemeLift_spec (v : PointedWeilPairs u V) :
    (toMarkedWeilSchemeLift v).Y = v.1.1.val.A ∧
      (toMarkedWeilSchemeLift v).f = v.1.1.val.f ∧
      SatisfyingUniversalFamily.IsLocalPullbackHom (SquareZero.basePoint ℂ V)
        v.1.1.val u.1.val (toMarkedWeilSchemeLift v).mark ∧
      ∀ x : QuadraticAlgebra ℤ a b,
        u.2.act x ≫ (toMarkedWeilSchemeLift v).mark = (toMarkedWeilSchemeLift v).mark ≫ v.1.2.act x :=
  ⟨rfl, rfl, v.2.choose_spec.1, v.2.choose_spec.2⟩

/-- Every marked scheme lift is realized by a pointed Weil pair. Source: Lan (2021), *Arithmetic
compactifications of PEL-type Shimura varieties*, Cor. 2.2.4.8 and Thm. 2.2.4.13. Source: G34 v1.5
(weil-qsqrt3-v1.5.tex), subsec:moduli l.149-150 (checked against source). -/
abbrev MarkedWeilSchemeLiftExistence (u : WeilPairWithoutTheta a b sig d n ℂ) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] (x : MarkedWeilSchemeLift u V),
    ∃ v : PointedWeilPairs u V, (toMarkedWeilSchemeLift v).Isomorphic x

/-- Isomorphic marked schemes underlie isomorphic Weil pairs over each coefficient ring. Source: Lan
(2021), *Arithmetic compactifications of PEL-type Shimura varieties*, Cor. 2.2.4.8. Source: G34 v1.5
(weil-qsqrt3-v1.5.tex), subsec:moduli l.149-150 (checked against source). -/
abbrev MarkedWeilSchemeLiftUniqueness (u : WeilPairWithoutTheta a b sig d n ℂ) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] (v w : PointedWeilPairs u V),
    (toMarkedWeilSchemeLift v).Isomorphic (toMarkedWeilSchemeLift w) → WeilStructure.Iso v.1.2 w.1.2

/-- Paired graph coordinates of marked scheme classes, natural in the coefficient module.
Source: G34 v1.5, subsec:moduli l.149-150 and lem:tangentspan l.504-505
(checked against source) and Lan (2021),
`Arithmetic compactifications of PEL-type Shimura varieties`, Cor. 2.2.4.10
and Eq. 2.2.4.11. -/
abbrev MarkedWeilSchemeLiftGraphComparison (u : WeilPairWithoutTheta a b sig d n ℂ) : Prop :=
  ∃ γ : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V],
      Quotient (MarkedWeilSchemeLift.instSetoid (u := u) (V := V)) ≃ PairedGraphLifts sig V,
    ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] [AddCommGroup W] [Module ℂ W]
      [Module.Finite ℂ W] [Module ℂᵐᵒᵖ W] [IsCentralScalar ℂ W] (φ : V →ₗ[ℂ] W)
      (x : MarkedWeilSchemeLift u V) (y : MarkedWeilSchemeLift u W),
      x.IsBaseChange φ y →
        γ W (Quotient.mk'' y) = (γ V (Quotient.mk'' x)).map φ

#print axioms MarkedWeilSchemeLift
#print axioms MarkedWeilSchemeLift.Isomorphic
#print axioms MarkedWeilSchemeLift.IsBaseChange
#print axioms toMarkedWeilSchemeLift
#print axioms MarkedWeilSchemeLift.instSetoid

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSchemeLift

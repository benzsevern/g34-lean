module

public import HodgeLean.Foundations.Library.Families.WeilModuliDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SquareZeroDeformation
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-! # Pointed Weil-pair classes and natural square-zero coordinates -/

@[expose] public section

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSupport

open HodgeLean.Foundations.Library.Families.WeilModuli

local notation "CSpec" => Spec (CommRingCat.of ℂ)

section DeformationClasses

variable {O : Type} [CommRing O] {conj : O → O} {sig g d n : ℕ}
  {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}

/-- Weil pairs over a square-zero extension with a pullback to the fixed complex fibre.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
§2.2.4 and Cor. 2.2.4.8 (checked against source). -/
abbrev PointedWeilPairs (u : WeilPair O conj sig g d n Q ℂ)
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] :=
  {v : WeilPair O conj sig g d n Q (TrivSqZeroExt ℂ V) //
    WeilStructure.IsPullback (TrivSqZeroExt.fstHom ℂ ℂ V).toRingHom v.2 u.2}

/-- Pointed Weil pairs modulo isomorphism over the square-zero base.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
§2.2.4 and Cor. 2.2.4.8 (checked against source). -/
abbrev PointedWeilPairClasses (u : WeilPair O conj sig g d n Q ℂ)
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] :=
  Quot (fun v w : PointedWeilPairs u V ↦ WeilStructure.Iso v.1.2 w.1.2)

/-- The class of a pointed Weil pair over its square-zero base.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*, §2.2.4. -/
abbrev PointedWeilPairs.isoClass {u : WeilPair O conj sig g d n Q ℂ}
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V]
    (v : PointedWeilPairs u V) : PointedWeilPairClasses u V :=
  Quot.mk _ v

end DeformationClasses

section PointedComparison

variable {O : Type} [CommRing O] {conj : O → O} {sig g N n : ℕ}
  {δ : Fin g → ℕ} [∀ i, NeZero (δ i)] {Y : Scheme.{0}} {f : Y ⟶ CSpec}

local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally (N := N) (n := n) δ
local notation "Pair" => WeilPair O conj sig g (N + 1) n Theta
/-- Pointed Weil-pair classes give the indicated classifying maps, compatibly with
base change in the square-zero coefficient module.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
Cor. 1.4.1.12 and §2.2.4 (checked against source). -/
def PointedWeilPairComparison (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      Pair S → SchemeHomOver s f) (u : Pair ℂ)
    (U : Y.Opens) (pt : CSpec ⟶ U.toScheme) : Prop :=
  ∃ γ : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V],
      PointedWeilPairClasses u V ≃ TangentPoints (U.ι ≫ f) pt V,
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] (v : PointedWeilPairs u V),
      (γ V v.isoClass).1 ≫ U.ι = (ptK (TrivSqZeroExt ℂ V) (SquareZero.toBase ℂ V) v.1).1) ∧
    ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
      [Module ℂᵐᵒᵖ W] [IsCentralScalar ℂ W] (φ : V →ₗ[ℂ] W) (v : PointedWeilPairs u V),
      ∃ w : PointedWeilPairs u W,
        WeilStructure.IsPullback (TrivSqZeroExt.map φ).toRingHom v.1.2 w.1.2 ∧
          γ W w.isoClass = (γ V v.isoClass).map φ

end PointedComparison

section PolarizedGraph

variable {sig N n : ℕ} {δ : Fin (2 * sig) → ℕ} [∀ i, NeZero (δ i)]

local notation "PELPair[" a "," b "]" =>
  WeilPair (QuadraticAlgebra ℤ a b) star sig (2 * sig) (N + 1) n
    (PolarisedAbelianScheme.ThetaTypeLocally δ)

/-- Graph coordinates in the two quadratic character spaces after choosing bases.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
Cor. 2.2.4.10–12 (checked against source). -/
def PolarizedGraphCoordinates (a b : ℤ) (u : PELPair[a, b] ℂ) : Prop :=
  ∃ η : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V],
      PointedWeilPairClasses u V ≃ Matrix (Fin sig) (Fin sig) V,
    ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
      [Module ℂᵐᵒᵖ W] [IsCentralScalar ℂ W] (φ : V →ₗ[ℂ] W)
      (v : PointedWeilPairs u V) (w : PointedWeilPairs u W),
      WeilStructure.IsPullback (TrivSqZeroExt.map φ).toRingHom v.1.2 w.1.2 →
        η W w.isoClass = (η V v.isoClass).map φ

end PolarizedGraph

/-- Square-zero coordinates compatible with linear maps of coefficient modules.
Source: the FLT port (2026), theorem
`AlgebraicGeometry.Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`. -/
def NaturalMatrixCoordinates {X : Scheme.{0}} (f : X ⟶ CSpec) (pt : CSpec ⟶ X) (s : ℕ) : Prop :=
  ∃ η : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V], TangentPoints f pt V ≃ Matrix (Fin s) (Fin s) V,
    ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
      [Module ℂᵐᵒᵖ V] [IsCentralScalar ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
      [Module ℂᵐᵒᵖ W] [IsCentralScalar ℂ W] (φ : V →ₗ[ℂ] W) (p : TangentPoints f pt V),
      η W (p.map φ) = (η V p).map φ

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSupport

/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: Theorems/Thm_AlgebraicGeometry_Scheme_exists_tangentPoints_equiv_linearMap_cotangentSpace.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentSupportBasic
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentSupportProofs
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentGraphChecks

/-! # Square-zero points and the marked Weil graph coordinates

The comparison uses the fine-moduli point map, the polarized graph, and the
natural equivalence between square-zero maps and the cotangent dual.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSupport

open HodgeLean.Papers G34PaperHmwc G34PaperModuli
open HodgeLean.Foundations.Library.Families.WeilModuli

local notation "CSpec" => Spec (CommRingCat.of ℂ)

section PointedComparison

variable {O : Type} [CommRing O] {conj : O → O} {sig g N n : ℕ}
  {δ : Fin g → ℕ} [∀ i, NeZero (δ i)] {Y : Scheme.{0}} {f : Y ⟶ CSpec}

local notation "Theta" => PolarisedAbelianScheme.ThetaTypeLocally (N := N) (n := n) δ
local notation "Pair" => WeilPair O conj sig g (N + 1) n Theta
/-- The fine-moduli point map identifies pointed Weil-pair classes with pointed square-zero
maps to the open containing the given point.
Source: Lan (2021), *Arithmetic compactifications of PEL-type Shimura varieties*,
Cor. 1.4.1.12 and §2.2.4 (checked against source). -/
theorem paperOrigin_pointedWeilPairs_equiv (hn : 3 ≤ n)
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ CSpec),
      Pair S → SchemeHomOver s f) (hFine : WeilPair.IsFineModuli O conj sig g (N + 1) n Theta Y f ptK)
    (u : Pair ℂ) (U : Y.Opens) (pt : CSpec ⟶ U.toScheme)
    (hpt : pt ≫ U.ι = (ptK ℂ (𝟙 CSpec) u).1) :
    PointedWeilPairComparison ptK u U pt :=
  paperOrigin_pointedWeilPairs_equiv_aux hn ptK hFine u U pt hpt

end PointedComparison

/-- The polarized graph comparison at the marked G34 origin.
Source: G34 v1.5 §2.1 and Lan (2021), Cor. 2.2.4.10–12 and Thm. 2.2.4.13. -/
theorem paperOrigin_polarizedGraph_equiv {n : ℕ} (hn : 3 ≤ n) (D : MarkedFibres n) :
    let origin : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let u := objPair D.obj D.thetaType D.w origin
    PolarizedGraphCoordinates (-3) 0 u :=
  paperOrigin_polarizedGraph_equiv_aux hn D

/-- Natural square-zero graph coordinates yield a linear equivalence at the rational stalk.
Source: the FLT port, anthropics/fermats-last-theorem (2026), commit 6e837e75,
theorem `AlgebraicGeometry.Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`. -/
theorem cotangentDual_equiv_matrix_of_tangentPoints
    {X : Scheme.{0}} (f : X ⟶ CSpec) (pt : CSpec ⟶ X) (hpt : pt ≫ f = 𝟙 _)
    (s : ℕ) (h : NaturalMatrixCoordinates f pt s) :
    let R := X.presheaf.stalk (pt (IsLocalRing.closedPoint ℂ))
    let k := IsLocalRing.ResidueField R
    Nonempty ((IsLocalRing.CotangentSpace R →ₗ[k] k) ≃ₗ[k] Matrix (Fin s) (Fin s) k) :=
  cotangentDual_equiv_matrix_of_tangentPoints_aux f pt hpt s h

#print axioms paperOrigin_pointedWeilPairs_equiv
#print axioms paperOrigin_polarizedGraph_equiv
#print axioms cotangentDual_equiv_matrix_of_tangentPoints

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliTangentSupport

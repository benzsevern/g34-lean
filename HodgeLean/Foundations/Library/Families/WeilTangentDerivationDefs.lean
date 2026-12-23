module

public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorDefs
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import Mathlib.RingTheory.DualNumber

/-! # Point derivations at the origin of a complex polarised abelian scheme

The vocabulary of the split of `WeilAnalyticGeneratorFieldInputsProofs.exists_tangentComparison_aux`:
the origin of a complex FLT polarised abelian scheme as a complex point, and families of point
derivations at a complex point, one on the sections over every open (zero on the opens that miss the
point), compatible with restriction; and the `ε`-part of the sections pulled back along a
dual-number point. Such a family is a point derivation on the stalk, written
without stalks so that it pairs directly with `Point.evaluate` and main's chart derivatives.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.WeilTangentDerivation

/-- The origin of a complex FLT polarised abelian scheme, as a complex point of `Over.mk X.f`.
Source: FLT at 6e837e75, `GoodReductionJacobian.RelativeGroupLaw.one` (checked against source). -/
def origin {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) : ComplexPoint (Over.mk X.f) :=
  schemeHomOverToOverHom (X.L.one (𝟙 (Spec (CommRingCat.of ℂ))))

/-- A family of point derivations at the complex point `x`: zero over the opens missing `x`; over
every open containing `x` an additive map on sections, zero on the constants, with the Leibniz rule
at `x`; and compatible with restriction between opens containing `x`.
Source: Hartshorne, *Algebraic Geometry* (1977), II Ex. 2.8 (the Zariski tangent space as
derivations of the local ring into the residue field; citation not checked against the text). -/
def IsPointDerivationFamily {Y : Over (Spec (CommRingCat.of ℂ))} (x : ComplexPoint Y)
    (δ : ∀ U : Y.left.Opens, Γ(Y.left, U) → ℂ) : Prop :=
  (∀ U, x ∉ Point.overOpen U → ∀ s, δ U s = 0) ∧
  (∀ U, x ∈ Point.overOpen U → ∀ a b, δ U (a + b) = δ U a + δ U b) ∧
  (∀ U, x ∈ Point.overOpen U → ∀ c : ℂ,
    δ U (Y.hom.appLE ⊤ U (by simp) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) = 0) ∧
  (∀ U, x ∈ Point.overOpen U → ∀ a b,
    δ U (a * b) = Point.evaluate U a x * δ U b + Point.evaluate U b x * δ U a) ∧
  ∀ U V (h : V ≤ U), x ∈ Point.overOpen V → ∀ s,
    δ V (Y.left.presheaf.map (homOfLE h).op s) = δ U s

open scoped Classical in
/-- The `ε`-part of the sections pulled back along a dual-number point `P : Spec ℂ[ε] ⟶ X.A` over
the base: over an open `U` containing the image of the closed point, `P` pulls a section back to
`Γ(Spec ℂ[ε], ⊤) ≅ ℂ[ε]`, and the value is its `ε`-coefficient; over the other opens it is zero.
Source: Mumford, *Abelian Varieties* (1970), §4 (tangent vectors as `k[ε]`-points; citation not
checked against the text); Mathlib `AlgebraicGeometry.Scheme.preimage_eq_top_of_closedPoint_mem`. -/
def tangentDerivation {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (P : SchemeHomOver (CerednikDrinfeld.QM.tangentBase ℂ (RingHom.id ℂ)) X.f)
    (U : X.A.Opens) (s : Γ(X.A, U)) : ℂ :=
  if h : P.1 (IsLocalRing.closedPoint (DualNumber ℂ)) ∈ U then
    ((P.1.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem P.1 h).ge ≫
      (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom) s).snd
  else 0

end HodgeLean.Foundations.Library.Families.WeilTangentDerivation

module

public import HodgeLean.Foundations.Library.Families.WeilModuliDefs
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Lattice representations of group endomorphisms of complex polarised abelian schemes

`LatticeRepresentation Y` records, for an FLT polarised abelian scheme `Y` over `ℂ`, integral
matrices for its group endomorphisms in a basis of a lattice: the identity goes to `1`,
composition to the matrix product, the pointwise group-law sum to the matrix sum, the map is
injective, and two endomorphisms that agree on the `N`-torsion complex points have matrices that
agree modulo `N`. On main the analytic representation of `AbelianEnd X` for
`X : Over (Spec ℂ)` with `GrpObj`, integral, smooth and projective is
`HodgeLean.Adapters.gagaw_spec_analyticRepresentation_range`, and the lattice basis is
`complexExponentialLatticeBasis`; this structure is its coordinate form for FLT schemes, whose
`Over.mk Y.f` does not yet carry the integral and projective instances. -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open Matrix

namespace HodgeLean.Foundations.Library.Families.ComplexLatticeRepresentation

/-- An endomorphism over the base that respects the group law on all points.
Source: FLT, anthropics/fermats-last-theorem at 6e837e75 (2026), the field `act_hom` of
`CerednikDrinfeld.QM.LatticeAction` (checked against source in W2-D). -/
def IsGroupEnd {g d n : ℕ} {S : Type} [CommRing S] (Y : PolarisedAbelianScheme g d n S)
    (e : Y.A ⟶ Y.A) : Prop :=
  ∃ he : e ≫ Y.f = Y.f, ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S))
    (P Q : SchemeHomOver t Y.f),
    pushPt e he (Y.L.mul t P Q) = Y.L.mul t (pushPt e he P) (pushPt e he Q)

/-- The rational representation of the group endomorphisms of a complex polarised abelian scheme in
a basis of its period lattice, with the torsion comparison `A[N](ℂ) = N⁻¹Λ/Λ`. Source:
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.2 (analytic and rational
representations) and §1.1 (torsion points as `N⁻¹Λ/Λ`), citation not checked against the text. -/
structure LatticeRepresentation {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) where
  rank : ℕ
  rep : (Y.A ⟶ Y.A) → Matrix (Fin rank) (Fin rank) ℤ
  rep_id : rep (𝟙 Y.A) = 1
  rep_comp : ∀ e e' : Y.A ⟶ Y.A, IsGroupEnd Y e → IsGroupEnd Y e' → rep (e ≫ e') = rep e' * rep e
  rep_add : ∀ (e₁ e₂ e₃ : Y.A ⟶ Y.A) (h₁ : e₁ ≫ Y.f = Y.f) (h₂ : e₂ ≫ Y.f = Y.f)
    (h₃ : e₃ ≫ Y.f = Y.f), IsGroupEnd Y e₁ → IsGroupEnd Y e₂ →
    (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of ℂ)) (P : SchemeHomOver t Y.f),
      pushPt e₃ h₃ P = Y.L.mul t (pushPt e₁ h₁ P) (pushPt e₂ h₂ P)) →
    rep e₃ = rep e₁ + rep e₂
  rep_injective : ∀ e e' : Y.A ⟶ Y.A, IsGroupEnd Y e → IsGroupEnd Y e' → rep e = rep e' → e = e'
  rep_torsion : ∀ (N : ℕ) (e e' : Y.A ⟶ Y.A), IsGroupEnd Y e → IsGroupEnd Y e' →
    (∀ a : Y.L.torsionSubset (𝟙 (Spec (CommRingCat.of ℂ))) N, a.1.1 ≫ e = a.1.1 ≫ e') →
    ∀ i j, (N : ℤ) ∣ (rep e - rep e') i j

/-- A positive definite metric on the lattice for which every Rosati-compatible family of group
endomorphisms acts through its Rosati adjoints. Source: Birkenhake–Lange, *Complex Abelian
Varieties*, 2nd ed. (2004), §5.1 (the Rosati involution is the adjoint for the positive Hermitian
form of the polarisation), citation not checked against the text. -/
def IsRosatiMetric {g d n : ℕ} {Y : PolarisedAbelianScheme g d n ℂ} (R : LatticeRepresentation Y)
    (B : Matrix (Fin R.rank) (Fin R.rank) ℝ) : Prop :=
  B.PosDef ∧ ∀ (I : Type) (ι : I → (Y.A ⟶ Y.A)) (hι : ∀ b, ι b ≫ Y.f = Y.f) (st : I → I),
    Polarisation.RosatiCompatible Y.f Y.L Y.pol ι hι st → (∀ b, IsGroupEnd Y (ι b)) →
      ∀ b, B * (R.rep (ι b)).map (Int.cast : ℤ → ℝ) =
        ((R.rep (ι (st b))).map (Int.cast : ℤ → ℝ))ᵀ * B

end HodgeLean.Foundations.Library.Families.ComplexLatticeRepresentation

end

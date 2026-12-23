module

public import HodgeLean.Foundations.Library.Families.SatisfyingGluedFamily

/-! # The chosen glued group law on the affine pieces
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
open HodgeLean.Foundations.Library.Families.SatisfyingUniversalFamily
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.IsFineModuli

/-- Multiplication in the chosen glued abelian scheme restricts to each piece's FLT
multiplication, transported from the affine spectrum to the open by `isoSpec`.
Source: G34 v1.5, §2.1 `subsec:moduli`, TeX 149–151 (checked against source),
and FLT port at 6e837e75, `RelativeGroupLaw.grpObjOverMk` (checked against source
in `SatisfyingUniversalFamilyGroup`), and `AffineLocalAbelianData.exists_grpObj`. -/
theorem gluedFamily_mul_on_affinePiece_aux {g d n : ℕ} (hn : 3 ≤ n)
    {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (hQ : ∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {𝒪 : Type} [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪)) {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of 𝒪)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM}
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt)
    (U : M.affineOpens) :
    let D := affineLocalAbelianData hn hQ hn' hM
    let A := hM.gluedFamily hn hQ hn'
    letI : GrpObj A.total := A.group
    letI : GrpObj (Over.mk (D.glue.natTrans.app U)) := D.group U
    let j := colimit.ι D.glue.functor U
    let h := (D.glue.isPullback_natTrans_ι_toBase U).w
    (μ[Over.mk (D.glue.natTrans.app U)]).left ≫ j =
      pullback.map _ _ _ _ j j U.1.ι h h ≫ (μ[A.total]).left := by
  exact (affineLocalAbelianData hn hQ hn' hM).exists_grpObj.choose_spec.2 U

#print axioms gluedFamily_mul_on_affinePiece_aux

end AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.IsFineModuli

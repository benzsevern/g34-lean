module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawEndDegree
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Foundations.Library.Families.WeilModuliU2RRIsogenySteps
public import HodgeLean.Foundations.Library.Families.WeilModuliU2RRPreimageSteps
public import HodgeLean.Foundations.Library.Families.WeilModuliU2RRKernelSteps

@[expose] public section

/-! # U2 (W2-A2), Riemann-Roch step: the degree of a preimage under an endomorphism, body

Body of the statement `WeilModuli.finrank_preimage_eq_endDegree_mul`. It is the input of the Weil Riemann-Roch
identity `WeilModuli.weilStructure_geomFibreH0Finrank_sq_eq_of_isAlgClosed`, whose body is assembled from it in
`WeilModuliU2RRSteps.lean`.

- `finrank_preimage_eq_endDegree_mul_aux`: on an abelian variety over an algebraically closed field, for a group
  endomorphism `α` and a finite closed subscheme `Z`, a finite closed subscheme `Z'` with the points of `α⁻¹(Z)` has
  rank `deg α · rank Z`. Its body is built: the assembly
  `WeilModuliU2RRPreimageSteps.finrank_preimage_eq_endDegree_mul_of_steps` applied to the built isogeny case
  `WeilModuliU2RRIsogenySteps.flat_of_isFinite_endKerStr` and the built non-isogeny case
  `WeilModuliU2RRKernelSteps.isEmpty_of_not_isFinite_endKerStr_of_section`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuliU2RRProofs

/-- Body of `WeilModuli.finrank_preimage_eq_endDegree_mul`: the assembly
`WeilModuliU2RRPreimageSteps.finrank_preimage_eq_endDegree_mul_of_steps` applied to the isogeny case
`WeilModuliU2RRIsogenySteps.flat_of_isFinite_endKerStr` and the non-isogeny case
`WeilModuliU2RRKernelSteps.isEmpty_of_not_isFinite_endKerStr_of_section`.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), Grundlehren 302, §1.2 (the degree of a
homomorphism is the order of its kernel when finite and `0` otherwise, and `deg (f' ∘ f) = deg f · deg f'` for
surjective `f`; checked against source); Mumford, Abelian Varieties, 2nd ed. (1974), §4 (an isogeny is finite and
flat, of degree the rank of its kernel; citation not checked against the text). -/
theorem finrank_preimage_eq_endDegree_mul_aux
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    (α : A ⟶ A) (hα : α ≫ f = f)
    (hαhom : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t f),
      pushPt α hα (L.mul t P Q) = L.mul t (pushPt α hα P) (pushPt α hα Q))
    {Z Z' : Scheme.{0}} (κ : Z ⟶ A) (hκ : IsClosedImmersion κ) (hκf : IsFinite (κ ≫ f))
    (κ' : Z' ⟶ A) (hκ' : IsClosedImmersion κ') (hκ'f : IsFinite (κ' ≫ f))
    (hrep : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
        (x : SchemeHomOver t f),
      (∃ y : Spec (CommRingCat.of R) ⟶ Z', y ≫ κ' = x.1) ↔
        ∃ y : Spec (CommRingCat.of R) ⟶ Z, y ≫ κ = (pushPt α hα x).1) :
    (κ' ≫ f).finrank (IsLocalRing.closedPoint k) =
      L.endDegree ⟨α, hα⟩ * (κ ≫ f).finrank (IsLocalRing.closedPoint k) :=
  HodgeLean.Foundations.Library.Families.WeilModuliU2RRPreimageSteps.finrank_preimage_eq_endDegree_mul_of_steps k f L hA
    α hα hαhom κ hκ hκf κ' hκ' hκ'f hrep
    (fun hfin => HodgeLean.Foundations.Library.Families.WeilModuliU2RRIsogenySteps.flat_of_isFinite_endKerStr k f L hA α
      hα hαhom hfin)
    (fun hfin => HodgeLean.Foundations.Library.Families.WeilModuliU2RRKernelSteps.isEmpty_of_not_isFinite_endKerStr_of_section
      k f L hA α hα hαhom hfin κ κ' hrep)

end HodgeLean.Foundations.Library.Families.WeilModuliU2RRProofs

end

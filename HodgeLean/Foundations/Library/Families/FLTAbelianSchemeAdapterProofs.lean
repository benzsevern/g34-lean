module
-- shake: keep-all

public import HodgeLean.Foundations.Program.FoundationVocabDefs
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_RelativeGroupLawGrpObj
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_abelianSchemePropertyBundle_fibreStr

@[expose] public section

/-! # FLT abelian-scheme bundles as relative abelian schemes: proofs (H-mod unit A2-0)

Bodies of the two statements of `FLTAbelianSchemeAdapter`. Geometric integrality over a ring is the
fibrewise criterion `GeometricallyIntegral.iff_geometricallyIntegral_fiber` applied to the ported
FLT theorems `abelianSchemePropertyBundle_fibreStr` (the bundle restricts to every fibre) and
`AbelianSchemePropertyBundle.geometricallyIntegral` (the field case). Commutativity of the Yoneda
group object is the ported equivalence `RelativeGroupLaw.isCommMonObj_grpObjOverMk_iff_mul_comm`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.FLTAbelianSchemeAdapterProofs

theorem geometricallyIntegral_of_ring_aux {S : Type} [CommRing S]
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (hA : AbelianSchemePropertyBundle S f) :
    GeometricallyIntegral f := by
  rw [GeometricallyIntegral.iff_geometricallyIntegral_fiber]
  intro s
  exact (abelianSchemePropertyBundle_fibreStr hA s).geometricallyIntegral

theorem isCommMonObj_grpObjOverMk_aux {S : Type} [CommRing S] {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f) (hc : L.IsCommutative) :
    letI := L.grpObjOverMk; IsCommMonObj (Over.mk f) :=
  L.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr fun t x y => hc t x y

end HodgeLean.Foundations.Library.Families.FLTAbelianSchemeAdapterProofs

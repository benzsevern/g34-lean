module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeLean.Foundations.Library.AlgebraicGeometry.RelativeGroupLawKernelFiniteEtale
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerTorsion
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_coe_nsmul_eq_comp_schemeNsmul
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Finite étaleness of the relative polarization stabilizer -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerEtale

private theorem nsmul_eq_nsmulPt {g d n : ℕ} {B : Type} [CommRing B]
    (X : PolarisedAbelianScheme g d n B) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
    (x : SchemeHomOver t X.f) (m : ℕ) : X.L.nsmul t m x = nsmulPt X.L t m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change X.L.mul t (X.L.nsmul t m x) x = X.L.mul t (nsmulPt X.L t m x) x
    rw [ih]

/-- A closed subscheme of the invertible multiplication kernel is finite. Over
the Noetherian affine base, formal unramifiedness and the square-zero lifting
property on global sections then give étaleness. -/
public theorem isFinite_etale_of_stabilizer_torsion {g d n : ℕ} {B : Type}
    [CommRing B] [IsNoetherianRing B] (X : PolarisedAbelianScheme g d n B)
    (hd : IsUnit (d : B)) {K : Scheme.{0}} (i : K ⟶ X.A) (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t X.f),
      (∃ k : T ⟶ K, k ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x)
    (htorsion : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t X.f), X.L.IsInStabilizer X.pol t x →
      nsmulPt X.L t (d ^ 2) x = X.L.one t)
    (hunramified : FormallyUnramified (i ≫ X.f))
    (hlift : (i ≫ X.f).appTop.hom.FormallySmooth) :
    IsFinite (i ≫ X.f) ∧ Etale (i ≫ X.f) := by
  have hunit : IsUnit ((d ^ 2 : ℕ) : B) := by
    rw [Nat.cast_pow]
    exact hd.pow 2
  letI : IsFinite (X.L.schemeKerStr (d ^ 2)) :=
    (RelativeGroupLawKernelFiniteEtale.isFinite_etale_schemeKerStr
      X.L X.comm X.bundle (d ^ 2) hunit).1
  let e := (X.L.one (𝟙 (Spec (CommRingCat.of B)))).1
  letI : IsClosedImmersion e := RelativeGroupLawKernelFiniteEtale.isClosedImmersion_one X.L X.bundle
  let x : SchemeHomOver (i ≫ X.f) X.f := ⟨i, rfl⟩
  have hx := htorsion (i ≫ X.f) x ((hrep (i ≫ X.f) x).mp ⟨𝟙 K, Category.id_comp i⟩)
  have w : i ≫ X.L.schemeNsmul (d ^ 2) = (i ≫ X.f) ≫ e := calc
    _ = (X.L.nsmul (i ≫ X.f) (d ^ 2) x).1 :=
      (X.L.coe_nsmul_eq_comp_schemeNsmul (i ≫ X.f) (d ^ 2) x).symm
    _ = (X.L.one (i ≫ X.f)).1 := congrArg Subtype.val ((nsmul_eq_nsmulPt X _ x _).trans hx)
    _ = _ := (congrArg Subtype.val
      (X.L.one_natural (𝟙 _) (i ≫ X.f) (i ≫ X.f) (Category.comp_id _))).symm
  let j : K ⟶ X.L.schemeKer (d ^ 2) := pullback.lift i (i ≫ X.f) w
  have hfirst : j ≫ pullback.fst (X.L.schemeNsmul (d ^ 2)) e = i :=
    pullback.lift_fst _ _ _
  letI : IsClosedImmersion (j ≫ pullback.fst (X.L.schemeNsmul (d ^ 2)) e) := by
    rwa [hfirst]
  letI : IsClosedImmersion j :=
    IsClosedImmersion.of_comp_isClosedImmersion j (pullback.fst (X.L.schemeNsmul (d ^ 2)) e)
  have hsecond : j ≫ X.L.schemeKerStr (d ^ 2) = i ≫ X.f := pullback.lift_snd _ _ _
  haveI hfinite : IsFinite (i ≫ X.f) := by
    rw [← hsecond]
    infer_instance
  haveI : IsAffine K := isAffine_of_isAffineHom (i ≫ X.f)
  refine ⟨hfinite, ?_⟩
  rw [HasRingHomProperty.iff_of_isAffine (P := @Etale),
    RingHom.etale_iff_formallyUnramified_and_smooth, RingHom.smooth_def]
  exact ⟨HasRingHomProperty.appTop (P := @FormallyUnramified) _ hunramified, hlift,
    HasRingHomProperty.appTop (P := @LocallyOfFinitePresentation) _ inferInstance⟩

#print axioms isFinite_etale_of_stabilizer_torsion

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerEtale

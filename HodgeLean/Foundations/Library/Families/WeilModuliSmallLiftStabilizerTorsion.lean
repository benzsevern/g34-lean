module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerTorsionProofs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_bijective_appTop_pullback_snd_of_forall_bijective_algebraMap_sections
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_bijective_algebraMap_sections_pullback
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral_of_commRing
import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isClosedImmersion_forall_iff_isInStabilizer

/-! # Rank annihilation for the relative polarization stabilizer

The relative polarization kernel reduces stabilizer torsion to Deligne's theorem
for finite flat commutative group schemes. The statements apply over Noetherian
bases and impose no invertibility condition on the rank.
-/

open AlgebraicGeometry CategoryTheory CerednikDrinfeld.QM
  GoodReductionJacobian NeronModelInfra

universe u

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerTorsion

/-- The translation stabilizer of the polarizing line is represented by a closed subscheme.
Source: FLT (2026), commit `6e837e75`,
`GoodReductionJacobian.RelativeGroupLaw.exists_isClosedImmersion_forall_iff_isInStabilizer`. -/
public theorem exists_closed_polarisation_stabilizer {g d n : ℕ} {B : Type}
    [CommRing B] [IsNoetherianRing B] (X : PolarisedAbelianScheme g d n B) :
    ∃ (K : Scheme.{0}) (i : K ⟶ X.A), IsClosedImmersion i ∧
      ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t X.f),
        (∃ k : T ⟶ K, k ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x := by
  letI : IsProper X.f := X.bundle.proper
  letI : Smooth X.f := X.bundle.smooth
  letI : GeometricallyIntegral X.f := X.bundle.geometricallyIntegral_of_commRing
  refine X.L.exists_isClosedImmersion_forall_iff_isInStabilizer ?_ X.pol X.pol_isInvertible
  intro C _ _
  exact bijective_appTop_pullback_snd_of_forall_bijective_algebraMap_sections B X.f
    X.bundle.bijective_algebraMap_sections_pullback _

/-- A closed representative of the stabilizer inherits the ambient commutative group law.
Source: Lan, *Arithmetic Compactifications* (2021 revision), Construction 1.3.2.7,
for the polarization homomorphism whose kernel inherits the group law. -/
public theorem exists_relativeGroupLaw_of_polarisation_stabilizer {g d n : ℕ} {B : Type}
    [CommRing B] (X : PolarisedAbelianScheme g d n B) {K : Scheme.{0}}
    (i : K ⟶ X.A) (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t X.f),
      (∃ k : T ⟶ K, k ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x) :
    ∃ G : RelativeGroupLaw B (i ≫ X.f), G.IsCommutative ∧
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
        (x y : SchemeHomOver t (i ≫ X.f)),
        (G.mul t x y).1 ≫ i = (X.L.mul t
          ⟨x.1 ≫ i, (Category.assoc _ _ _).trans x.2⟩
          ⟨y.1 ≫ i, (Category.assoc _ _ _).trans y.2⟩).1) ∧
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)), (G.one t).1 ≫ i = (X.L.one t).1) :=
  exists_relativeGroupLaw_of_polarisation_stabilizer_aux X i hi hrep

/-- Deligne's annihilation theorem on test points of a finite flat commutative group scheme.
Source: Deligne's theorem in Tate and Oort, *Group schemes of prime order*,
Ann. Sci. École Norm. Sup., 4th series, 3 (1970), §1, pp. 4–5. -/
public theorem nsmulPt_eq_one_of_finite_flat_rank {B : Type u}
    [CommRing B] [IsNoetherianRing B] {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of B)}
    (G : RelativeGroupLaw B f) (hcomm : G.IsCommutative) (hfinite : IsFinite f) (hflat : Flat f)
    (m : ℕ) (hrank : ∀ s, f.finrank s = m) (t : T ⟶ Spec (CommRingCat.of B))
    (x : SchemeHomOver t f) : nsmulPt G t m x = G.one t :=
  nsmulPt_eq_one_of_finite_flat_rank_aux G hcomm hfinite hflat m hrank t x

private theorem nsmul_eq_nsmulPt {B : Type} [CommRing B] {A T : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t f) (m : ℕ) :
    L.nsmul t m x = nsmulPt L t m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change L.mul t (L.nsmul t m x) x = L.mul t (nsmulPt L t m x) x
    rw [ih]

/-- Annihilation of the universal point pulls back along every factorization through it. -/
public theorem nsmulPt_eq_one_of_universal_stabilizer {B : Type} [CommRing B]
    {A K T : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of B)} (L : RelativeGroupLaw B f)
    (i : K ⟶ A) (m : ℕ)
    (h : nsmulPt L (i ≫ f) m (⟨i, rfl⟩ : SchemeHomOver (i ≫ f) f) = L.one (i ≫ f))
    (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t f)
    (k : T ⟶ K) (hk : k ≫ i = x.1) :
    nsmulPt L t m x = L.one t := by
  have hkt : k ≫ (i ≫ f) = t := by rw [← Category.assoc, hk, x.2]
  let u : SchemeHomOver (i ≫ f) f := ⟨i, rfl⟩
  have hx : schemeHomOverComp k hkt u = x := Subtype.ext hk
  calc
    nsmulPt L t m x = L.nsmul t m x := (nsmul_eq_nsmulPt L t x m).symm
    _ = schemeHomOverComp k hkt (L.nsmul (i ≫ f) m u) := by
      rw [L.nsmul_natural, hx]
    _ = schemeHomOverComp k hkt (L.one (i ≫ f)) := by
      rw [nsmul_eq_nsmulPt, h]
    _ = L.one t := L.one_natural (i ≫ f) t k hkt

#print axioms exists_closed_polarisation_stabilizer
#print axioms nsmulPt_eq_one_of_universal_stabilizer
#print axioms exists_relativeGroupLaw_of_polarisation_stabilizer
#print axioms nsmulPt_eq_one_of_finite_flat_rank

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftStabilizerTorsion

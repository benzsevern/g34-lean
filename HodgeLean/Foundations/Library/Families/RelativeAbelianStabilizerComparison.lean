module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawKernel
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerComparisonProofs

/-! # Finite étale comparison with the multiplication kernel

Infinitesimal cancellation and geometric torsion imply that the closed stabilizer
agrees with its intersection with the multiplication kernel when the degree is a unit.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open GoodReductionJacobian NeronModelInfra CerednikDrinfeld.QM

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerComparison

/-- The closed intersection with the multiplication kernel is finite étale.
Source: Stacks Project (2026), Theorem 41.16.1 (Tag 025K), for infinitesimal lifting. -/
public theorem isFinite_etale_stabilizer_inter_torsion
    {g d n : ℕ} {B : Type}
    [CommRing B] [IsNoetherianRing B] (X : PolarisedAbelianScheme g d n B)
    (hd : IsUnit (d : B)) {K : Scheme.{0}} (i : K ⟶ X.A) (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t X.f),
      (∃ j : T ⟶ K, j ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x) :
    let e := (X.L.one (𝟙 (Spec (CommRingCat.of B)))).1
    let j := pullback.fst (X.L.schemeNsmul (d ^ 2)) e
    let p := pullback.fst i j ≫ i ≫ X.f
    IsFinite p ∧ Etale p :=
  isFinite_etale_stabilizer_inter_torsion_aux X hd i hi hrep

/-- The torsion intersection includes into the stabilizer by an isomorphism.
Source: Stacks Project (2026), Lemma 10.39.12 (Tag 00HL), for exactness under flat base change,
and Lemma 10.20.1 (Tag 00DV), for Nakayama's lemma. -/
public theorem isIso_stabilizer_inter_torsion_inclusion
    {g d n : ℕ} {B : Type}
    [CommRing B] [IsNoetherianRing B] (X : PolarisedAbelianScheme g d n B)
    (hd : IsUnit (d : B)) {K : Scheme.{0}} (i : K ⟶ X.A) (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t X.f),
      (∃ j : T ⟶ K, j ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x) :
    let e := (X.L.one (𝟙 (Spec (CommRingCat.of B)))).1
    let j := pullback.fst (X.L.schemeNsmul (d ^ 2)) e
    IsIso (pullback.fst i j) :=
  isIso_stabilizer_inter_torsion_inclusion_aux X hd i hi hrep

/-- Torsion and formal lifting for the closed stabilizer follow from the isomorphism
with its finite étale torsion intersection.
Source: Stacks Project (2026), Theorem 41.16.1 (Tag 025K), for infinitesimal lifting.
Source: Lan, *Arithmetic Compactifications* (2021 revision), Cor. 1.3.1.12
(checked against source), for the finite locally free polarization kernel. -/
public theorem stabilizer_torsion_and_formal_lifting
    {g d n : ℕ} {B : Type}
    [CommRing B] [IsNoetherianRing B] (X : PolarisedAbelianScheme g d n B)
    (hd : IsUnit (d : B)) {K : Scheme.{0}} (i : K ⟶ X.A) (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t X.f),
      (∃ j : T ⟶ K, j ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x) :
    (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B)) (x : SchemeHomOver t X.f),
      X.L.IsInStabilizer X.pol t x → nsmulPt X.L t (d ^ 2) x = X.L.one t) ∧
    FormallyUnramified (i ≫ X.f) ∧ (i ≫ X.f).appTop.hom.FormallySmooth :=
  stabilizer_torsion_and_formal_lifting_aux X hd i hi hrep

#print axioms isFinite_etale_stabilizer_inter_torsion
#print axioms isIso_stabilizer_inter_torsion_inclusion
#print axioms stabilizer_torsion_and_formal_lifting

end HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerComparison

module

public import HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputsProofs
public import HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputsS3Proofs
public import HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputsS7Proofs

/-! # One-step inputs to the Unit 10 matching retwist

The line half of the joint lift needs a cover trivialising the line, lift covers,
the complex closed fibre with its translation coordinates, the lifted addition,
the conjugate generator, the Mumford Čech data and the Rosati identity on the
closed fibre. Each is stated here as a separate input (S1–S13). -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputs

open AbelianDeformGluing (LiftAtlas MarkedSmoothLift)
open AbelianDeformLineTwist (LiftCover)
open AbelianDeformTwistHandoff (TwistClosedFibre markedTwistMumfordThickening)
open AbelianDeformPolarisation (TranslationCocycle tangentPoint)
open AbelianDeformLine (IdealCechPullback)
open AbelianDeformMorphism (MarkedMorphism)
open AbelianDeformRosati (MumfordCechData ReducingEndomorphism onLeftFactor onRightFactor)
open PolarisedAbelianSchemeOfGrpObj (IsAmpleBySections)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)

/-- S1. A finite affine atlas with smooth chart lifts and overlap identifications
whose cover also trivialises a prescribed invertible sheaf, presented by a unit
cocycle on the same cover.
Consumer: `exists_group_generator_line_lift_of_smallExtension_aux` (the atlas cover
of the joint lift) and the line binders of `exists_matching_retwist_with_line_lift`.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (trivialising atlas). -/
theorem exists_liftAtlas_transitions_lineCocycle_of_squareZero
    {R' R : Type u} [CommRing R'] [CommRing R] (π : R' →+* R)
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [QuasiCompact f]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) :
    ∃ (K : X.OrderedAffineCover) (A : LiftAtlas π f K) (g : Scheme.Modules.UnitCocycle K.U),
      Nonempty A.Transitions ∧ Nonempty (Scheme.Modules.glueOfCocycle g ≅ L) :=
  exists_liftAtlas_transitions_lineCocycle_of_squareZero_aux π hπ hI f L hL

/-- S2. A marked lift realizing descent transitions carries a lift cover whose
charts are the realizing open immersions.
Consumer: `exists_compatible_twist_coordinates` and `line_lift_obstruction_twist`
(both lift covers), inside `exists_matching_retwist_with_line_lift_aux`.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (lift cover). -/
theorem exists_liftCover_of_realizes
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    (A : LiftAtlas π f K) (e : A.Transitions) (L : MarkedSmoothLift f π) (hL : e.Realizes L) :
    ∃ B : LiftCover A L, B.Realizes e :=
  exists_liftCover_of_realizes_aux hπ hI A e L hL

/-- S3. The complex closed fibre of an abelian scheme with a group-endomorphism
generator: the base-changed group law, the reducing generator with its
degree-one and tangent actions, and the addition square.
Consumer: `exists_compatible_twist_coordinates` (`P`, `hMon`, `hcomm`, `hadd₀`), inside
`exists_matching_retwist_with_line_lift_aux`.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (closed fibre). -/
theorem exists_twistClosedFibre
    {R : Type} [CommRing R] (ρ : R →+* ℂ)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (j : Over.mk f ⟶ Over.mk f) (hj : letI := G.grpObjOverMk; IsMonHom j)
    (K : X.OrderedAffineCover) :
    ∃ P : TwistClosedFibre ρ f j.left K,
      (letI := P.group.grpObjOverMk; IsMonHom (Over.homMk P.generator.left (Over.w P.generator) :
          Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom)) ∧
      P.group.IsCommutative ∧
      pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
          σ[ρ] P.square.w.symm P.square.w.symm ≫ Polarisation.addMor f G =
        Polarisation.addMor P.fibre.hom P.group ≫ P.reduction :=
  exists_twistClosedFibre_aux ρ f G hcomm hA j hj K

/-- S4. The pullback of a unit cocycle to the closed fibre presents the pulled-back
line and carries the Čech coordinates of its infinitesimal translations.
Consumer: `exists_compatible_twist_coordinates` (`g₀`, `hg₀`, `C`) and, through `C`,
`polarisation_tangent_equiv_H1`, inside `exists_matching_retwist_with_line_lift_aux`.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (logarithmic derivative). -/
theorem exists_translationCocycle
    {R : Type} [CommRing R] {ρ : R →+* ℂ}
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (P : TwistClosedFibre ρ f j K) (g : Scheme.Modules.UnitCocycle K.U) :
    ∃ g₀ : Scheme.Modules.UnitCocycle P.cover.U,
      Nonempty (Scheme.Modules.glueOfCocycle g₀ ≅
        (Scheme.Modules.pullback P.reduction).obj (Scheme.Modules.glueOfCocycle g)) ∧
      Nonempty (TranslationCocycle P.fibre P.group g₀) :=
  exists_translationCocycle_aux P g

/-- S5. On a proper marked lift of an abelian scheme over a small Artinian
extension, a commutative group law lifts with its addition morphism
compatible with the marking.
Consumer: `markedTwistMumfordThickening` (`G'`, `hadd`) in
`exists_compatible_twist_coordinates`, inside `exists_matching_retwist_with_line_lift_aux`.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (lifted addition). -/
theorem exists_liftedGroupLaw_addMor
    {R' R : Type} [CommRing R'] [IsLocalRing R'] [IsArtinianRing R'] [CommRing R] [Nontrivial R]
    (π : R' →+* R) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker π * IsLocalRing.maximalIdeal R' = ⊥)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (L₁ : MarkedSmoothLift f π) (hp₁ : IsProper L₁.g) :
    ∃ G' : RelativeGroupLaw R' L₁.g, G'.IsCommutative ∧
      pullback.map f f L₁.g L₁.g L₁.reduction L₁.reduction
          σ[π] L₁.pullback.w.symm L₁.pullback.w.symm ≫
        Polarisation.addMor L₁.g G' = Polarisation.addMor f G ≫ L₁.reduction :=
  exists_liftedGroupLaw_addMor_aux π hπ hsmall f G hcomm hA L₁ hp₁

/-- S6. A generator lifted on the marked lift, and its conjugate `b − j` formed
with the lifted group law, are reducing endomorphisms of the Mumford square.
Consumer: `exists_compatible_twist_coordinates` (`jLift`, `jConj`, `hjLift`, `hjConj`) and
`line_lift_obstruction_mem_mixedWedge`, inside `exists_matching_retwist_with_line_lift_aux`.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (conjugate generator). -/
theorem exists_conjugate_reducingEndomorphism
    {R' R : Type} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (L₁ : MarkedSmoothLift f π) (G' : RelativeGroupLaw R' L₁.g)
    (hadd : pullback.map f f L₁.g L₁.g L₁.reduction L₁.reduction
        σ[π] L₁.pullback.w.symm L₁.pullback.w.symm ≫
        Polarisation.addMor L₁.g G' = Polarisation.addMor f G ≫ L₁.reduction)
    (j : Over.mk f ⟶ Over.mk f) (φ : MarkedMorphism j.left L₁ L₁) (b : ℤ) :
    ∃ jLift jConj : ReducingEndomorphism (markedTwistMumfordThickening L₁ G G' hadd),
      jLift.original = j.left ∧
        (letI := G.grpObjOverMk; jConj.original = ((𝟙 (Over.mk f)) ^ b * j⁻¹).left) :=
  exists_conjugate_reducingEndomorphism_aux G L₁ G' hadd j φ b

/-- S7. Covers of the lifted fibre square carrying the Mumford Čech pullbacks, the
pullbacks along the generator and its conjugate on one factor, and a unit cocycle
of the Mumford bundle on the reduced square.
Consumer: `exists_compatible_twist_coordinates` (`D₉`, `Pj`, `Pconj`) and
`line_lift_obstruction_mem_mixedWedge` (`D`, `F`, `FConj`, `hQ`, the bundle defect),
inside `exists_matching_retwist_with_line_lift_aux`.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (Mumford Čech data). -/
theorem exists_mumfordCechData
    {R' R : Type} [CommRing R'] [CommRing R] {π : R' →+* R}
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
    {A : LiftAtlas π f K}
    (G : RelativeGroupLaw R f) (L₁ : MarkedSmoothLift f π) (hp₁ : IsProper L₁.g)
    (G' : RelativeGroupLaw R' L₁.g)
    (hadd : pullback.map f f L₁.g L₁.g L₁.reduction L₁.reduction
        σ[π] L₁.pullback.w.symm L₁.pullback.w.symm ≫
        Polarisation.addMor L₁.g G' = Polarisation.addMor f G ≫ L₁.reduction)
    (B : LiftCover A L₁)
    (jLift jConj : ReducingEndomorphism (markedTwistMumfordThickening L₁ G G' hadd))
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) :
    let S := markedTwistMumfordThickening L₁ G G' hadd
    ∃ (Kprod Kref : (pullback L₁.g L₁.g).OrderedAffineCover)
      (_ : MumfordCechData S B.cover Kprod)
      (_ : IdealCechPullback S.productReduction S.productReduction
        (onRightFactor L₁.g jLift.lifted jLift.lifted_over) Kprod Kref)
      (_ : IdealCechPullback S.productReduction S.productReduction
        (onLeftFactor L₁.g jConj.lifted jConj.lifted_over) Kprod Kref)
      (gM : Scheme.Modules.UnitCocycle (fun a => S.productReduction ⁻¹ᵁ Kprod.U a)),
      (∀ a b, IsAffineOpen (Kref.U a ⊓ Kref.U b)) ∧
        Nonempty (Scheme.Modules.glueOfCocycle gM ≅ Polarisation.mumfordBundle f G L) :=
  exists_mumfordCechData_aux G L₁ hp₁ G' hadd B jLift jConj L hL

/-- S8. The Rosati comparison of the Mumford bundle over the base restricts to the complex closed
fibre, for the reducing generator and its conjugate `b − j`. Consumer:
`polarisation_tangent_intertwines_conjugate_on_cover` (`hRosati`, which gives the character exchange
`hκ` of the matching twist), inside `exists_matching_retwist_with_line_lift_aux`. Source: G34 v1.5
§2.1 (moduli setting, checked against source) (Rosati identity on the closed fibre). -/
theorem rosatiCompatible_closedFibre_of_locIsoOnBase
    {R : Type} [CommRing R] (ρ : R →+* ℂ)
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (L : X.Modules)
    (hL : Scheme.Modules.IsInvertible L)
    (j jConj : Over.mk f ⟶ Over.mk f) (b : ℤ)
    (hconj : letI := G.grpObjOverMk; jConj = (𝟙 (Over.mk f)) ^ b * j⁻¹)
    (hRosati : Polarisation.LocIsoOnBase (pullback.fst f f ≫ f)
      ((Scheme.Modules.pullback (onRightFactor f j.left (Over.w j))).obj
        (Polarisation.mumfordBundle f G L))
      ((Scheme.Modules.pullback (onLeftFactor f jConj.left (Over.w jConj))).obj
        (Polarisation.mumfordBundle f G L)))
    {K : X.OrderedAffineCover} (P : TwistClosedFibre ρ f j.left K)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[ρ] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction) :
    letI := P.group.grpObjOverMk
    let gen : Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom :=
      Over.homMk P.generator.left (Over.w P.generator)
    let conj := (𝟙 (Over.mk P.fibre.hom)) ^ b * gen⁻¹
    Polarisation.RosatiCompatible P.fibre.hom P.group ((Scheme.Modules.pullback P.reduction).obj L)
      (fun c : Bool => (cond c gen conj).left) (fun c => Over.w (cond c gen conj)) not :=
  rosatiCompatible_closedFibre_of_locIsoOnBase_aux ρ G hcomm L hL j jConj b hconj hRosati P hadd₀

/-- S9. The reduction of a marked smooth lift over a square-zero extension has a
square-zero ideal sheaf.
Consumer: `line_lift_obstruction_eq_zero_iff` and `line_lift_obstruction_mem_mixedWedge`
(`hI`) on the old and the retwisted lift, inside `exists_matching_retwist_with_line_lift_aux`.
Source: Stacks Project (2026), Lemma 26.17.6, Tag 01JU (base change of a closed immersion;
its ideal is the inverse image ideal) (citation not checked against the text), through
`ClosedImmersionSquareZeroBaseChange.isClosedImmersion_and_ker_mul_self_of_isPullback` applied
to `L.pullback`. Setting: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem markedSmoothLift_reduction_ker_mul_self
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} (L : MarkedSmoothLift f π) :
    L.reduction.ker * L.reduction.ker = ⊥ :=
  markedSmoothLift_reduction_ker_mul_self_aux hπ hI L

/-- S10. The reduction of the fibre square of a marked smooth lift is a closed immersion with a
square-zero ideal sheaf. Consumer: `line_lift_obstruction_eq_zero_iff` for the Mumford bundle and
`line_lift_obstruction_mem_mixedWedge` (`hIP`), inside `exists_matching_retwist_with_line_lift_aux`.
Source: Stacks Project (2026), Lemma 26.17.6, Tag 01JU (base change of a closed immersion; its ideal
is the inverse image ideal) (citation not checked against the text), applied to the fibre square,
which is the base change of the lifted fibre square along `Spec π` (FLT
`isPullback_pullbackMap_fst_comp_of_isPullback_of_isPullback`). Setting: G34 v1.5 §2.1 (moduli
setting, checked against source). -/
theorem markedSmoothLift_productReduction_squareZero
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} (L : MarkedSmoothLift f π) :
    IsClosedImmersion (pullback.map f f L.g L.g L.reduction L.reduction
        σ[π] L.pullback.w.symm L.pullback.w.symm) ∧
      (pullback.map f f L.g L.g L.reduction L.reduction
          σ[π] L.pullback.w.symm L.pullback.w.symm).ker *
        (pullback.map f f L.g L.g L.reduction L.reduction
          σ[π] L.pullback.w.symm L.pullback.w.symm).ker = ⊥ :=
  markedSmoothLift_productReduction_squareZero_aux hπ hI L

/-- S11. A line that is ample by sections stays ample by sections on the complex
closed fibre.
Consumer: `polarisation_tangent_equiv_H1` (`hAmp`), inside
`exists_matching_retwist_with_line_lift_aux`.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) (base change of the projective
presentation by sections), with the Stacks Project (online, 2026-09 snapshot),
Morphisms, Lemma 29.44.8 (§29.44, Tag 01W7: a base change of an H-projective morphism is
H-projective) and Schemes, Lemma 26.18.2 (a base change of a closed immersion is a closed
immersion), checked against source. -/
theorem twistClosedFibre_isAmpleBySections
    {R : Type} [CommRing R] {ρ : R →+* ℂ}
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (P : TwistClosedFibre ρ f j K) (L : X.Modules) (hAmp : IsAmpleBySections L f) :
    IsAmpleBySections ((Scheme.Modules.pullback P.reduction).obj L) P.fibre.hom :=
  twistClosedFibre_isAmpleBySections_aux P L hAmp

/-- S12. On the complex closed fibre, the degree-one action of the generator satisfies the quadratic
relation `U² = b U + a` of the generator. Consumer: `line_lift_obstruction_mem_mixedWedge`
(`hquad`), inside `exists_matching_retwist_with_line_lift_aux`. Source: Conrad, *Abelian Varieties*
(2015), §5.1, Proposition 5.1.1 (`m^* = p₁^* + p₂^*` on `H¹(A, 𝒪_A)`; as cited, checked against
source, for `AbelianDeformCohomology.abelian_Cech_addition_degreeOne`) and The Stacks Project
(2026), Lemma 20.15.1, Tag 01FD (Čech refinement maps; as cited for
`AbelianDeformCohomology.structureCech_pullback_chartIndependent`). Setting: G34 v1.5 §2.1 (moduli
setting, checked against source) (pullback on degree-one cohomology is additive in group
endomorphisms). -/
theorem twistClosedFibre_U_quadratic
    {R : Type} [CommRing R] (ρ : R →+* ℂ)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (G : RelativeGroupLaw R f) (hcomm : G.IsCommutative) (hA : AbelianSchemePropertyBundle R f)
    (j : Over.mk f ⟶ Over.mk f) (hj : letI := G.grpObjOverMk; IsMonHom j) (a b : ℤ)
    (hquad : letI := G.grpObjOverMk; j ≫ j = j ^ b * (𝟙 (Over.mk f)) ^ a)
    {K : X.OrderedAffineCover} (P : TwistClosedFibre ρ f j.left K)
    (hadd₀ : pullback.map P.fibre.hom P.fibre.hom f f P.reduction P.reduction
        σ[ρ] P.square.w.symm P.square.w.symm ≫
        Polarisation.addMor f G = Polarisation.addMor P.fibre.hom P.group ≫ P.reduction) :
    ∀ w, P.U (P.U w) = (b : ℂ) • P.U w + (a : ℂ) • w :=
  twistClosedFibre_U_quadratic_aux ρ f G hcomm hA j hj a b hquad P hadd₀

/-- S13. The conjugate `b − j` acts on tangent vectors at the identity of the complex closed fibre
by `b • v - D v`. Consumer: `polarisation_tangent_intertwines_conjugate_on_cover` (`hD`), inside
`exists_matching_retwist_with_line_lift_aux`. Source: Mumford, *Abelian Varieties* (2nd ed., 1974),
§4 (the differential of the group law at the identity is addition of tangent vectors) (citation not
checked against the text); formal route `AbelianDeformGeneratorUnit7Tangent.tangentDifferential_mul`
(FLT port at 6e837e75, naturality clause of
`Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace`). Setting: G34 v1.5 §2.1 (moduli
setting, checked against source). -/
theorem twistClosedFibre_tangent_conjugate
    {R : Type} [CommRing R] {ρ : R →+* ℂ}
    {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X} {K : X.OrderedAffineCover}
    (P : TwistClosedFibre ρ f j K) (b : ℤ) :
    letI := P.group.grpObjOverMk
    let gen : Over.mk P.fibre.hom ⟶ Over.mk P.fibre.hom :=
      Over.homMk P.generator.left (Over.w P.generator)
    let conj := (𝟙 (Over.mk P.fibre.hom)) ^ b * gen⁻¹
    ∀ v, (tangentPoint P.fibre P.group ((b : ℂ) • v - P.D v)).val =
      (tangentPoint P.fibre P.group v).val ≫ conj.left :=
  twistClosedFibre_tangent_conjugate_aux P b

#print axioms exists_liftAtlas_transitions_lineCocycle_of_squareZero
#print axioms exists_liftCover_of_realizes
#print axioms exists_twistClosedFibre
#print axioms exists_translationCocycle
#print axioms exists_liftedGroupLaw_addMor
#print axioms exists_conjugate_reducingEndomorphism
#print axioms exists_mumfordCechData
#print axioms rosatiCompatible_closedFibre_of_locIsoOnBase
#print axioms markedSmoothLift_reduction_ker_mul_self
#print axioms markedSmoothLift_productReduction_squareZero
#print axioms twistClosedFibre_isAmpleBySections
#print axioms twistClosedFibre_U_quadratic
#print axioms twistClosedFibre_tangent_conjugate

end HodgeLean.Foundations.Library.Families.AbelianDeformRetwistInputs

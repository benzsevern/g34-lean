/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_TwoChartCech_exists_fibreH0Family.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SquareZeroRelTangent
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Translation by a tangent point on underlying spaces

Right translation by a first-order point at the identity of a relative group
law agrees with the first projection on the underlying space of the split
thickening `X ×_k Spec (k ⊕ V)`, so the two have the same open preimages.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportPoints

universe u

set_option maxHeartbeats 400000 in
/-- On the split thickening `X ×_k Spec (k ⊕ V)`, the preimage of an open `U`
under the first projection equals its preimage under right translation by a
first-order point `p` at the identity: the zero section is surjective on the
thickening and translation by `p` restricts to the identity along it.
Source: Hartshorne, *Deformation Theory* (GTM 257, Springer 2010), §2 (a
square-zero thickening has the same underlying topological space, citation not checked
against the text); universe-`u` form of the universe-0 lemma
`mulRight_tangent_preimage_eq` in `G34PaperModuliTangentSchemeLiftProofs`. -/
theorem mulRight_tangent_preimage_eq
    {k V : Type u} [Field k] [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]
    (X : Over (Spec (CommRingCat.of k))) (G : GoodReductionJacobian.RelativeGroupLaw k X.hom)
    (p : TangentPoints X.hom (G.one (𝟙 _)).val V) (U : X.left.Opens) :
    (pullback.fst X.hom (SquareZero.toBase k V)) ⁻¹ᵁ U =
      G.mulRight (SquareZero.toBase k V) ⟨p.val, p.property.1⟩ ⁻¹ᵁ U := by
  let t := SquareZero.toBase k V
  let q₁ := pullback.fst X.hom t
  let q₂ := pullback.snd X.hom t
  let P := IsPullback.of_hasPullback X.hom t
  let s := SquareZero.zeroSection V X.hom q₁ q₂ P
  have hs₁ : s ≫ q₁ = 𝟙 _ := SquareZero.zeroSection_fst V X.hom q₁ q₂ P
  have hs₂ : s ≫ q₂ = X.hom ≫ SquareZero.basePoint k V :=
    SquareZero.zeroSection_snd V X.hom q₁ q₂ P
  have hsquare : IsPullback s X.hom q₂ (SquareZero.basePoint k V) := by
    refine IsPullback.of_right ?_ hs₂ P
    rw [hs₁, SquareZero.basePoint_toBase]
    exact IsPullback.id_horiz X.hom
  have hb : Surjective (SquareZero.basePoint k V) := by
    constructor
    let π := (TrivSqZeroExt.fstHom k k V).toRingHom
    change Function.Surjective (PrimeSpectrum.comap π)
    apply Set.range_eq_univ.mp
    rw [range_comap_of_surjective k π TrivSqZeroExt.fst_surjective,
      PrimeSpectrum.zeroLocus_eq_univ_iff]
    intro z hz
    have hz' : z = TrivSqZeroExt.inr z.snd :=
      (TrivSqZeroExt.mem_kerIdeal_iff_inr k V z).mp hz
    exact mem_nilradical.mpr ⟨2, by rw [hz', pow_two, TrivSqZeroExt.inr_mul_inr]⟩
  have hs : Surjective s := MorphismProperty.of_isPullback (P := @Surjective) hsquare.flip hb
  have hover : s ≫ (q₂ ≫ t) = X.hom := by
    rw [← Category.assoc, hs₂, Category.assoc]
    change X.hom ≫ SquareZero.basePoint k V ≫ SquareZero.toBase k V = X.hom
    rw [SquareZero.basePoint_toBase, Category.comp_id]
  let x : NeronModelInfra.SchemeHomOver t X.hom := ⟨p.val, p.property.1⟩
  have hsecond : GoodReductionJacobian.schemeHomOverComp s hover (G.sndPoint t x) =
      G.one X.hom := by
    rw [← G.one_natural (𝟙 _) X.hom X.hom (Category.comp_id _)]
    apply Subtype.ext
    change s ≫ q₂ ≫ p.val = X.hom ≫ (G.one (𝟙 _)).val
    rw [← Category.assoc, hs₂, Category.assoc, p.property.2]
  have hmul : s ≫ G.mulRight t x = s ≫ q₁ := by
    have h := G.mul_natural (q₂ ≫ t) X.hom s hover (G.fstPoint t) (G.sndPoint t x)
    rw [hsecond, G.mul_one] at h
    exact congrArg Subtype.val h
  refine TopologicalSpace.Opens.ext (Set.ext fun z ↦ ?_)
  obtain ⟨y, rfl⟩ := hs.surj z
  change q₁.base (s.base y) ∈ U ↔ (G.mulRight t x).base (s.base y) ∈ U
  have hy := congrArg (fun f : X.left ⟶ X.left ↦ f.base y) hmul
  rw [Scheme.Hom.comp_base, Scheme.Hom.comp_base] at hy
  change (G.mulRight t x).base (s.base y) = q₁.base (s.base y) at hy
  rw [hy]

/-- For a morphism `f : T → Spec R` and an affine open `U` of `T`, with the
`R`-algebra structure on `Γ(T, U)` induced by `f`, the spectrum of the
structure map `R → Γ(T, U)` is the open immersion `Spec Γ(T, U) → T` followed
by `f`.
Source: anthropics/fermats-last-theorem at 6e837e75,
P2M/Sol/S_TwoChartCech_exists_fibreH0Family.lean, lemma `specMap_algebraMap_eq`
(ported in `HodgeLean/Ported/FLT/P2M/Sol/S_TwoChartCech_exists_fibreH0Family.lean`,
module-private there, for the reducible copy `algebraOfHom'` of
`Scheme.TwoAffineOpenCover.algebraOfHom`); restated here for the library. The
same statement is public in the port as
`P2MW.S_AlgebraicGeometry_OModulePresheaf_Leray_isQuasicoherent_relHPresheaf_chow.AlgebraicGeometry.OModulePresheaf.Leray.specMap_algebraMap_eq_fromSpec_comp`. -/
theorem specMap_algebraMap_eq {R : Type u} [CommRing R] {T : Scheme.{u}}
    (f : T ⟶ Spec (.of R)) (U : T.Opens) (hU : IsAffineOpen U) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f U
    Spec.map (CommRingCat.ofHom (algebraMap R Γ(T, U))) = hU.fromSpec ≫ f := by
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom f U
  have halg : (algebraMap R Γ(T, U)) =
      ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom := rfl
  rw [halg, CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.isoSpec_Spec_inv,
    ← IsAffineOpen.fromSpec_top,
    IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (.of R))) hU
      (le_top : U ≤ f ⁻¹ᵁ ⊤)]

#print axioms mulRight_tangent_preimage_eq
#print axioms specMap_algebraMap_eq

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportPoints

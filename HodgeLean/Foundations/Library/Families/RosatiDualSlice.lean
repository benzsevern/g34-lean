module

public import HodgeLean.Foundations.Library.Families.ComplexRosatiSlice
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate

/-! # Slices of the Mumford bundle through points over an arbitrary base

Helpers for Unit 8.6 (`rosati_translate_difference_iso`), over an arbitrary commutative base
ring `R` and an arbitrary test scheme `T ⟶ Spec R`:
* `nonempty_iso_unit_of_isLocalRing`: an invertible module on the spectrum of a local ring is
  trivial (the trivialising open around the closed point is everything);
* `sliceAt_comp_addMor`: the group law composed with the slice through a `T`-point `x` is the
  right translation `G.mulRight t x`;
* `nonempty_pullback_sliceAt_mumfordBundle_iso`: the Mumford bundle pulled back along the slice
  through `x` is the translation difference of `x` tensored with the pullback from `T` of
  `x^* 𝓛^∨`;
* `sliceAt_comp_lift_snd`, `sliceAt_comp_lift_fst`: the two Rosati maps of `A ×_R A` composed
  with a slice.

Claimed: these statements as typed. Not claimed: any statement about the Rosati involution itself.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.RosatiDualSlice

/-- An invertible module on the spectrum of a local ring is trivial.
Source: Mathlib `IsLocalRing.closed_point_mem_iff` (the only open containing the closed point is
everything); NYLL port, `Scheme.Modules.IsInvertible` (definition, checked against source). -/
theorem nonempty_iso_unit_of_isLocalRing {B : Type u} [CommRing B] [IsLocalRing B]
    (M : (Spec (CommRingCat.of B)).Modules) (hM : Scheme.Modules.IsInvertible M) :
    Nonempty (M ≅ 𝟙_ (Spec (CommRingCat.of B)).Modules) := by
  obtain ⟨U, hU, ⟨eU⟩⟩ := hM.exists_trivialization (IsLocalRing.closedPoint B)
  have hU' : U = ⊤ := (IsLocalRing.closed_point_mem_iff (R := B)).mp hU
  exact ComplexRosatiUnits.nonempty_iso_of_pullback_ι_iso_of_eq_top U hU'
    (eU ≪≫ (Scheme.Modules.pullbackUnitIso U.ι).symm)

variable {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R))
  (G : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))

/-- The group law composed with the slice through a `T`-point `x` is right translation by `x`.
Source: FLT port at 6e837e75, `Polarisation.sliceAt`, `Polarisation.addMor` and
`RelativeGroupLaw.mul_natural` (checked against source). -/
theorem sliceAt_comp_addMor (x : SchemeHomOver t f) :
    Polarisation.sliceAt f x ≫ Polarisation.addMor f G = G.mulRight t x := by
  have hψ : Polarisation.sliceAt f x ≫ (pullback.fst f f ≫ f) = pullback.snd f t ≫ t := by
    rw [← Category.assoc, Polarisation.sliceAt, pullback.lift_fst]
    exact pullback.condition
  have h := congrArg Subtype.val (G.mul_natural (pullback.fst f f ≫ f) (pullback.snd f t ≫ t)
    (Polarisation.sliceAt f x) hψ ⟨pullback.fst f f, rfl⟩
    ⟨pullback.snd f f, pullback.condition.symm⟩)
  have h1 : schemeHomOverComp (Polarisation.sliceAt f x) hψ
      (⟨pullback.fst f f, rfl⟩ : SchemeHomOver (pullback.fst f f ≫ f) f) = G.fstPoint t :=
    Subtype.ext (by
      rw [schemeHomOverComp_coe, RelativeGroupLaw.fstPoint_coe, Polarisation.sliceAt,
        pullback.lift_fst])
  have h2 : schemeHomOverComp (Polarisation.sliceAt f x) hψ
      (⟨pullback.snd f f, pullback.condition.symm⟩ : SchemeHomOver (pullback.fst f f ≫ f) f) =
        G.sndPoint t x :=
    Subtype.ext (by
      rw [schemeHomOverComp_coe, RelativeGroupLaw.sndPoint_coe, Polarisation.sliceAt,
        pullback.lift_snd])
  rw [h1, h2] at h
  exact h

/-- The Mumford bundle pulled back along the slice through a `T`-point `x` is the translation
difference `(mulRight x)^* 𝓛 ⊗ pr^* 𝓛^∨`, tensored with the pullback from `T` of `x^* 𝓛^∨`. Source:
Mumford, *Abelian Varieties*, 2nd ed. (1974), §8 (restriction of `Λ(L)` to a slice), citation not
checked against the text; FLT port at 6e837e75, `Polarisation.mumfordBundle` (checked against
source). -/
theorem nonempty_pullback_sliceAt_mumfordBundle_iso (𝓛 : A.Modules) (x : SchemeHomOver t f) :
    Nonempty ((Scheme.Modules.pullback (Polarisation.sliceAt f x)).obj
        (Polarisation.mumfordBundle f G 𝓛) ≅
      ((Scheme.Modules.pullback (G.mulRight t x)).obj 𝓛 ⊗
          (Scheme.Modules.pullback (pullback.fst f t)).obj (Scheme.Modules.dual 𝓛)) ⊗
        (Scheme.Modules.pullback (pullback.snd f t)).obj
          ((Scheme.Modules.pullback x.1).obj (Scheme.Modules.dual 𝓛))) := by
  have hfst : Polarisation.sliceAt f x ≫ pullback.fst f f = pullback.fst f t :=
    pullback.lift_fst _ _ _
  have hsnd : Polarisation.sliceAt f x ≫ pullback.snd f f = pullback.snd f t ≫ x.1 :=
    pullback.lift_snd _ _ _
  let J1 : (Scheme.Modules.pullback (Polarisation.sliceAt f x)).obj
        ((Scheme.Modules.pullback (Polarisation.addMor f G)).obj 𝓛) ≅
      (Scheme.Modules.pullback (G.mulRight t x)).obj 𝓛 :=
    (Scheme.Modules.pullbackComp (Polarisation.sliceAt f x) (Polarisation.addMor f G)).app 𝓛 ≪≫
      (Scheme.Modules.pullbackCongr (sliceAt_comp_addMor f G t x)).app 𝓛
  let J2 : (Scheme.Modules.pullback (Polarisation.sliceAt f x)).obj
        ((Scheme.Modules.pullback (pullback.fst f f)).obj (Scheme.Modules.dual 𝓛)) ≅
      (Scheme.Modules.pullback (pullback.fst f t)).obj (Scheme.Modules.dual 𝓛) :=
    (Scheme.Modules.pullbackComp (Polarisation.sliceAt f x) (pullback.fst f f)).app
        (Scheme.Modules.dual 𝓛) ≪≫
      (Scheme.Modules.pullbackCongr hfst).app (Scheme.Modules.dual 𝓛)
  let J3 : (Scheme.Modules.pullback (Polarisation.sliceAt f x)).obj
        ((Scheme.Modules.pullback (pullback.snd f f)).obj (Scheme.Modules.dual 𝓛)) ≅
      (Scheme.Modules.pullback (pullback.snd f t)).obj
        ((Scheme.Modules.pullback x.1).obj (Scheme.Modules.dual 𝓛)) :=
    (Scheme.Modules.pullbackComp (Polarisation.sliceAt f x) (pullback.snd f f)).app
        (Scheme.Modules.dual 𝓛) ≪≫
      (Scheme.Modules.pullbackCongr hsnd).app (Scheme.Modules.dual 𝓛) ≪≫
        ((Scheme.Modules.pullbackComp (pullback.snd f t) x.1).app (Scheme.Modules.dual 𝓛)).symm
  exact ⟨Scheme.Modules.pullbackTensorObjIso (Polarisation.sliceAt f x) _ _ ≪≫
    whiskerLeftIso _ (Scheme.Modules.pullbackTensorObjIso (Polarisation.sliceAt f x) _ _) ≪≫
      (J1 ⊗ᵢ (J2 ⊗ᵢ J3)) ≪≫ (α_ _ _ _).symm⟩

/-- The slice through `x` followed by `(y, z) ↦ (y, e z)` is the slice through `x ≫ e`.
Source: FLT port at 6e837e75, `Polarisation.sliceAt` (definition, checked against source);
Mathlib `pullback.hom_ext`. -/
theorem sliceAt_comp_lift_snd (x y : SchemeHomOver t f) (e : A ⟶ A) (he : e ≫ f = f)
    (hxy : y.1 = x.1 ≫ e) :
    Polarisation.sliceAt f x ≫ pullback.lift (pullback.fst f f) (pullback.snd f f ≫ e)
        (by rw [Category.assoc, he]; exact pullback.condition) =
      Polarisation.sliceAt f y := by
  apply pullback.hom_ext
  · simp only [Polarisation.sliceAt, Category.assoc, pullback.lift_fst]
  · simp only [Polarisation.sliceAt, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      hxy]

/-- The slice through `x` followed by `(y, z) ↦ (e y, z)` is `e × 1` on `A ×_R T` followed by the
slice through `x`.
Source: FLT port at 6e837e75, `Polarisation.sliceAt` (definition, checked against source);
Mathlib `pullback.hom_ext`. -/
theorem sliceAt_comp_lift_fst (x : SchemeHomOver t f) (e : A ⟶ A) (he : e ≫ f = f) :
    Polarisation.sliceAt f x ≫ pullback.lift (pullback.fst f f ≫ e) (pullback.snd f f)
        (by rw [Category.assoc, he]; exact pullback.condition) =
      pullback.map f t f t e (𝟙 _) (𝟙 _) (by simp [he]) (by simp) ≫
        Polarisation.sliceAt f x := by
  apply pullback.hom_ext
  · simp only [Polarisation.sliceAt, pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
  · simp only [Polarisation.sliceAt, pullback.map, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc, Category.comp_id]

#print axioms nonempty_iso_unit_of_isLocalRing
#print axioms sliceAt_comp_addMor
#print axioms nonempty_pullback_sliceAt_mumfordBundle_iso
#print axioms sliceAt_comp_lift_snd
#print axioms sliceAt_comp_lift_fst

end HodgeLean.Foundations.Library.Families.RosatiDualSlice

end

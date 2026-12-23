module

public import HodgeLean.Foundations.Library.Families.ComplexRosatiUnitsDefs
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_tensorUnit_of_field
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual_monoidalV2
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.PullbackMonoidal

/-! # Rosati positivity, unit R1: the slice reduction

Unit R1. For a complex FLT polarised abelian scheme `Y` with polarisation
`L = Y.pol` and a `Polarisation.RosatiCompatible` family `(ι, st)`, restricting the Rosati
isomorphism on `A ×_ℂ A` to the slice `{x} × A` gives
`(ι b)^* (t_x^* L ⊗ L^∨) ≅ t_{x'}^* L ⊗ L^∨` with `x' = ι (st b) x`
(`rosatiCompatible_translateDiff_iso`). The steps:
* (a) `nonempty_iso_of_locIsoOnBase_field`: over the spectrum of a field, `LocIsoOnBase` is a global
  isomorphism;
* (c) `nonempty_pullback_iso_unit_of_field`: an invertible module pulled back from the spectrum of a
  field is trivial;
* (b) `nonempty_pullback_slice_mumfordBundle_iso`: the Mumford bundle restricted to the slice
  through `x` along `e` is `e^* (t_x^* L ⊗ L^∨)`.
Claimed: these statements for every complex FLT polarised abelian scheme (steps (a) and (c) over
any field). Not claimed: anything over a base that is not the spectrum of a field.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM

namespace HodgeLean.Foundations.Library.Families.ComplexRosatiUnits

/-- An isomorphism between the pullbacks of two modules along an isomorphism of schemes gives an
isomorphism of the modules.
Source: Mathlib `Scheme.Modules.pullbackComp`, `Scheme.Modules.pullbackId`. -/
theorem nonempty_iso_of_pullback_iso_of_isIso {Z W : Scheme.{u}} (φ : Z ⟶ W) [IsIso φ]
    {M M' : W.Modules}
    (e : (Scheme.Modules.pullback φ).obj M ≅ (Scheme.Modules.pullback φ).obj M') :
    Nonempty (M ≅ M') := by
  have back : ∀ N : W.Modules,
      (Scheme.Modules.pullback (inv φ)).obj ((Scheme.Modules.pullback φ).obj N) ≅ N := fun N ↦
    (Scheme.Modules.pullbackComp (inv φ) φ).app N ≪≫
      (Scheme.Modules.pullbackCongr (IsIso.inv_hom_id φ)).app N ≪≫
        (Scheme.Modules.pullbackId W).app N
  exact ⟨(back M).symm ≪≫ (Scheme.Modules.pullback (inv φ)).mapIso e ≪≫ back M'⟩

/-- An isomorphism between the restrictions of two modules to an open equal to `⊤` gives an
isomorphism of the modules.
Source: Mathlib `Scheme.topIso`. -/
theorem nonempty_iso_of_pullback_ι_iso_of_eq_top {Z : Scheme.{u}} (V : Z.Opens) (hV : V = ⊤)
    {M M' : Z.Modules}
    (e : (Scheme.Modules.pullback V.ι).obj M ≅ (Scheme.Modules.pullback V.ι).obj M') :
    Nonempty (M ≅ M') := by
  subst hV
  have : IsIso (⊤ : Z.Opens).ι := Iso.isIso_hom (Scheme.topIso Z)
  exact nonempty_iso_of_pullback_iso_of_isIso _ e

/-- R1 (a). Over the spectrum of a field, modules that are locally isomorphic on the base are
isomorphic.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `Polarisation.LocIsoOnBase`
(definition; checked against source); Mathlib `PrimeSpectrum` of a field is a point. -/
theorem nonempty_iso_of_locIsoOnBase_field {K : Type u} [Field K] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (CommRingCat.of K)) {M M' : Z.Modules} (h : Polarisation.LocIsoOnBase g M M') :
    Nonempty (M ≅ M') := by
  obtain ⟨V, hsV, ⟨e⟩⟩ := h (default : PrimeSpectrum K)
  have hV : V = ⊤ := by
    refine eq_top_iff.2 fun t _ ↦ ?_
    have hts : (t : PrimeSpectrum K) = (default : PrimeSpectrum K) := Subsingleton.elim _ _
    exact hts ▸ hsV
  subst hV
  exact nonempty_iso_of_pullback_ι_iso_of_eq_top (g ⁻¹ᵁ ⊤) rfl e

/-- R1 (c). The pullback of an invertible module on the spectrum of a field is trivial.
Source: FLT port at 6e837e75, `Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field`
(checked against source); NYLL port, `Scheme.Modules.pullbackTensorUnitObjIso`. -/
theorem nonempty_pullback_iso_unit_of_field {K : Type u} [Field K] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (CommRingCat.of K)) {M : (Spec (CommRingCat.of K)).Modules}
    (hM : Scheme.Modules.IsInvertible M) :
    Nonempty ((Scheme.Modules.pullback g).obj M ≅ 𝟙_ Z.Modules) := by
  obtain ⟨e⟩ := Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field K M hM
  exact ⟨(Scheme.Modules.pullback g).mapIso e ≪≫ Scheme.Modules.pullbackTensorUnitObjIso g⟩

/-- The slice along `e` factors through the slice along the identity.
Source: definition of `slice`; Mathlib `pullback.hom_ext`. -/
theorem slice_eq_comp {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) (e : Y.A ⟶ Y.A) (he : e ≫ Y.f = Y.f) :
    slice Y x e he = e ≫ slice Y x (𝟙 Y.A) (Category.id_comp _) := by
  apply pullback.hom_ext
  · rw [slice, slice, pullback.lift_fst, Category.assoc, pullback.lift_fst, ← Category.assoc, he]
  · rw [slice, slice, pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.comp_id]

/-- The group law composed with the slice along `e` is the translation after `e`.
Source: definitions of `slice` and `translate`. -/
theorem slice_comp_addMor {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) (e : Y.A ⟶ Y.A) (he : e ≫ Y.f = Y.f) :
    slice Y x e he ≫ Polarisation.addMor Y.f Y.L = e ≫ translate Y x := by
  rw [slice_eq_comp Y x e he, Category.assoc]
  rfl

/-- The first projection of the slice is constant.
Source: definition of `slice`. -/
theorem slice_comp_fst {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) (e : Y.A ⟶ Y.A) (he : e ≫ Y.f = Y.f) :
    slice Y x e he ≫ pullback.fst Y.f Y.f = Y.f ≫ x.1 :=
  pullback.lift_fst _ _ _

/-- The second projection of the slice is `e`.
Source: definition of `slice`. -/
theorem slice_comp_snd {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) (e : Y.A ⟶ Y.A) (he : e ≫ Y.f = Y.f) :
    slice Y x e he ≫ pullback.snd Y.f Y.f = e :=
  pullback.lift_snd _ _ _

/-- R1 (b). The Mumford bundle of the polarisation, pulled back along the slice through `x` along
`e`, is `e^* (t_x^* L ⊗ L^∨)`. Source: Mumford, *Abelian Varieties*, 2nd ed. (1974), §8 (restriction
of `Λ(L)` to `{x} × X` is `t_x^* L ⊗ L⁻¹`), citation not checked against the text; FLT port at
6e837e75, `Polarisation.mumfordBundle` (checked against source). -/
theorem nonempty_pullback_slice_mumfordBundle_iso {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) (e : Y.A ⟶ Y.A) (he : e ≫ Y.f = Y.f) :
    Nonempty ((Scheme.Modules.pullback (slice Y x e he)).obj
        (Polarisation.mumfordBundle Y.f Y.L Y.pol) ≅
      (Scheme.Modules.pullback e).obj (translateDiff Y x)) := by
  have hD : Scheme.Modules.IsInvertible (Scheme.Modules.dual Y.pol) :=
    (Scheme.Modules.IsInvertible.dual_monoidalV2 Y.pol_isInvertible).1
  obtain ⟨T⟩ := nonempty_pullback_iso_unit_of_field Y.f (hD.pullback x.1)
  let J1 : (Scheme.Modules.pullback (slice Y x e he)).obj
        ((Scheme.Modules.pullback (Polarisation.addMor Y.f Y.L)).obj Y.pol) ≅
      (Scheme.Modules.pullback e).obj ((Scheme.Modules.pullback (translate Y x)).obj Y.pol) :=
    (Scheme.Modules.pullbackComp (slice Y x e he) (Polarisation.addMor Y.f Y.L)).app Y.pol ≪≫
      (Scheme.Modules.pullbackCongr (slice_comp_addMor Y x e he)).app Y.pol ≪≫
        ((Scheme.Modules.pullbackComp e (translate Y x)).app Y.pol).symm
  let J2 : (Scheme.Modules.pullback (slice Y x e he)).obj
        ((Scheme.Modules.pullback (pullback.fst Y.f Y.f)).obj (Scheme.Modules.dual Y.pol)) ≅
      𝟙_ Y.A.Modules :=
    (Scheme.Modules.pullbackComp (slice Y x e he) (pullback.fst Y.f Y.f)).app
        (Scheme.Modules.dual Y.pol) ≪≫
      (Scheme.Modules.pullbackCongr (slice_comp_fst Y x e he)).app (Scheme.Modules.dual Y.pol) ≪≫
        ((Scheme.Modules.pullbackComp Y.f x.1).app (Scheme.Modules.dual Y.pol)).symm ≪≫ T
  let J3 : (Scheme.Modules.pullback (slice Y x e he)).obj
        ((Scheme.Modules.pullback (pullback.snd Y.f Y.f)).obj (Scheme.Modules.dual Y.pol)) ≅
      (Scheme.Modules.pullback e).obj (Scheme.Modules.dual Y.pol) :=
    (Scheme.Modules.pullbackComp (slice Y x e he) (pullback.snd Y.f Y.f)).app
        (Scheme.Modules.dual Y.pol) ≪≫
      (Scheme.Modules.pullbackCongr (slice_comp_snd Y x e he)).app (Scheme.Modules.dual Y.pol)
  exact ⟨Scheme.Modules.pullbackTensorObjIso (slice Y x e he) _ _ ≪≫
    whiskerLeftIso _ (Scheme.Modules.pullbackTensorObjIso (slice Y x e he) _ _) ≪≫
      (J1 ⊗ᵢ (J2 ⊗ᵢ J3)) ≪≫
      whiskerLeftIso _ (λ_ _) ≪≫ (Scheme.Modules.pullbackTensorObjIso e _ _).symm⟩

/-- The slice through `x` followed by `(y, z) ↦ (y, ι z)` is the slice along `ι`.
Source: definition of `slice`; Mathlib `pullback.hom_ext`. -/
theorem slice_comp_lift_snd {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) (e : Y.A ⟶ Y.A) (he : e ≫ Y.f = Y.f) :
    slice Y x (𝟙 Y.A) (Category.id_comp _) ≫
        pullback.lift (pullback.fst Y.f Y.f) (pullback.snd Y.f Y.f ≫ e)
          (by rw [Category.assoc, he]; exact pullback.condition) =
      slice Y x e he := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, slice_comp_fst, slice_comp_fst]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, slice_comp_snd, slice_comp_snd,
      Category.id_comp]

/-- The slice through `x` followed by `(y, z) ↦ (ι y, z)` is the slice through `ι x`.
Source: definition of `slice`; FLT port at 6e837e75, `pushPt` (checked against source). -/
theorem slice_comp_lift_fst {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) (e : Y.A ⟶ Y.A) (he : e ≫ Y.f = Y.f) :
    slice Y x (𝟙 Y.A) (Category.id_comp _) ≫
        pullback.lift (pullback.fst Y.f Y.f ≫ e) (pullback.snd Y.f Y.f)
          (by rw [Category.assoc, he]; exact pullback.condition) =
      slice Y (pushPt e he x) (𝟙 Y.A) (Category.id_comp _) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, slice_comp_fst, slice_comp_fst,
      Category.assoc]
    rfl
  · rw [Category.assoc, pullback.lift_snd, slice_comp_snd, slice_comp_snd]

/-- R1. A Rosati-compatible family restricts, on the slice through a complex point `x`, to an
isomorphism `(ι b)^* (t_x^* L ⊗ L^∨) ≅ t_{x'}^* L ⊗ L^∨` with `x' = ι (st b) x`. Source: Mumford,
*Abelian Varieties*, 2nd ed. (1974), §8 and §20 (the Rosati involution through `φ_L`), citation not
checked against the text; FLT port at 6e837e75, `Polarisation.RosatiCompatible` (checked against
source). -/
theorem rosatiCompatible_translateDiff_iso {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ)
    {I : Type} (ι : I → (Y.A ⟶ Y.A)) (hι : ∀ b, ι b ≫ Y.f = Y.f) (st : I → I)
    (hR : Polarisation.RosatiCompatible Y.f Y.L Y.pol ι hι st) (b : I)
    (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) Y.f) :
    Nonempty ((Scheme.Modules.pullback (ι b)).obj (translateDiff Y x) ≅
      translateDiff Y (pushPt (ι (st b)) (hι (st b)) x)) := by
  have hΦ : Polarisation.LocIsoOnBase (pullback.fst Y.f Y.f ≫ Y.f)
      ((Scheme.Modules.pullback (pullback.lift (pullback.fst Y.f Y.f)
        (pullback.snd Y.f Y.f ≫ ι b) (by rw [Category.assoc, hι]; exact pullback.condition))).obj
          (Polarisation.mumfordBundle Y.f Y.L Y.pol))
      ((Scheme.Modules.pullback (pullback.lift (pullback.fst Y.f Y.f ≫ ι (st b))
        (pullback.snd Y.f Y.f) (by rw [Category.assoc, hι]; exact pullback.condition))).obj
          (Polarisation.mumfordBundle Y.f Y.L Y.pol)) := hR b
  obtain ⟨Φ⟩ := nonempty_iso_of_locIsoOnBase_field _ hΦ
  obtain ⟨A⟩ := nonempty_pullback_slice_mumfordBundle_iso Y x (ι b) (hι b)
  obtain ⟨B⟩ := nonempty_pullback_slice_mumfordBundle_iso Y (pushPt (ι (st b)) (hι (st b)) x)
    (𝟙 Y.A) (Category.id_comp _)
  exact ⟨A.symm ≪≫
    (Scheme.Modules.pullbackCongr (slice_comp_lift_snd Y x (ι b) (hι b))).symm.app _ ≪≫
    ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
      (Scheme.Modules.pullback (slice Y x (𝟙 Y.A) (Category.id_comp _))).mapIso Φ ≪≫
        (Scheme.Modules.pullbackComp _ _).app _ ≪≫
          (Scheme.Modules.pullbackCongr (slice_comp_lift_fst Y x (ι (st b)) (hι (st b)))).app _ ≪≫
            B ≪≫ (Scheme.Modules.pullbackId Y.A).app _⟩

/-- The constant identity family is Rosati-compatible for any polarisation (both Rosati maps are
the identity of `A ×_ℂ A`): a witness for the hypotheses of `rosatiCompatible_translateDiff_iso`.
Source: FLT port at 6e837e75, `Polarisation.RosatiCompatible` (definition; checked against
source). -/
theorem rosatiCompatible_id {g d n : ℕ} (Y : PolarisedAbelianScheme g d n ℂ) :
    Polarisation.RosatiCompatible Y.f Y.L Y.pol (fun _ : Unit ↦ 𝟙 Y.A)
      (fun _ ↦ Category.id_comp _) id := by
  intro b
  have h : pullback.lift (f := Y.f) (g := Y.f) (pullback.fst Y.f Y.f)
        (pullback.snd Y.f Y.f ≫ 𝟙 Y.A) (by rw [Category.comp_id]; exact pullback.condition) =
      pullback.lift (f := Y.f) (g := Y.f) (pullback.fst Y.f Y.f ≫ 𝟙 Y.A) (pullback.snd Y.f Y.f)
        (by rw [Category.comp_id]; exact pullback.condition) := by
    apply pullback.hom_ext <;>
      simp only [pullback.lift_fst, pullback.lift_snd, Category.comp_id]
  exact fun _ ↦ ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso
    ((Scheme.Modules.pullbackCongr h).app (Polarisation.mumfordBundle Y.f Y.L Y.pol))⟩⟩

#print axioms nonempty_iso_of_locIsoOnBase_field
#print axioms nonempty_pullback_iso_unit_of_field
#print axioms nonempty_pullback_slice_mumfordBundle_iso
#print axioms rosatiCompatible_translateDiff_iso
#print axioms rosatiCompatible_id

end HodgeLean.Foundations.Library.Families.ComplexRosatiUnits

end

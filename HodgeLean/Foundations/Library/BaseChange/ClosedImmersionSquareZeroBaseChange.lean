module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_mul

/-! # Base change of a square-zero thickening of affine schemes

A cartesian square over `Spec π`, for a surjective ring map `π` whose kernel squares to zero,
makes the top arrow a closed immersion whose ideal sheaf squares to zero. This is the shared
supplier of the small-lift reduction (`WeilModuliSmallLiftPolarised`) and of the Unit 10
retwist inputs (`AbelianDeformRetwistInputsProofs`).
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeLean.Foundations.Library.BaseChange.ClosedImmersionSquareZeroBaseChange

/-- The base change of `Spec π`, for a surjection `π` with square-zero kernel, is a closed
immersion whose ideal sheaf squares to zero.
Source: Stacks Project (2026), Lemma 26.17.6, Tag 01JU (base change of a closed immersion; its
ideal is the inverse image ideal) (citation not checked against the text); Mathlib
`Scheme.IdealSheafData.ker_fst_of_isClosedImmersion`, and FLT `Scheme.IdealSheafData.comap_mul`. -/
theorem isClosedImmersion_and_ker_mul_self_of_isPullback
    {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    {X Y : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R')}
    {c : X ⟶ Y} (hpb : IsPullback c f g (Spec.map (CommRingCat.ofHom π))) :
    IsClosedImmersion c ∧ c.ker * c.ker = ⊥ := by
  let σ := Spec.map (CommRingCat.ofHom π)
  have : IsClosedImmersion σ := IsClosedImmersion.spec_of_surjective _ hπ
  have hc : IsClosedImmersion c :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpb.flip
      (inferInstanceAs (IsClosedImmersion σ))
  have hσsq : σ.ker * σ.ker = ⊥ := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Scheme.IdealSheafData.ideal_bot,
      Pi.bot_apply, Scheme.Hom.ker_apply]
    change RingHom.ker σ.appTop.hom * RingHom.ker σ.appTop.hom = ⊥
    let e := (Scheme.ΓSpecIso (CommRingCat.of R')).commRingCatIsoToRingEquiv
    have hmap (x : Γ(Spec (CommRingCat.of R'), ⊤)) (hx : x ∈ RingHom.ker σ.appTop.hom) :
        e x ∈ RingHom.ker π := by
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom π))) x
      change (Scheme.ΓSpecIso (CommRingCat.of R)).hom (σ.appTop x) = π (e x) at h
      change π (e x) = 0
      rw [← h, RingHom.mem_ker.mp hx, map_zero]
    refine le_antisymm (Ideal.mul_le.mpr fun x hx y hy ↦ Ideal.mem_bot.mpr ?_) bot_le
    apply e.injective
    rw [map_mul, map_zero]
    exact Ideal.mem_bot.mp (hI.le (Ideal.mul_mem_mul (hmap x hx) (hmap y hy)))
  have hker : c.ker = σ.ker.comap g := by
    rw [← hpb.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  refine ⟨hc, ?_⟩
  rw [hker, ← HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul,
    hσsq, Scheme.IdealSheafData.comap_bot]

end HodgeLean.Foundations.Library.BaseChange.ClosedImmersionSquareZeroBaseChange

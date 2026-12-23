module

public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportSquareZero
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_SquareZeroDeformation
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportTranslation
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportSquareZero
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportTranslation

/-!
# Thick points `Spec (A ⊕ N)` of a scheme over `k`

Support for the uniqueness and existence steps of the affine trivialization of Kähler differentials.
For a `k`-algebra `A`, an `A`-module `N` and a map `φ : Spec A → Y` over `Spec k`, the thick point
`Spec (A ⊕ N) → Y` is the reduction `Spec (A ⊕ N) → Spec A` followed by `φ`, and the map
`Spec (A ⊕ N) → Spec (k ⊕ N)` is that of the inclusion `k ⊕ N → A ⊕ N`. Both lie over `Spec k`, so
together they give a point of `Y ×_k Spec (k ⊕ N)`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportThickPoints

open AbelianDeformInvariantDifferentialsSupportSquareZero
open AbelianDeformInvariantDifferentialsSupportTranslation

universe u

section Thick

variable {k A N : Type u} [Field k] [CommRing A] [Algebra k A] [AddCommGroup N]
  [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
  [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [SMulCommClass A Aᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N]

variable (N) in
/-- The reduction `Spec (A ⊕ N) → Spec A` followed by `φ : Spec A → Y`. -/
private noncomputable def thickBase {Y : Scheme.{u}} (φ : Spec (CommRingCat.of A) ⟶ Y) :
    Spec (CommRingCat.of (TrivSqZeroExt A N)) ⟶ Y :=
  Spec.map (CommRingCat.ofHom (algebraMap A (TrivSqZeroExt A N))) ≫ φ

variable (k A N) in
/-- The map `Spec (A ⊕ N) → Spec (k ⊕ N)` of the inclusion `k ⊕ N → A ⊕ N`. -/
private noncomputable def thickSnd :
    Spec (CommRingCat.of (TrivSqZeroExt A N)) ⟶ SquareZero.spec k N :=
  Spec.map (CommRingCat.ofHom (baseIncl : TrivSqZeroExt k N →ₐ[k] TrivSqZeroExt A N).toRingHom)

/-- The thick point and the map to `Spec (k ⊕ N)` lie over the same map to
`Spec k`. -/
private theorem thickBase_fac {Y : Scheme.{u}} (φ : Spec (CommRingCat.of A) ⟶ Y)
    (p : Y ⟶ Spec (CommRingCat.of k))
    (hφ : φ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    thickBase N φ ≫ p = thickSnd k A N ≫ SquareZero.toBase k N := by
  rw [thickBase, Category.assoc, hφ, thickSnd, SquareZero.toBase, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
  change algebraMap A (TrivSqZeroExt A N) (algebraMap k A c) =
    (baseIncl : TrivSqZeroExt k N →ₐ[k] TrivSqZeroExt A N) (algebraMap k (TrivSqZeroExt k N) c)
  rw [AlgHom.commutes]
  exact TrivSqZeroExt.ext rfl rfl

/-- On global sections, the map to `Spec (k ⊕ N)` is the inclusion
`k ⊕ N → A ⊕ N`. -/
private theorem thickSnd_appLE_top (h : TrivSqZeroExt k N) :
    ((thickSnd k A N).appLE ⊤ ⊤ le_top).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k N))).inv.hom h) =
      (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt A N))).inv.hom
        ((baseIncl : TrivSqZeroExt k N →ₐ[k] TrivSqZeroExt A N) h) := by
  change ((thickSnd k A N).appLE ⊤ (thickSnd k A N ⁻¹ᵁ ⊤) le_rfl).hom _ = _
  rw [Scheme.Hom.appLE_eq_app]
  exact (congrArg (fun f => f.hom h) (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (baseIncl : TrivSqZeroExt k N →ₐ[k] TrivSqZeroExt A N).toRingHom))).symm

end Thick

section FromSpec

variable {Y : Scheme.{u}} {W : Y.Opens} {M : Type u} [AddCommGroup M] [Module Γ(Y, W) M]
  [Module Γ(Y, W)ᵐᵒᵖ M] [IsCentralScalar Γ(Y, W) M]

/-- On the sections over an affine open `W`, the thick point through
`hW.fromSpec` is the inclusion `Γ(W) → Γ(W) ⊕ M`. -/
private theorem thickBase_fromSpec_appLE (hW : IsAffineOpen W)
    (hle : ⊤ ≤ thickBase M hW.fromSpec ⁻¹ᵁ W) (f : Γ(Y, W)) :
    ((thickBase M hW.fromSpec).appLE W ⊤ hle).hom f =
      (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt Γ(Y, W) M))).inv.hom
        (algebraMap Γ(Y, W) (TrivSqZeroExt Γ(Y, W) M) f) := by
  have hc := Scheme.Hom.comp_appLE
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) (TrivSqZeroExt Γ(Y, W) M)))) hW.fromSpec
    W ⊤ hle
  refine (congrArg (fun g => g.hom f) hc).trans ?_
  rw [hW.fromSpec_app_self, Category.assoc]
  refine (congrArg (fun g => ((Scheme.ΓSpecIso Γ(Y, W)).inv ≫ g).hom f)
    (Scheme.Hom.map_appLE
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) (TrivSqZeroExt Γ(Y, W) M)))) hle
      (eqToHom hW.fromSpec_preimage_self).op)).trans ?_
  change ((Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) (TrivSqZeroExt Γ(Y, W) M)))).appLE ⊤
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W) (TrivSqZeroExt Γ(Y, W) M))) ⁻¹ᵁ ⊤)
      le_rfl).hom ((Scheme.ΓSpecIso Γ(Y, W)).inv.hom f) = _
  rw [Scheme.Hom.appLE_eq_app]
  exact (congrArg (fun g => g.hom f) (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap Γ(Y, W) (TrivSqZeroExt Γ(Y, W) M))))).symm

end FromSpec

section Point

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W : X.left.Opens}
  (hW : IsAffineOpen W)

set_option maxHeartbeats 400000 in
/-- Under tensor coordinates, the point `(x₀, s)` of `X ×_k Spec (k ⊕ N)`
given by the thick point over an affine open `W` acts on the sections over the
preimage of `W` by `a ⊗ h ↦ (a, 0) · ι(h)`, with `ι : k ⊕ N → A ⊕ N` the
inclusion. -/
private theorem thickPoint_appLE_symm :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    ∀ (N : Type u) [AddCommGroup N] [Module Γ(X.left, W) N] [Module Γ(X.left, W)ᵐᵒᵖ N]
      [IsCentralScalar Γ(X.left, W) N] [SMulCommClass Γ(X.left, W) Γ(X.left, W)ᵐᵒᵖ N]
      [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N] [IsScalarTower k Γ(X.left, W) N]
      [IsScalarTower k Γ(X.left, W)ᵐᵒᵖ N]
      (hU : ⊤ ≤ thickBase N hW.fromSpec ⁻¹ᵁ W),
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (pullback.fst X.hom (SquareZero.toBase k N) ≫ X.hom)
        (pullback.fst X.hom (SquareZero.toBase k N) ⁻¹ᵁ W)
      ∀ (eT : Γ(pullback X.hom (SquareZero.toBase k N),
          pullback.fst X.hom (SquareZero.toBase k N) ⁻¹ᵁ W) ≃ₐ[k]
            Γ(X.left, W) ⊗[k] TrivSqZeroExt k N),
        (∀ a, eT (((pullback.fst X.hom (SquareZero.toBase k N)).app W).hom a) =
          a ⊗ₜ[k] (1 : TrivSqZeroExt k N)) →
        (∀ h : TrivSqZeroExt k N,
          eT (((pullback.snd X.hom (SquareZero.toBase k N)).appLE ⊤
            (pullback.fst X.hom (SquareZero.toBase k N) ⁻¹ᵁ W) le_top).hom
              ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k N))).inv.hom h)) =
            (1 : Γ(X.left, W)) ⊗ₜ[k] h) →
        ∀ (a : Γ(X.left, W)) (h : TrivSqZeroExt k N),
          ((pullback.lift (thickBase N hW.fromSpec) (thickSnd k Γ(X.left, W) N)
              (thickBase_fac hW.fromSpec X.hom
                (AbelianDeformInvariantDifferentialsSupportPoints.specMap_algebraMap_eq
                  X.hom W hW).symm)).appLE
            (pullback.fst X.hom (SquareZero.toBase k N) ⁻¹ᵁ W) ⊤
            (hU.trans (congrArg (fun f => f ⁻¹ᵁ W) (pullback.lift_fst (thickBase N hW.fromSpec)
              (thickSnd k Γ(X.left, W) N) (thickBase_fac hW.fromSpec X.hom
                (AbelianDeformInvariantDifferentialsSupportPoints.specMap_algebraMap_eq
                  X.hom W hW).symm))).symm.le)).hom
            (eT.symm (a ⊗ₜ[k] h)) =
          (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt Γ(X.left, W) N))).inv.hom
            (algebraMap Γ(X.left, W) (TrivSqZeroExt Γ(X.left, W) N) a *
              (baseIncl : TrivSqZeroExt k N →ₐ[k] TrivSqZeroExt Γ(X.left, W) N) h) := by
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
  intro N _ _ _ _ _ _ _ _ _ _ hU
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom
    (pullback.fst X.hom (SquareZero.toBase k N) ≫ X.hom)
    (pullback.fst X.hom (SquareZero.toBase k N) ⁻¹ᵁ W)
  intro eT hfst hsnd a h
  rw [lift_appLE_symm X N (thickBase N hW.fromSpec) (thickSnd k Γ(X.left, W) N)
    (thickBase_fac hW.fromSpec X.hom
      (AbelianDeformInvariantDifferentialsSupportPoints.specMap_algebraMap_eq X.hom W hW).symm)
    W ⊤ hU eT hfst hsnd a h,
    thickBase_fromSpec_appLE hW hU a, thickSnd_appLE_top h, map_mul]

end Point

#print axioms thickBase_fac
#print axioms thickSnd_appLE_top
#print axioms thickBase_fromSpec_appLE
#print axioms thickPoint_appLE_symm

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportThickPoints

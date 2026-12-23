module

public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsStepsDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportSquareZero
public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
public import HodgeLean.Ported.Hironaka.Algebra.RegularSmooth.SmoothAt
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.LinearAlgebra.TensorProduct.Basis
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportSquareZero
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportTranslation
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportAffine
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportThickPoints

/-! # Proof targets: translation coordinates of thick points (unit U1: steps T7, T1) -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials

open AbelianDeformPolarisation (Lie identityStalkAlgebra)
open AbelianDeformInvariantDifferentialsSupportSquareZero (baseIncl)
open AbelianDeformInvariantDifferentialsSupportSquareZero AbelianDeformInvariantDifferentialsSupportTranslation
  AbelianDeformInvariantDifferentialsSupportAffine AbelianDeformInvariantDifferentialsSupportThickPoints

universe u

/-- Over a field, the contractions `rid ∘ (id ⊗ v)` with the functionals `v` on `V`
separate the points of `A ⊗[k] V` (coordinates in a basis of `V`). -/
private theorem tensor_ext_of_forall_rid_map {k A V : Type*} [Field k] [AddCommGroup A]
    [Module k A] [AddCommGroup V] [Module k V] {x y : A ⊗[k] V}
    (h : ∀ v : V →ₗ[k] k, TensorProduct.rid k A (TensorProduct.map LinearMap.id v x) =
      TensorProduct.rid k A (TensorProduct.map LinearMap.id v y)) : x = y := by
  classical
  let b := Module.Free.chooseBasis k V
  have key : ∀ (z : A ⊗[k] V) (i : Module.Free.ChooseBasisIndex k V),
      TensorProduct.equivFinsuppOfBasisRight b z i =
        TensorProduct.rid k A (TensorProduct.map LinearMap.id (b.coord i) z) := by
    intro z i
    induction z using TensorProduct.inductionOn with
    | tmul m n =>
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, TensorProduct.map_tmul,
        TensorProduct.rid_tmul, LinearMap.id_apply, Module.Basis.coord_apply]
    | add z₁ z₂ h₁ h₂ => rw [map_add, Finsupp.add_apply, h₁, h₂, map_add, map_add]
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext i
  rw [key, key, h]

set_option maxHeartbeats 400000 in
theorem translationDerivation_ext_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (W : X.left.affineOpens) :
    letI := identityStalkAlgebra X G
    letI := X.hom.sectionsAlgebra W.1
    ∀ E₁ E₂ : Derivation k Γ(X.left, W.1) (Γ(X.left, W.1) ⊗[k] IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k)))),
      (∀ v : Lie X G, IsTranslationDerivative X G v W.1 (fun f =>
        TensorProduct.rid k Γ(X.left, W.1) (TensorProduct.map LinearMap.id v (E₁ f)))) →
      (∀ v : Lie X G, IsTranslationDerivative X G v W.1 (fun f =>
        TensorProduct.rid k Γ(X.left, W.1) (TensorProduct.map LinearMap.id v (E₂ f)))) →
      E₁ = E₂ := by
  let _ := identityStalkAlgebra X G
  let _ := X.hom.sectionsAlgebra W.1
  intro E₁ E₂ h₁ h₂
  ext f
  refine tensor_ext_of_forall_rid_map fun v => ?_
  exact congrFun (AbelianDeformInvariantDifferentialsSupportAffine.isTranslationDerivative_unique X G v W
    _ _ (h₁ v) (h₂ v)) f

/-- The point `Spec B → Spec Γ(W) → Y` of a ring map `φ : Γ(W) → B` maps the whole of
`Spec B` into the affine open `W`. -/
private theorem top_le_specMap_fromSpec_preimage {Y : Scheme.{u}} {W : Y.Opens}
    (hW : IsAffineOpen W) {B : CommRingCat.{u}} (φ : Γ(Y, W) ⟶ B) :
    ⊤ ≤ (Spec.map φ ≫ hW.fromSpec) ⁻¹ᵁ W :=
  le_of_eq (by rw [Scheme.Hom.comp_preimage, hW.fromSpec_preimage_self, Scheme.Hom.preimage_top])

/-- On the sections over an affine open `W`, the point `Spec B → Spec Γ(W) → Y` of a ring
map `φ : Γ(W) → B` is `φ` followed by `B ≅ Γ(Spec B)`. -/
private theorem specMap_fromSpec_appLE {Y : Scheme.{u}} {W : Y.Opens} (hW : IsAffineOpen W)
    {B : CommRingCat.{u}} (φ : Γ(Y, W) ⟶ B) (hle : ⊤ ≤ (Spec.map φ ≫ hW.fromSpec) ⁻¹ᵁ W)
    (f : Γ(Y, W)) :
    ((Spec.map φ ≫ hW.fromSpec).appLE W ⊤ hle).hom f =
      (Scheme.ΓSpecIso B).inv.hom (φ.hom f) := by
  have hc := Scheme.Hom.comp_appLE (Spec.map φ) hW.fromSpec W ⊤ hle
  refine (congrArg (fun g => g.hom f) hc).trans ?_
  rw [hW.fromSpec_app_self, Category.assoc]
  refine (congrArg (fun g => ((Scheme.ΓSpecIso Γ(Y, W)).inv ≫ g).hom f)
    (Scheme.Hom.map_appLE (Spec.map φ) hle (eqToHom hW.fromSpec_preimage_self).op)).trans ?_
  change ((Spec.map φ).appLE ⊤ (Spec.map φ ⁻¹ᵁ ⊤) le_rfl).hom
    ((Scheme.ΓSpecIso Γ(Y, W)).inv.hom f) = _
  rw [Scheme.Hom.appLE_eq_app]
  exact (congrArg (fun g => g.hom f) (Scheme.ΓSpecIso_inv_naturality φ)).symm

set_option maxHeartbeats 400000 in
theorem mulRight_thickPoint_eq_derivationPoint_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (W : X.left.affineOpens) :
    letI := identityStalkAlgebra X G
    letI := X.hom.sectionsAlgebra W.1
    ∀ E : Derivation k Γ(X.left, W.1) (Γ(X.left, W.1) ⊗[k] IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k)))),
      (∀ v : Lie X G, IsTranslationDerivative X G v W.1 (fun f =>
        TensorProduct.rid k Γ(X.left, W.1) (TensorProduct.map LinearMap.id v (E f)))) →
      ∀ (N : Type u) [AddCommGroup N] [Module Γ(X.left, W.1) N] [Module Γ(X.left, W.1)ᵐᵒᵖ N]
        [IsCentralScalar Γ(X.left, W.1) N] [SMulCommClass Γ(X.left, W.1) Γ(X.left, W.1)ᵐᵒᵖ N]
        [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N] [IsScalarTower k Γ(X.left, W.1) N]
        [IsScalarTower k Γ(X.left, W.1)ᵐᵒᵖ N] (ψ : IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))) →ₗ[k] N)
        (g : Spec (CommRingCat.of (TrivSqZeroExt Γ(X.left, W.1) N)) ⟶
          pullback X.hom (SquareZero.toBase k N)),
        g ≫ pullback.fst X.hom (SquareZero.toBase k N) =
            Spec.map (CommRingCat.ofHom (algebraMap Γ(X.left, W.1) (TrivSqZeroExt Γ(X.left, W.1) N))) ≫
              W.2.fromSpec →
        g ≫ pullback.snd X.hom (SquareZero.toBase k N) =
            Spec.map (CommRingCat.ofHom (baseIncl : TrivSqZeroExt k N →ₐ[k]
              TrivSqZeroExt Γ(X.left, W.1) N).toRingHom) →
        g ≫ G.mulRight (SquareZero.toBase k N) ⟨(tangentPointOf X G N ψ).val,
            (tangentPointOf X G N ψ).property.1⟩ =
          Spec.map (CommRingCat.ofHom (derivationAlgHom
            ((ψ.liftBaseChange Γ(X.left, W.1)).compDer E)).toRingHom) ≫ W.2.fromSpec := by
  let _ := identityStalkAlgebra X G
  let _ := X.hom.sectionsAlgebra W.1
  intro E hE N _ _ _ _ _ _ _ _ _ _ ψ g hg₁ hg₂
  let C := IsLocalRing.CotangentSpace (X.left.presheaf.stalk
    (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k)))
  let _ : Module kᵐᵒᵖ C := Module.compHom C (RingEquiv.toOpposite k).symm.toRingHom
  let _ : IsCentralScalar k C := ⟨fun _ _ ↦ rfl⟩
  let p₀ : TangentPoints X.hom (G.one (𝟙 _)).val C := tangentPointOf X G C LinearMap.id
  -- every tangent point is the universal one pushed forward (naturality of the coordinates)
  have htp : ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]
      (φ : C →ₗ[k] V), tangentPointOf X G V φ = p₀.map φ := fun V _ _ _ _ φ =>
    (congrArg (tangentPointOf X G V) (LinearMap.comp_id φ).symm).trans
      (tangentPointOf_map X G C V φ LinearMap.id).symm
  -- step T7: `E` is the first-order translation by the universal tangent point
  have hE₀ : E = transDeriv X G C p₀ W.1 W.2 := by
    refine translationDerivation_ext_aux X G W E _ hE fun v => ?_
    convert isTranslationDerivative_transDeriv X G v W.1 W.2 using 2 with f
    rw [show AbelianDeformPolarisation.tangentPoint X G v = p₀.map v from htp k v]
    exact congrArg (TensorProduct.rid k Γ(X.left, W.1)) (transDeriv_map X G v p₀ W.1 W.2 f).symm
  -- the open sets
  have hU : ⊤ ≤ thickBase N W.2.fromSpec ⁻¹ᵁ W.1 :=
    top_le_specMap_fromSpec_preimage W.2 _
  have hpre := AbelianDeformInvariantDifferentialsSupportPoints.mulRight_tangent_preimage_eq X G
    (tangentPointOf X G N ψ) W.1
  have hg' : ⊤ ≤ g ⁻¹ᵁ (pullback.fst X.hom (SquareZero.toBase k N) ⁻¹ᵁ W.1) :=
    hU.trans (congrArg (fun f => f ⁻¹ᵁ W.1) hg₁).symm.le
  have hf : ⊤ ≤ (g ≫ G.mulRight (SquareZero.toBase k N) ⟨(tangentPointOf X G N ψ).val,
      (tangentPointOf X G N ψ).property.1⟩) ⁻¹ᵁ W.1 :=
    hg'.trans_eq (congrArg (fun U => g ⁻¹ᵁ U) hpre)
  have hc := Scheme.Hom.appLE_comp_appLE g (G.mulRight (SquareZero.toBase k N)
    ⟨(tangentPointOf X G N ψ).val, (tangentPointOf X G N ψ).property.1⟩) W.1 _ ⊤ hpre.le hg'
  -- `g` is the thick point `(x₀, s)`
  have hφ := (AbelianDeformInvariantDifferentialsSupportPoints.specMap_algebraMap_eq X.hom W.1
    W.2).symm
  obtain rfl : g = pullback.lift (thickBase N W.2.fromSpec) (thickSnd k Γ(X.left, W.1) N)
      (thickBase_fac W.2.fromSpec X.hom hφ) :=
    pullback.hom_ext (hg₁.trans (pullback.lift_fst _ _ _).symm)
      (hg₂.trans (pullback.lift_snd _ _ _).symm)
  -- tensor coordinates of the translate
  have hcoord : ∀ f : Γ(X.left, W.1),
      coord X N W.1 W.2 ((transApp X G N (tangentPointOf X G N ψ) W.1).hom f) =
        f ⊗ₜ[k] (1 : TrivSqZeroExt k N) + LinearMap.lTensor Γ(X.left, W.1)
          (TrivSqZeroExt.inrHom k N) (LinearMap.lTensor Γ(X.left, W.1) ψ (E f)) := by
    intro f
    refine (eq_reduction_add_sndPart _).trans ?_
    rw [reduction_transApp X G N (tangentPointOf X G N ψ) W.1 (coord X N W.1 W.2)
      (coord_fst X N W.1 W.2) (coord_snd X N W.1 W.2) f]
    congr 2
    change transDeriv X G N (tangentPointOf X G N ψ) W.1 W.2 f = _
    rw [htp N ψ]
    exact (transDeriv_map X G ψ p₀ W.1 W.2 f).trans (by subst hE₀; rfl)
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom
    (pullback.fst X.hom (SquareZero.toBase k N) ≫ X.hom)
    (pullback.fst X.hom (SquareZero.toBase k N) ⁻¹ᵁ W.1)
  -- the thick point on the first-order part
  have hlin : ∀ s : Γ(X.left, W.1) ⊗[k] C,
      ((pullback.lift (thickBase N W.2.fromSpec) (thickSnd k Γ(X.left, W.1) N)
          (thickBase_fac W.2.fromSpec X.hom hφ)).appLE _ ⊤ hg').hom
        ((coord X N W.1 W.2).symm (LinearMap.lTensor Γ(X.left, W.1) (TrivSqZeroExt.inrHom k N)
          (LinearMap.lTensor Γ(X.left, W.1) ψ s))) =
        (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt Γ(X.left, W.1) N))).inv.hom
          (TrivSqZeroExt.inr (ψ.liftBaseChange Γ(X.left, W.1) s)) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | add s₁ s₂ h₁ h₂ => simp only [map_add, TrivSqZeroExt.inr_add, h₁, h₂]
    | tmul a c =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, thickPoint_appLE_symm X W.2 N hU
        (coord X N W.1 W.2) (coord_fst X N W.1 W.2) (coord_snd X N W.1 W.2) a,
        LinearMap.liftBaseChange_tmul]
      congr 1
      have hb : (baseIncl : TrivSqZeroExt k N →ₐ[k] TrivSqZeroExt Γ(X.left, W.1) N)
          (TrivSqZeroExt.inrHom k N (ψ c)) = TrivSqZeroExt.inr (ψ c) :=
        TrivSqZeroExt.ext (by simp [fst_baseIncl]) (by simp [snd_baseIncl])
      exact (congrArg (fun y => algebraMap Γ(X.left, W.1) (TrivSqZeroExt Γ(X.left, W.1) N) a * y)
        hb).trans (TrivSqZeroExt.inl_mul_inr a (ψ c))
  refine hom_ext_of_appLE W.2 hf (top_le_specMap_fromSpec_preimage W.2 _)
    (CommRingCat.hom_ext (RingHom.ext fun f => ?_))
  refine (congrArg (fun φ => φ.hom f) hc.symm).trans (Eq.trans ?_
    (specMap_fromSpec_appLE W.2 (CommRingCat.ofHom (derivationAlgHom
      ((ψ.liftBaseChange Γ(X.left, W.1)).compDer E)).toRingHom) _ f).symm)
  change ((pullback.lift (thickBase N W.2.fromSpec) (thickSnd k Γ(X.left, W.1) N)
      (thickBase_fac W.2.fromSpec X.hom hφ)).appLE _ ⊤ hg').hom
    ((transApp X G N (tangentPointOf X G N ψ) W.1).hom f) = _
  rw [← (coord X N W.1 W.2).symm_apply_apply ((transApp X G N (tangentPointOf X G N ψ) W.1).hom f),
    hcoord, map_add, map_add, hlin, thickPoint_appLE_symm X W.2 N hU (coord X N W.1 W.2)
      (coord_fst X N W.1 W.2) (coord_snd X N W.1 W.2) f, ← map_add]
  congr 1
  rw [map_one, mul_one]
  rfl

#print axioms translationDerivation_ext_aux
#print axioms mulRight_thickPoint_eq_derivationPoint_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials

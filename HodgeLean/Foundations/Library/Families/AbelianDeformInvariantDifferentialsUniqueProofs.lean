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
import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsTranslateProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformTangentPointZero
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportSquareZero
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportTranslation
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportAffine
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportThickPoints

/-! # Proof targets: uniqueness of factorizations through the translation derivation (unit U2: steps T3, T4) -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials

open AbelianDeformPolarisation (Lie identityStalkAlgebra)
open AbelianDeformInvariantDifferentialsSupportSquareZero (baseIncl)
open AbelianDeformInvariantDifferentialsSupportSquareZero AbelianDeformInvariantDifferentialsSupportTranslation
  AbelianDeformInvariantDifferentialsSupportAffine AbelianDeformInvariantDifferentialsSupportThickPoints

universe u

/-- The base point `Spec k → Spec (k ⊕ N)` hits the closed point. -/
private theorem basePoint_base_closedPoint {k N : Type u} [Field k] [AddCommGroup N] [Module k N]
    [Module kᵐᵒᵖ N] [IsCentralScalar k N] :
    (SquareZero.basePoint k N).base (IsLocalRing.closedPoint k) =
      IsLocalRing.closedPoint (TrivSqZeroExt k N) := by
  have := IsLocalHom.of_surjective (TrivSqZeroExt.fstHom k k N).toRingHom
    (fun c => ⟨TrivSqZeroExt.inl c, rfl⟩)
  exact IsLocalRing.comap_closedPoint (TrivSqZeroExt.fstHom k k N).toRingHom

/-- An open set of `Spec (k ⊕ N)` that contains the image of the base point is everything. -/
private theorem top_le_preimage_of_basePoint {k N : Type u} [Field k] [AddCommGroup N]
    [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N] {Y : Scheme.{u}}
    (c : SquareZero.spec k N ⟶ Y) (U : Y.Opens)
    (h : (SquareZero.basePoint k N ≫ c).base (IsLocalRing.closedPoint k) ∈ U) :
    ⊤ ≤ c ⁻¹ᵁ U := by
  refine le_of_eq ((IsLocalRing.closedPoint_mem_iff (R := TrivSqZeroExt k N) (c ⁻¹ᵁ U)).1 ?_).symm
  rw [← basePoint_base_closedPoint]
  exact h

/-- Over a field, the map of global sections of `Spec (A ⊕ N) → Spec (k ⊕ N)` is injective
for nonzero `A`. -/
private theorem thickSnd_appLE_injective {k A N : Type u} [Field k] [CommRing A] [Algebra k A]
    [Nontrivial A] [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]
    [SMulCommClass A Aᵐᵒᵖ N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
    [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] (e : ⊤ ≤ thickSnd k A N ⁻¹ᵁ ⊤) :
    Function.Injective ((thickSnd k A N).appLE ⊤ ⊤ e).hom := by
  intro x y hxy
  have happ : (thickSnd k A N).appLE ⊤ ⊤ e = (thickSnd k A N).appTop := by
    change (thickSnd k A N).appLE ⊤ (thickSnd k A N ⁻¹ᵁ ⊤) le_rfl = _
    rw [Scheme.Hom.appLE_eq_app]
  have hn := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom
    (baseIncl : TrivSqZeroExt k N →ₐ[k] TrivSqZeroExt A N).toRingHom)
  have h1 := congrArg (fun φ => φ.hom x) hn
  have h2 := congrArg (fun φ => φ.hom y) hn
  have hxy' : (thickSnd k A N).appTop.hom x = (thickSnd k A N).appTop.hom y := by
    rw [← happ]
    exact hxy
  change (Scheme.ΓSpecIso _).hom.hom ((thickSnd k A N).appTop.hom x) =
    (baseIncl : TrivSqZeroExt k N →ₐ[k] TrivSqZeroExt A N) ((Scheme.ΓSpecIso _).hom.hom x) at h1
  change (Scheme.ΓSpecIso _).hom.hom ((thickSnd k A N).appTop.hom y) =
    (baseIncl : TrivSqZeroExt k N →ₐ[k] TrivSqZeroExt A N) ((Scheme.ΓSpecIso _).hom.hom y) at h2
  have h3 := baseIncl_injective (h1.symm.trans ((congrArg _ hxy').trans h2))
  have h4 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k N))).inv.hom h3
  rwa [CommRingCat.inv_hom_apply, CommRingCat.inv_hom_apply] at h4

/-- Two points `Spec (k ⊕ N) → Y` with the same reduction agree once they agree after the
inclusion `Spec (A ⊕ N) → Spec (k ⊕ N)`, for nonzero `A`. -/
private theorem eq_of_thickSnd_comp_eq {k A N : Type u} [Field k] [CommRing A] [Algebra k A]
    [Nontrivial A] [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]
    [SMulCommClass A Aᵐᵒᵖ N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
    [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] {Y : Scheme.{u}}
    (a b : SquareZero.spec k N ⟶ Y)
    (hab : SquareZero.basePoint k N ≫ a = SquareZero.basePoint k N ≫ b)
    (h : thickSnd k A N ≫ a = thickSnd k A N ≫ b) : a = b := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y)
    (x := (SquareZero.basePoint k N ≫ a).base (IsLocalRing.closedPoint k)) (U := ⊤) trivial
  have ha := top_le_preimage_of_basePoint a U hyU
  have hb := top_le_preimage_of_basePoint b U (by rw [← hab]; exact hyU)
  have e : ⊤ ≤ thickSnd k A N ⁻¹ᵁ ⊤ := le_of_eq (Scheme.Hom.preimage_top _).symm
  refine hom_ext_of_appLE hU ha hb (CommRingCat.hom_ext (RingHom.ext fun x => ?_))
  apply thickSnd_appLE_injective e
  have hca := Scheme.Hom.appLE_comp_appLE (thickSnd k A N) a U ⊤ ⊤ ha e
  have hcb := Scheme.Hom.appLE_comp_appLE (thickSnd k A N) b U ⊤ ⊤ hb e
  have heq := appLE_eq_of_eq h U ⊤
    (e.trans ((TopologicalSpace.Opens.map (thickSnd k A N).base).map (homOfLE ha)).le)
    (e.trans ((TopologicalSpace.Opens.map (thickSnd k A N).base).map (homOfLE hb)).le)
  exact congrArg (fun φ => φ.hom x) (hca.trans (heq.trans hcb.symm))

set_option maxHeartbeats 400000 in
theorem eq_zero_of_mulRight_thickPoint_eq_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (W : X.left.affineOpens) :
    letI := identityStalkAlgebra X G
    letI := X.hom.sectionsAlgebra W.1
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
          Spec.map (CommRingCat.ofHom (algebraMap Γ(X.left, W.1) (TrivSqZeroExt Γ(X.left, W.1) N))) ≫
            W.2.fromSpec →
        ψ = 0 := by
  let _ := identityStalkAlgebra X G
  let _ := X.hom.sectionsAlgebra W.1
  intro N _ _ _ _ _ _ _ _ _ _ ψ g hg₁ hg₂ hg
  rcases subsingleton_or_nontrivial Γ(X.left, W.1) with hA | hA
  · have := Module.subsingleton Γ(X.left, W.1) N
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  obtain ⟨q, hq⟩ : ∃ q, q = tangentPointOf X G N ψ := ⟨_, rfl⟩
  rw [← hq] at hg
  let t' := g ≫ (pullback.snd X.hom (SquareZero.toBase k N) ≫ SquareZero.toBase k N)
  -- the translate of the thick point is the product of `x₀` and `s ≫ q`
  have hmul := G.mul_natural (pullback.snd X.hom (SquareZero.toBase k N) ≫ SquareZero.toBase k N)
    t' g rfl (G.fstPoint (SquareZero.toBase k N))
    (G.sndPoint (SquareZero.toBase k N) ⟨q.val, q.property.1⟩)
  have h1 : G.mul t' (schemeHomOverComp g rfl (G.fstPoint (SquareZero.toBase k N)))
      (schemeHomOverComp g rfl (G.sndPoint (SquareZero.toBase k N) ⟨q.val, q.property.1⟩)) =
      schemeHomOverComp g rfl (G.fstPoint (SquareZero.toBase k N)) := by
    rw [← hmul]
    exact Subtype.ext (hg.trans hg₁.symm)
  -- cancellation in the point group
  have h2 : schemeHomOverComp g rfl (G.sndPoint (SquareZero.toBase k N) ⟨q.val, q.property.1⟩) =
      G.one t' := by
    let _ : Group (NeronModelInfra.SchemeHomOver t' X.hom) := G.pointGroup t'
    exact mul_eq_left.1 h1
  have h3 := G.one_natural (𝟙 (Spec (CommRingCat.of k))) t' t' (Category.comp_id t')
  have h4 : g ≫ pullback.snd X.hom (SquareZero.toBase k N) ≫ q.val =
      (g ≫ pullback.snd X.hom (SquareZero.toBase k N) ≫ SquareZero.toBase k N) ≫
        (G.one (𝟙 (Spec (CommRingCat.of k)))).val :=
    (congrArg (fun x : NeronModelInfra.SchemeHomOver t' X.hom => x.1) (h2.trans h3.symm) :)
  simp only [← Category.assoc, hg₂] at h4
  -- cancel `s`
  have h5 : q.val = SquareZero.toBase k N ≫ (G.one (𝟙 (Spec (CommRingCat.of k)))).val :=
    eq_of_thickSnd_comp_eq (A := Γ(X.left, W.1)) q.val
      (SquareZero.toBase k N ≫ (G.one (𝟙 (Spec (CommRingCat.of k)))).val)
      (by rw [q.property.2, SquareZero.basePoint_toBase_assoc]) (h4.trans (Category.assoc _ _ _))
  -- so `q` is the tangent point of `0`
  have h6 : q = tangentPointOf X G N 0 := by
    have h7 := tangentPointOf_map X G N N 0 ψ
    rw [LinearMap.zero_comp, ← hq] at h7
    rw [← h7]
    apply TangentPoints.ext
    rw [TangentPoints.map_coe, AbelianDeformTangentPointZero.specMap_zero_eq, Category.assoc,
      q.property.2]
    exact h5
  exact (tangentPointOf X G N).injective (hq.symm.trans h6)

set_option maxHeartbeats 400000 in
theorem translationDerivation_factor_eq_zero_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (W : X.left.affineOpens) :
    letI := identityStalkAlgebra X G
    letI := X.hom.sectionsAlgebra W.1
    ∀ E : Derivation k Γ(X.left, W.1) (Γ(X.left, W.1) ⊗[k] IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k)))),
      (∀ v : Lie X G, IsTranslationDerivative X G v W.1 (fun f =>
        TensorProduct.rid k Γ(X.left, W.1) (TensorProduct.map LinearMap.id v (E f)))) →
      ∀ (N : Type u) [AddCommGroup N] [Module Γ(X.left, W.1) N] [Module k N]
        [IsScalarTower k Γ(X.left, W.1) N] (ψ : IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))) →ₗ[k] N),
        (ψ.liftBaseChange Γ(X.left, W.1)).compDer E = 0 → ψ = 0 := by
  let _ := identityStalkAlgebra X G
  let _ := X.hom.sectionsAlgebra W.1
  intro E hE N _ _ _ _ ψ hψ
  let _ := opModule Γ(X.left, W.1) N
  let _ := opModule k N
  have := isCentralScalar_opModule Γ(X.left, W.1) N
  have := isCentralScalar_opModule k N
  have := smulCommClass_opModule Γ(X.left, W.1) N
  have := isScalarTower_opModule (S := k) Γ(X.left, W.1) N
  have hφ := (AbelianDeformInvariantDifferentialsSupportPoints.specMap_algebraMap_eq X.hom W.1
    W.2).symm
  let g := pullback.lift (thickBase N W.2.fromSpec) (thickSnd k Γ(X.left, W.1) N)
    (thickBase_fac W.2.fromSpec X.hom hφ)
  -- step T1 with `ψ_A ∘ E = 0`
  have hT1 := mulRight_thickPoint_eq_derivationPoint_aux X G W E hE N ψ g
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  rw [hψ] at hT1
  have h0 : (derivationAlgHom (0 : Derivation k Γ(X.left, W.1) N)).toRingHom =
      algebraMap Γ(X.left, W.1) (TrivSqZeroExt Γ(X.left, W.1) N) :=
    RingHom.ext fun a => TrivSqZeroExt.ext (fst_derivationAlgHom 0 a)
      ((snd_derivationAlgHom 0 a).trans (by simp [TrivSqZeroExt.algebraMap_eq_inl]))
  rw [h0] at hT1
  -- step T3
  exact eq_zero_of_mulRight_thickPoint_eq_aux X G W N ψ g (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) hT1

#print axioms eq_zero_of_mulRight_thickPoint_eq_aux
#print axioms translationDerivation_factor_eq_zero_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials

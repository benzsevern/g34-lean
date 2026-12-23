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
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian

/-! # Proof targets: affine derivation coordinates (unit U4: steps A0, A1, A2) -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials

open AbelianDeformPolarisation (Lie identityStalkAlgebra)
open AbelianDeformInvariantDifferentialsSupportSquareZero (baseIncl)

universe u

/-- A Noetherian local `k`-algebra `R` with a ring map `ψ` to a nontrivial ring such that
`ψ ∘ algebraMap k R` is surjective has residue field equal to the image of `k`, hence a
finite-dimensional cotangent space over `k` (support for step A0). -/
private theorem finiteDimensional_cotangentSpace_of_surjective_comp
    {k R K : Type*} [Field k] [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra k R]
    [CommRing K] [Nontrivial K] (ψ : R →+* K)
    (hψ : Function.Surjective (ψ.comp (algebraMap k R))) :
    FiniteDimensional k (IsLocalRing.CotangentSpace R) := by
  have hsurj : Function.Surjective (algebraMap k (IsLocalRing.ResidueField R)) := by
    intro z
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨c, hc⟩ := hψ (ψ s)
    refine ⟨c, ?_⟩
    rw [IsScalarTower.algebraMap_apply k R (IsLocalRing.ResidueField R),
      IsLocalRing.ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff]
    by_contra hmem
    have hu := (IsLocalRing.notMem_maximalIdeal.mp hmem).map ψ
    rw [map_sub, ← RingHom.comp_apply, hc, sub_self] at hu
    exact not_isUnit_zero hu
  have : Module.Finite k (IsLocalRing.ResidueField R) :=
    Module.Finite.of_surjective (Algebra.linearMap k _) hsurj
  have : IsScalarTower k (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R) :=
    IsScalarTower.of_algebraMap_smul fun r m => by
      rw [IsScalarTower.algebraMap_apply k R (IsLocalRing.ResidueField R), algebraMap_smul,
        algebraMap_smul]
  exact Module.Finite.trans (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R)

/-- Over a field `k`, the map from `k` to the stalk of `Spec k` at its point is surjective
(support for step A0). -/
private theorem surjective_ΓSpecIso_inv_germ (k : Type u) [Field k] (x : PrimeSpectrum k) :
    Function.Surjective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec (CommRingCat.of k)).presheaf.germ ⊤ x trivial).hom := by
  have hσ : ∀ c : k, ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec (CommRingCat.of k)).presheaf.germ ⊤ x trivial).hom c =
      (Spec.stalkIso (CommRingCat.of k) x).inv.hom
        (algebraMap k (Localization.AtPrime x.asIdeal) c) := fun c =>
    (congrArg (fun φ => CommRingCat.Hom.hom φ c)
      (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of k) x)).symm
  intro z
  obtain ⟨w, rfl⟩ : ∃ w, (Spec.stalkIso (CommRingCat.of k) x).inv.hom w = z :=
    ⟨(Spec.stalkIso (CommRingCat.of k) x).hom.hom z,
      congrArg (fun φ => CommRingCat.Hom.hom φ z) (Spec.stalkIso (CommRingCat.of k) x).hom_inv_id⟩
  obtain ⟨p, hp⟩ := IsLocalization.surj x.asIdeal.primeCompl w
  have hb : (p.2.1 : k) ≠ 0 := fun h0 =>
    Ideal.mem_primeCompl_iff.mp p.2.2 (by rw [h0]; exact x.asIdeal.zero_mem)
  refine ⟨p.1 * (p.2.1 : k)⁻¹, ?_⟩
  rw [hσ, map_mul, ← hp, mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, mul_one]

set_option maxHeartbeats 400000 in
theorem finiteDimensional_cotangentSpace_of_section_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
    (pt : Spec (CommRingCat.of k) ⟶ X.left) (hpt : pt ≫ X.hom = 𝟙 (Spec (CommRingCat.of k))) :
    letI : Algebra k (X.left.presheaf.stalk (pt.base (IsLocalRing.closedPoint k))) :=
      ((X.left.presheaf.germ ⊤ (pt.base (IsLocalRing.closedPoint k)) trivial).hom.comp
        (X.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra
    FiniteDimensional k (IsLocalRing.CotangentSpace
      (X.left.presheaf.stalk (pt.base (IsLocalRing.closedPoint k)))) := by
  let : Algebra k (X.left.presheaf.stalk (pt.base (IsLocalRing.closedPoint k))) :=
    ((X.left.presheaf.germ ⊤ (pt.base (IsLocalRing.closedPoint k)) trivial).hom.comp
      (X.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Nontrivial ((Spec (CommRingCat.of k)).presheaf.stalk (IsLocalRing.closedPoint k)) :=
    ((Spec (CommRingCat.of k)).isLocalRing (IsLocalRing.closedPoint k)).toNontrivial
  have key : ∀ (f : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)), f = 𝟙 _ →
      ∀ y, ((Spec (CommRingCat.of k)).presheaf.germ (f ⁻¹ᵁ ⊤) (IsLocalRing.closedPoint k)
        trivial).hom (f.appTop.hom y) =
        ((Spec (CommRingCat.of k)).presheaf.germ ⊤ (IsLocalRing.closedPoint k) trivial).hom y := by
    rintro f rfl y
    rfl
  have hcomp : ∀ c : k, (pt.stalkMap (IsLocalRing.closedPoint k)).hom
      (algebraMap k (X.left.presheaf.stalk (pt.base (IsLocalRing.closedPoint k))) c) =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec (CommRingCat.of k)).presheaf.germ ⊤ (IsLocalRing.closedPoint k) trivial).hom c :=
    fun c => (Scheme.Hom.germ_stalkMap_apply pt ⊤ (IsLocalRing.closedPoint k) trivial
      (X.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))).trans
      (key (pt ≫ X.hom) hpt ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))
  refine finiteDimensional_cotangentSpace_of_surjective_comp
    (pt.stalkMap (IsLocalRing.closedPoint k)).hom ?_
  intro z
  obtain ⟨c, rfl⟩ := surjective_ΓSpecIso_inv_germ k (IsLocalRing.closedPoint k) z
  exact ⟨c, hcomp c⟩

set_option maxHeartbeats 400000 in
theorem exists_derivation_tensor_dual_equiv_aux
    {k A C : Type u} [Field k] [CommRing A] [Algebra k A] [AddCommGroup C] [Module k C]
    [FiniteDimensional k C] (e : Ω[A⁄k] ≃ₗ[A] A ⊗[k] C) :
    ∃ Φ : A ⊗[k] (C →ₗ[k] k) ≃ₗ[k] Derivation k A (A ⊗[k] k),
      ∀ (f : A) (v : C →ₗ[k] k) (g : A),
        TensorProduct.rid k A (Φ (f ⊗ₜ[k] v) g) =
          f * TensorProduct.rid k A
            (TensorProduct.map LinearMap.id v (e (KaehlerDifferential.D k A g))) := by
  classical
  let e₁ : A ⊗[k] (C →ₗ[k] k) ≃ₗ[k] (C →ₗ[k] A) :=
    (TensorProduct.comm k A (C →ₗ[k] k)).trans (dualTensorHomEquiv k C A)
  let e₂ : (C →ₗ[k] A) ≃ₗ[A] (A ⊗[k] C →ₗ[A] A) := LinearMap.liftBaseChangeEquiv A
  let e₃ : (A ⊗[k] C →ₗ[A] A) ≃ₗ[A] (Ω[A⁄k] →ₗ[A] A ⊗[k] k) :=
    LinearEquiv.arrowCongr e.symm (TensorProduct.AlgebraTensorModule.rid k A A).symm
  let e₄ : (Ω[A⁄k] →ₗ[A] A ⊗[k] k) ≃ₗ[A] Derivation k A (A ⊗[k] k) :=
    KaehlerDifferential.linearMapEquivDerivation k A
  have hlift : ∀ (f : A) (v : C →ₗ[k] k) (y : A ⊗[k] C),
      (v.smulRight f).liftBaseChange A y =
        f * TensorProduct.rid k A (TensorProduct.map LinearMap.id v y) := by
    intro f v y
    induction y with
    | tmul a c =>
      simp only [LinearMap.liftBaseChange_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.rid_tmul, LinearMap.smulRight_apply, smul_eq_mul]
      simp only [Algebra.smul_def]
      ring
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  refine ⟨e₁.trans ((e₂.trans (e₃.trans e₄)).restrictScalars k), ?_⟩
  intro f v g
  change TensorProduct.rid k A ((TensorProduct.AlgebraTensorModule.rid k A A).symm
    ((v.smulRight f).liftBaseChange A (e (KaehlerDifferential.D k A g)))) = _
  rw [TensorProduct.AlgebraTensorModule.rid_symm_apply, TensorProduct.rid_tmul, one_smul, hlift]

set_option maxHeartbeats 400000 in
theorem restrictIdealCoefficient_translationFormula_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (C : Type u) [AddCommGroup C]
    [Module k C] {W W' : X.left.Opens} (h : W' ≤ W) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W'
    ∀ (e : Ω[Γ(X.left, W)⁄k] →ₗ[Γ(X.left, W)] Γ(X.left, W) ⊗[k] C)
      (e' : Ω[Γ(X.left, W')⁄k] →ₗ[Γ(X.left, W')] Γ(X.left, W') ⊗[k] C),
      (∀ f : Γ(X.left, W), e' (KaehlerDifferential.D k _ (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f)) =
        TensorProduct.map (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h).toLinearMap LinearMap.id
          (e (KaehlerDifferential.D k _ f))) →
      ∀ (f : Γ(X.left, W)) (v : C →ₗ[k] k) (δ : AbelianDeformGluing.derivationsAt X.hom k W)
        (δ' : AbelianDeformGluing.derivationsAt X.hom k W'),
        (∀ g, TensorProduct.rid k Γ(X.left, W) (δ g) = f * TensorProduct.rid k Γ(X.left, W)
          (TensorProduct.map LinearMap.id v (e (KaehlerDifferential.D k _ g)))) →
        (∀ g, TensorProduct.rid k Γ(X.left, W') (δ' g) = Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f *
          TensorProduct.rid k Γ(X.left, W')
            (TensorProduct.map LinearMap.id v (e' (KaehlerDifferential.D k _ g)))) →
        ∀ g : Γ(X.left, W),
          AbelianDeformGluing.restrictIdealCoefficient X.hom k h (δ g) = δ' (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h g) := by
  let := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
  let := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W'
  intro e e' he f v δ δ' hδ hδ' g
  set r := Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h with hr
  have key : ∀ x : Γ(X.left, W) ⊗[k] k, TensorProduct.rid k Γ(X.left, W')
      (TensorProduct.map r.toLinearMap LinearMap.id x) = r (TensorProduct.rid k Γ(X.left, W) x) := by
    intro x
    induction x with
    | tmul a c =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
        AlgHom.toLinearMap_apply, map_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hcomm : ∀ y : Γ(X.left, W) ⊗[k] C,
      TensorProduct.map LinearMap.id v (TensorProduct.map r.toLinearMap LinearMap.id y) =
        TensorProduct.map r.toLinearMap LinearMap.id (TensorProduct.map LinearMap.id v y) := by
    intro y
    induction y with
    | tmul a c => simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  apply (TensorProduct.rid k Γ(X.left, W')).injective
  change TensorProduct.rid k Γ(X.left, W') (TensorProduct.map r.toLinearMap LinearMap.id (δ g)) = _
  rw [hδ', key, hδ g, map_mul, he g, hcomm, key]

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials

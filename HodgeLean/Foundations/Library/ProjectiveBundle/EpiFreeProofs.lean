module

public import HodgeLean.Ported.Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeLean.Foundations.Library.BaseChange.ProjectiveSpaceComparison
import HodgeLean.Foundations.Library.Coherent.FreeSectionCoordinates
import HodgeLean.Ported.Hironaka.Algebra.SymmetricAlgebra.Away
import HodgeLean.Ported.Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Sections.AffineEpi
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-! # Proof targets for projectivizing epimorphisms and free sheaves -/

public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

open Scheme.Modules

private theorem gradedMap_surjective {R M N : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hf : Function.Surjective f) :
    Function.Surjective (SymmetricAlgebra.gradedMap (RingHom.id R) f) := by
  intro y
  induction y using SymmetricAlgebra.induction with
  | algebraMap r =>
    exact ⟨algebraMap R _ r, SymmetricAlgebra.gradedMap_algebraMap (RingHom.id R) f r⟩
  | ι y =>
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨SymmetricAlgebra.ι R M x, SymmetricAlgebra.gradedMap_ι (RingHom.id R) f x⟩
  | mul a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x * y, map_mul (SymmetricAlgebra.gradedMap (RingHom.id R) f) x y⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add (SymmetricAlgebra.gradedMap (RingHom.id R) f) x y⟩

section Epi

variable {X : Scheme.{u}} {E F : X.Modules} [E.IsQuasicoherent] [F.IsQuasicoherent]
  (q : E ⟶ F) [Epi q]

private def sectionLinearMap (U : X.Opens) : Γ(E, U) →ₗ[Γ(X, U)] Γ(F, U) :=
  (q.val.app (op U)).hom

private theorem epiSections_span (U : X.affineOpens) :
    Submodule.span Γ(X, U) (Set.range (sectionLinearMap q U)) = ⊤ := by
  have h := q.app_surjective_of_epi_of_isAffineOpen U U.2
  rw [Set.range_eq_univ.mpr (show Function.Surjective (sectionLinearMap q U) from h),
    Submodule.span_univ]

private noncomputable def epiChart (U : X.affineOpens) :
    (projectiveBundleFunctor F).obj U ⟶ (projectiveBundleFunctor E).obj U :=
  affineProjectiveBundle.mapHom (𝟙 Γ(X, U)) (sectionLinearMap q U) (epiSections_span q U)

private theorem epiChart_naturality {U V : X.affineOpens} (j : U ⟶ V) :
    (projectiveBundleFunctor F).map j ≫ epiChart q V =
      epiChart q U ≫ (projectiveBundleFunctor E).map j := by
  have hj : (U : X.Opens) ≤ V := j.le
  let ψ := X.presheaf.map (homOfLE hj).op
  let f := E.restrictionMap hj
  let g := F.restrictionMap hj
  let k : Γ(E, V) →ₛₗ[ψ.hom] Γ(F, U) := g.comp (sectionLinearMap q V)
  have hk (x : Γ(E, V)) : k x = sectionLinearMap q U (f x) :=
    (ConcreteCategory.congr_hom (q.val.naturality (homOfLE hj).op) x).symm
  have hf := Scheme.Modules.span_range_restrictionMap_eq_top E U.2 V.2 hj
  have hg := Scheme.Modules.span_range_restrictionMap_eq_top F U.2 V.2 hj
  have hrange : Set.range k = Set.range g := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨sectionLinearMap q V x, rfl⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := q.app_surjective_of_epi_of_isAffineOpen V V.2 y
      exact ⟨x, congrArg g hx⟩
  have hspan : Submodule.span Γ(X, U) (Set.range k) = ⊤ := by
    rw [hrange]
    exact hg
  change affineProjectiveBundle.mapHom ψ g hg ≫ epiChart q V =
    epiChart q U ≫ affineProjectiveBundle.mapHom ψ f hf
  unfold epiChart
  exact (affineProjectiveBundle.mapHom_eq_comp (Category.id_comp ψ).symm
    (sectionLinearMap q V) g k (fun _ => rfl) (epiSections_span q V) hg hspan).symm.trans
    (affineProjectiveBundle.mapHom_eq_comp (Category.comp_id ψ).symm
      f (sectionLinearMap q U) k hk hf (epiSections_span q U) hspan)

private noncomputable def epiNatTrans :
    (projectiveBundleGluingData F).functor ⟶ (projectiveBundleGluingData E).functor where
  app := epiChart q
  naturality _ _ j := epiChart_naturality q j

private theorem epiChart_toBase (U : X.affineOpens) :
    epiChart q U ≫ (projectiveBundleGluingData E).natTrans.app U =
      (projectiveBundleGluingData F).natTrans.app U := by
  change affineProjectiveBundle.mapHom (𝟙 Γ(X, U)) (sectionLinearMap q U) (epiSections_span q U) ≫
      (affineProjectiveBundle.π Γ(X, U) Γ(E, U) ≫ U.2.isoSpec.inv) =
    affineProjectiveBundle.π Γ(X, U) Γ(F, U) ≫ U.2.isoSpec.inv
  rw [affineProjectiveBundle.mapHom_π_assoc, Spec.map_id]
  exact congrArg (fun m : Spec Γ(X, U) ⟶ (U : X.Opens) =>
    affineProjectiveBundle.π Γ(X, U) Γ(F, U) ≫ m) (Category.id_comp U.2.isoSpec.inv)

private theorem isClosedImmersion_epiChart (U : X.affineOpens) :
    IsClosedImmersion (epiChart q U) := by
  exact Proj.isClosedImmersion_map_of_surjective
    (SymmetricAlgebra.gradedMap (RingHom.id Γ(X, U)) (sectionLinearMap q U))
    (SymmetricAlgebra.irrelevant_le_map_gradedMap _ _ (epiSections_span q U))
    (gradedMap_surjective _ (q.app_surjective_of_epi_of_isAffineOpen U U.2))

end Epi

theorem exists_isClosedImmersion_projectiveBundle_of_epi_aux
    {X : Scheme.{u}} {E F : X.Modules} [E.IsQuasicoherent] [F.IsQuasicoherent]
    (q : E ⟶ F) [Epi q] :
    ∃ j : F.projectiveBundle ⟶ E.projectiveBundle,
      IsClosedImmersion j ∧ j ≫ E.projectiveBundleπ = F.projectiveBundleπ := by
  let dE := projectiveBundleGluingData E
  let dF := projectiveBundleGluingData F
  let j : dF.glued ⟶ dE.glued := colimMap (epiNatTrans q)
  have hbase (U : X.affineOpens) : epiChart q U ≫ dE.natTrans.app U = dF.natTrans.app U :=
    epiChart_toBase q U
  have hι (U : X.affineOpens) :
      colimit.ι dF.functor U ≫ j = epiChart q U ≫ colimit.ι dE.functor U :=
    ι_colimMap (epiNatTrans q) U
  have hj : j ≫ dE.toBase = dF.toBase := by
    refine colimit.hom_ext fun U => ?_
    let iF : dF.functor.obj U ⟶ dF.glued := colimit.ι dF.functor U
    let iE : dE.functor.obj U ⟶ dE.glued := colimit.ι dE.functor U
    let g : dF.functor.obj U ⟶ dE.functor.obj U := epiChart q U
    let p : X.directedAffineCover.functorOfLocallyDirected.obj U ⟶ X :=
      X.directedAffineCover.f U
    have hChart : g ≫ dE.natTrans.app U = dF.natTrans.app U := hbase U
    have hComp : iF ≫ j = g ≫ iE := hι U
    have hE : iE ≫ dE.toBase = dE.natTrans.app U ≫ p := dE.ι_toBase U
    have hF : iF ≫ dF.toBase = dF.natTrans.app U ≫ p := dF.ι_toBase U
    change iF ≫ (j ≫ dE.toBase) = iF ≫ dF.toBase
    calc
      iF ≫ (j ≫ dE.toBase) = (iF ≫ j) ≫ dE.toBase := (Category.assoc _ _ _).symm
      _ = (g ≫ iE) ≫ dE.toBase := congrArg (fun a => a ≫ dE.toBase) hComp
      _ = g ≫ (iE ≫ dE.toBase) := Category.assoc _ _ _
      _ = g ≫ (dE.natTrans.app U ≫ p) := congrArg (fun a => g ≫ a) hE
      _ = (g ≫ dE.natTrans.app U) ≫ p := (Category.assoc _ _ _).symm
      _ = dF.natTrans.app U ≫ p := congrArg (fun a => a ≫ p) hChart
      _ = iF ≫ dF.toBase := hF.symm
  refine ⟨j, ?_, hj⟩
  refine IsZariskiLocalAtTarget.of_openCover dE.cover fun U => ?_
  have hsq : IsPullback (epiChart q U) (colimit.ι dF.functor U)
      (colimit.ι dE.functor U) j := by
    refine IsPullback.of_right (h₁₂ := dE.natTrans.app U) (h₂₂ := dE.toBase)
      (v₁₃ := X.directedAffineCover.f U) ?_ (hι U).symm
      (dE.isPullback_natTrans_ι_toBase U)
    exact Eq.mpr (congrArg₂ (fun a b => IsPullback a (colimit.ι dF.functor U)
      (X.directedAffineCover.f U) b) (hbase U) hj) (dF.isPullback_natTrans_ι_toBase U)
  exact (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
    (Arrow.isoMk (f := Arrow.mk (epiChart q U))
      (g := Arrow.mk (dE.cover.pullbackHom j U)) hsq.flip.isoPullback (Iso.refl _) (by
        simp only [Scheme.Cover.pullbackHom, Iso.refl_hom]
        exact hsq.flip.isoPullback_hom_snd))).mp (isClosedImmersion_epiChart q U)

section Free

open HodgeLean.Foundations.Library.Coherent

private noncomputable abbrev freeModule (X : Scheme.{0}) (n : ℕ) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) (Fin (n + 1))

private noncomputable def freeCoordinates {X : Scheme.{0}} (n : ℕ) (U : X.Opens) :
    Γ(freeModule X n, U) ≃ₗ[Γ(X, U)] (Fin (n + 1) → Γ(X, U)) :=
  { freeSectionCoordinates (R := X.ringCatSheaf) (I := Fin (n + 1)) (op U) with
    map_smul' := fun r z =>
      freeSectionCoordinates_smul (R := X.ringCatSheaf) (I := Fin (n + 1)) (op U) r z }

private noncomputable def freeBasis {X : Scheme.{0}} (n : ℕ) (U : X.Opens) :
    Module.Basis (Fin (n + 1)) Γ(X, U) Γ(freeModule X n, U) :=
  Module.Basis.ofEquivFun (freeCoordinates n U)

private theorem freeBasis_coordinate {X : Scheme.{0}} (n : ℕ) (U : X.Opens)
    (i j : Fin (n + 1)) :
    freeCoordinates n U (freeBasis n U i) j = if i = j then 1 else 0 := by
  have h := (freeBasis n U).equivFun_self i j
  simpa only [freeBasis, Module.Basis.equivFun_ofEquivFun] using h

private theorem freeBasis_restrict {X : Scheme.{0}} (n : ℕ) {U V : X.Opens} (h : U ≤ V)
    (i : Fin (n + 1)) :
    (freeModule X n).restrictionMap h (freeBasis n V i) = freeBasis n U i := by
  apply (freeCoordinates n U).injective
  funext j
  have hr :
      freeCoordinates n U ((freeModule X n).restrictionMap h (freeBasis n V i)) j =
        (X.ringCatSheaf.obj.map (homOfLE h).op)
          (freeCoordinates n V (freeBasis n V i) j) :=
    freeSectionCoordinates_restrict (R := X.ringCatSheaf) (I := Fin (n + 1))
      (homOfLE h).op (freeBasis n V i) j
  change freeCoordinates n U ((freeModule X n).restrictionMap h (freeBasis n V i)) j =
    freeCoordinates n U (freeBasis n U i) j
  rw [hr, freeBasis_coordinate, freeBasis_coordinate]
  split <;> simp

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def symToPolynomial {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (b : Module.Basis (Fin (n + 1)) R M) :
    SymmetricAlgebra.grading R M →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R where
  toRingHom := (SymmetricAlgebra.equivMvPolynomial b).toRingEquiv.toRingHom
  map_mem {k x} hx := by
    let e := SymmetricAlgebra.equivMvPolynomial b
    change e x ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R k
    have hgen (m : M) :
        e (SymmetricAlgebra.ι R M m) ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 1 := by
      let f : M →ₗ[R] MvPolynomial (Fin (n + 1)) R := e.toLinearMap.comp (SymmetricAlgebra.ι R M)
      change f m ∈ _
      rw [← b.sum_repr m, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [LinearMap.map_smul]
      apply Submodule.smul_mem
      change SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι R M (b i)) ∈ _
      rw [SymmetricAlgebra.equivMvPolynomial_ι_apply]
      exact MvPolynomial.isHomogeneous_X R i
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [e.commutes]
      exact MvPolynomial.isHomogeneous_C (Fin (n + 1)) r
    | add a c i ha hc h₁ h₂ =>
      rw [map_add]
      exact add_mem h₁ h₂
    | mem_mul a ha i c hc ih =>
      obtain ⟨m, rfl⟩ := ha
      rw [map_mul, Nat.succ_eq_add_one, Nat.add_comm i 1]
      exact SetLike.mul_mem_graded (hgen m) ih

private noncomputable def polynomialToSym {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (b : Module.Basis (Fin (n + 1)) R M) :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R →+*ᵍ SymmetricAlgebra.grading R M where
  toRingHom := (SymmetricAlgebra.equivMvPolynomial b).symm.toRingEquiv.toRingHom
  map_mem {k x} hx := by
    let e := SymmetricAlgebra.equivMvPolynomial b
    let y := DirectSum.decompose (SymmetricAlgebra.grading R M) (e.symm x) k
    have hy : e (y : SymmetricAlgebra R M) = x := by
      change symToPolynomial b
        (↑(DirectSum.decompose (SymmetricAlgebra.grading R M) (e.symm x) k)) = x
      rw [GradedRingHom.map_directSumDecompose]
      change ↑(DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (e (e.symm x)) k) = x
      rw [e.apply_symm_apply, DirectSum.decompose_of_mem_same _ hx]
    exact (e.injective (hy.trans (e.apply_symm_apply x).symm)) ▸ y.property

private theorem irrelevant_le_map_of_graded_surjective
    {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f := by
  change (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ _
  rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
  intro b hb
  simp only [Set.mem_iUnion] at hb
  obtain ⟨k, hk, hb⟩ := hb
  obtain ⟨a, rfl⟩ := hf b
  have hmap : f (DirectSum.decompose 𝒜 a k) = f a := by
    rw [f.map_directSumDecompose, DirectSum.decompose_of_mem_same ℬ hb]
  rw [← hmap]
  apply Ideal.mem_map_of_mem
  change (DirectSum.decompose 𝒜 a k : A) ∈ HomogeneousIdeal.irrelevant 𝒜
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply]
  exact DirectSum.decompose_of_mem_ne 𝒜 (DirectSum.decompose 𝒜 a k).property hk.ne'

private noncomputable def freeAffineIso {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (b : Module.Basis (Fin (n + 1)) R M) :
    affineProjectiveBundle R M ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) where
  hom := Proj.map (polynomialToSym b)
    (irrelevant_le_map_of_graded_surjective (polynomialToSym b)
      (SymmetricAlgebra.equivMvPolynomial b).symm.surjective)
  inv := Proj.map (symToPolynomial b)
    (irrelevant_le_map_of_graded_surjective (symToPolynomial b)
      (SymmetricAlgebra.equivMvPolynomial b).surjective)
  hom_inv_id := by
    rw [← Proj.map_comp, ← Proj.map_id]
    congr 1
    exact GradedRingHom.ext ((SymmetricAlgebra.equivMvPolynomial b).symm_apply_apply)
  inv_hom_id := by
    rw [← Proj.map_comp, ← Proj.map_id]
    congr 1
    exact GradedRingHom.ext ((SymmetricAlgebra.equivMvPolynomial b).apply_symm_apply)

private theorem freeAffineIso_π {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (b : Module.Basis (Fin (n + 1)) R M) :
    (freeAffineIso b).hom ≫ ProjSpace.π R n = affineProjectiveBundle.π R M := by
  change Proj.map (polynomialToSym b) _ ≫ _ = _
  rw [ProjSpace.π, affineProjectiveBundle.π, Proj.map_toSpecZero_assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  apply Subtype.ext
  exact (SymmetricAlgebra.equivMvPolynomial b).symm.commutes r

private noncomputable abbrev integralProj (n : ℕ) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0} ℤ))

set_option maxHeartbeats 400000 in
private noncomputable def toIntegralProj {X : Scheme.{0}} (n : ℕ) (U : X.affineOpens) :
    (projectiveBundleFunctor (freeModule X n)).obj U ⟶ integralProj n := by
  let e : affineProjectiveBundle Γ(X, U) Γ(freeModule X n, U) ≅
      Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(X, U)) :=
    freeAffineIso (R := Γ(X, U)) (M := Γ(freeModule X n, U)) (freeBasis (X := X) n U)
  let m : Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) Γ(X, U)) ⟶ integralProj n :=
    @ProjSpace.map (ULift.{0} ℤ) _ Γ(X, U) _ (ProjSpace.integerCoefficientAlgebra Γ(X, U)) n
  change affineProjectiveBundle Γ(X, U) Γ(freeModule X n, U) ⟶ integralProj n
  exact e.hom ≫ m

private theorem mvMapGraded_integer_C (R : Type) [CommRing R] (n : ℕ) (a : ULift.{0} ℤ) :
    @ProjSpace.mvMapGraded (ULift.{0} ℤ) _ R _ (ProjSpace.integerCoefficientAlgebra R) n
      (MvPolynomial.C a) = MvPolynomial.C (σ := Fin (n + 1)) (a.down : R) := by
  change MvPolynomial.map (@algebraMap (ULift.{0} ℤ) R _ _
    (ProjSpace.integerCoefficientAlgebra R)) (MvPolynomial.C a) = _
  rw [MvPolynomial.map_C]
  rfl

set_option maxHeartbeats 400000 in
private theorem toIntegralProj_naturality {X : Scheme.{0}} (n : ℕ)
    {U V : X.affineOpens} (j : U ⟶ V) :
    (projectiveBundleFunctor (freeModule X n)).map j ≫ toIntegralProj n V =
      toIntegralProj n U := by
  have hj : (U : X.Opens) ≤ V := j.le
  let ψ := (X.presheaf.map (homOfLE hj).op).hom
  let f := (freeModule X n).restrictionMap hj
  let s := SymmetricAlgebra.gradedMap ψ f
  let c (W : X.affineOpens) := @ProjSpace.mvMapGraded (ULift.{0} ℤ) _
    Γ(X, W) _ (ProjSpace.integerCoefficientAlgebra Γ(X, W)) n
  let t (W : X.affineOpens) := polynomialToSym (R := Γ(X, W))
    (M := Γ(freeModule X n, W)) (freeBasis (X := X) n W)
  have h : s.comp ((t V).comp (c V)) = (t U).comp (c U) := by
    apply GradedRingHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro a
      have hC (W : X.affineOpens) : c W (MvPolynomial.C a) =
          MvPolynomial.C (a.down : Γ(X, W)) :=
        mvMapGraded_integer_C Γ(X, W) n a
      change s (t V (c V (MvPolynomial.C a))) = t U (c U (MvPolynomial.C a))
      rw [hC V, hC U]
      change s ((SymmetricAlgebra.equivMvPolynomial (freeBasis (X := X) n V)).symm
        (algebraMap _ _ (a.down : Γ(X, V)))) =
        (SymmetricAlgebra.equivMvPolynomial (freeBasis (X := X) n U)).symm
          (algebraMap _ _ (a.down : Γ(X, U)))
      rw [AlgEquiv.commutes, AlgEquiv.commutes, SymmetricAlgebra.gradedMap_algebraMap, map_intCast]
    · intro i
      change s (t V (c V (MvPolynomial.X i))) = t U (c U (MvPolynomial.X i))
      rw [ProjSpace.mvMapGraded_X, ProjSpace.mvMapGraded_X]
      change s ((SymmetricAlgebra.equivMvPolynomial (freeBasis (X := X) n V)).symm
          (MvPolynomial.X i)) =
        (SymmetricAlgebra.equivMvPolynomial (freeBasis (X := X) n U)).symm (MvPolynomial.X i)
      rw [SymmetricAlgebra.equivMvPolynomial_symm_X, SymmetricAlgebra.equivMvPolynomial_symm_X,
        SymmetricAlgebra.gradedMap_ι, freeBasis_restrict]
  have hs := SymmetricAlgebra.irrelevant_le_map_gradedMap ψ f
    (Scheme.Modules.span_range_restrictionMap_eq_top (freeModule X n) U.2 V.2 hj)
  have hc (W : X.affineOpens) := @ProjSpace.irrelevant_le_map_mvMapGraded (ULift.{0} ℤ) _
    Γ(X, W) _ (ProjSpace.integerCoefficientAlgebra Γ(X, W)) n
  have ht (W : X.affineOpens) := irrelevant_le_map_of_graded_surjective (t W)
    (SymmetricAlgebra.equivMvPolynomial (freeBasis (X := X) n W)).symm.surjective
  have hct (W : X.affineOpens) := HomogeneousIdeal.irrelevant_le_map_comp (hc W) (ht W)
  have hmap :
      Proj.map (s.comp ((t V).comp (c V))) (HomogeneousIdeal.irrelevant_le_map_comp (hct V) hs) =
        Proj.map ((t U).comp (c U)) (hct U) := by
    congr 1
  exact (congrArg (fun k => Proj.map s hs ≫ k) (Proj.map_comp (c V) (t V) (hc V) (ht V)).symm).trans
    ((Proj.map_comp ((t V).comp (c V)) s (hct V) hs).symm.trans
      (hmap.trans (Proj.map_comp (c U) (t U) (hc U) (ht U))))

private theorem isPullback_toIntegralProj {X : Scheme.{0}} (n : ℕ) (U : X.affineOpens) :
    IsPullback ((projectiveBundleGluingData (freeModule X n)).natTrans.app U)
      (toIntegralProj n U) (terminal.from ((U : X.Opens) : Scheme))
      (terminal.from (integralProj n)) := by
  let e := freeAffineIso (R := Γ(X, U)) (M := Γ(freeModule X n, U)) (freeBasis (X := X) n U)
  have hπ : e.hom ≫ ProjSpace.π Γ(X, U) n = affineProjectiveBundle.π Γ(X, U) _ :=
    freeAffineIso_π _
  have h := ProjSpace.integerProjectiveSpace_isPullback Γ(X, U) n
  refine h.of_iso e.symm U.2.isoSpec.symm (Iso.refl _) (Iso.refl _) ?_ ?_
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  · change ProjSpace.π Γ(X, U) n ≫ U.2.isoSpec.inv =
      e.inv ≫ (affineProjectiveBundle.π Γ(X, U) _ ≫ U.2.isoSpec.inv)
    rw [← hπ, Category.assoc e.hom, Iso.inv_hom_id_assoc]
  · change _ ≫ 𝟙 _ = e.inv ≫ (e.hom ≫ _)
    rw [Iso.inv_hom_id_assoc, Category.comp_id]

end Free

theorem nonempty_projectiveBundleFreeIsoProjectiveSpace_aux (X : Scheme.{0}) (n : ℕ) :
    let E : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) (Fin (n + 1))
    Nonempty (Over.mk E.projectiveBundleπ ≅ Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) X)) := by
  let d := projectiveBundleGluingData (freeModule X n)
  let T := integralProj n
  let a := terminal.from X
  let b := terminal.from T
  let P := ProjectiveSpace (Fin (n + 1)) X
  let p : P ⟶ X := pullback.fst a b
  let s : P ⟶ T := pullback.snd a b
  let cc : Cocone d.functor :=
    { pt := T
      ι :=
        { app := toIntegralProj n
          naturality := fun _ _ j =>
            (toIntegralProj_naturality n j).trans (Category.comp_id _).symm } }
  let c : d.glued ⟶ T := colimit.desc d.functor cc
  let g : d.glued ⟶ P := pullback.lift d.toBase c (terminal.hom_ext _ _)
  have hg : g ≫ p = d.toBase := pullback.lift_fst _ _ _
  have hs : g ≫ s = c := pullback.lift_snd _ _ _
  let 𝒰 := X.directedAffineCover
  let 𝒱 : P.OpenCover := 𝒰.pullback₁ p
  have hgIso : IsIso g := by
    apply IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme) 𝒱
    intro U
    let i : d.functor.obj U ⟶ d.glued := colimit.ι d.functor U
    let t : d.functor.obj U ⟶ 𝒰.X U := d.natTrans.app U
    have ht : t ≫ 𝒰.f U = (i ≫ g) ≫ p := by
      rw [Category.assoc, hg]
      exact (d.ι_toBase U).symm
    have hc : i ≫ c = toIntegralProj n U := colimit.ι_desc _ _
    have hp : IsPullback t (i ≫ g) (𝒰.f U) p := by
      apply IsPullback.of_bot (h₃₁ := b) (v₂₂ := a) ?_ ht (IsPullback.of_hasPullback a b)
      have hproj : (i ≫ g) ≫ s = toIntegralProj n U :=
        (Category.assoc i g s).trans ((congrArg (fun m => i ≫ m) hs).trans hc)
      have hterm : 𝒰.f U ≫ a = terminal.from (𝒰.X U) := terminal.hom_ext _ _
      exact Eq.mpr (congrArg₂ (fun m f => IsPullback t m f b) hproj hterm)
        (isPullback_toIntegralProj n U)
    let k : d.functor.obj U ⟶ 𝒱.X U := pullback.lift (i ≫ g) t ht.symm
    have hk₁ : k ≫ 𝒱.f U = i ≫ g := pullback.lift_fst _ _ _
    have hk₂ : k ≫ 𝒰.pullbackHom p U = t := pullback.lift_snd _ _ _
    have hkIso : IsIso k := by
      have he : k = hp.flip.isoPullback.hom := by
        apply pullback.hom_ext
        · exact hk₁.trans hp.flip.isoPullback_hom_fst.symm
        · exact hk₂.trans hp.flip.isoPullback_hom_snd.symm
      rw [he]
      exact Iso.isIso_hom hp.flip.isoPullback
    have hk : IsPullback k i (𝒱.f U) g := by
      apply IsPullback.of_right (h₁₂ := 𝒰.pullbackHom p U) (h₂₂ := p) (v₁₃ := 𝒰.f U)
      · rw [hk₂, hg]
        exact d.isPullback_natTrans_ι_toBase U
      · exact hk₁
      · exact (IsPullback.of_hasPullback p (𝒰.f U)).flip
    let e : d.functor.obj U ≅ (𝒱.pullback₁ g).X U := hk.flip.isoPullback
    have he : e.hom ≫ 𝒱.pullbackHom g U = k := hk.flip.isoPullback_hom_snd
    have hlocal : 𝒱.pullbackHom g U = e.inv ≫ k :=
      (Iso.inv_hom_id_assoc e (𝒱.pullbackHom g U)).symm.trans
        (congrArg (fun m => e.inv ≫ m) he)
    change IsIso (𝒱.pullbackHom g U)
    exact hlocal.symm ▸ IsIso.comp_isIso' (Iso.isIso_inv e) hkIso
  exact ⟨Over.isoMk (@asIso _ _ _ _ g hgIso) hg⟩

end AlgebraicGeometry

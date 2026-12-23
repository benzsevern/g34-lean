/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_exists_app_eq_of_exact_of_app_eq_zero.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertSectionQuotientDefs
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Mathlib.AlgebraicGeometry.ResidueField
import HodgeLean.Foundations.Library.BaseChange.PushforwardBaseChangeClosedImmersion
import all HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientProofs
public import HodgeLean.Foundations.Library.BaseChange.AffineOpenTensorEquiv
import HodgeLean.Foundations.Library.BaseChange.AffinePullbackQuasicoherent
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Sections.AffineEpi
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentKernelGlobal
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.IsTensorProduct

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace HodgeLean.Foundations.Library.Hilbert

theorem residueFibre_specResidueField_iso_aux {S X : Scheme.{u}} [IsAffine S] (g : X ⟶ S)
    (y : S) (𝔭 : PrimeSpectrum Γ(S, ⊤)) (h𝔭 : S.isoSpec.hom y = 𝔭) :
    ∃ (ε : 𝔭.asIdeal.ResidueField ≃+* S.residueField y)
      (e : Limits.pullback g (S.fromSpecResidueField y) ≅
        Limits.pullback (g ≫ S.isoSpec.hom)
          (Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) 𝔭.asIdeal.ResidueField)),
      e.hom ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ ∧
      e.hom ≫ Limits.pullback.snd _ _ =
        Limits.pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (ε : _ →+* S.residueField y)) := by
  subst h𝔭
  let φ := S.isoSpec.hom
  let x := φ y
  haveI : x.asIdeal.IsPrime := x.isPrime
  let ψ : CommRingCat.of x.asIdeal.ResidueField ⟶ S.residueField y :=
    (Scheme.Spec.residueFieldIso Γ(S, ⊤) x).inv ≫ φ.residueFieldMap y
  haveI : IsIso ψ := by dsimp only [ψ]; infer_instance
  let ε : x.asIdeal.ResidueField ≃+* S.residueField y := (asIso ψ).commRingCatIsoToRingEquiv
  have hψ : CommRingCat.ofHom (ε : _ →+* S.residueField y) = ψ := rfl
  have hsq : S.fromSpecResidueField y ≫ φ =
      Spec.map ψ ≫ Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) x.asIdeal.ResidueField := by
    have h2 : Spec.map (Scheme.Spec.residueFieldIso Γ(S, ⊤) x).inv ≫
        Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) x.asIdeal.ResidueField =
        (Spec Γ(S, ⊤)).fromSpecResidueField x :=
      Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField _ _
    have h3 : Spec.map ψ = Spec.map (φ.residueFieldMap y) ≫
        Spec.map (Scheme.Spec.residueFieldIso Γ(S, ⊤) x).inv :=
      Spec.map_comp _ _
    rw [h3, Category.assoc, h2]
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ y).symm
  have h : IsPullback (pullback.fst g (S.fromSpecResidueField y))
      (pullback.snd g (S.fromSpecResidueField y) ≫ Spec.map ψ) (g ≫ φ)
      (Scheme.TwoAffineOpenCover.specMap Γ(S, ⊤) x.asIdeal.ResidueField) :=
    (IsPullback.of_hasPullback g (S.fromSpecResidueField y)).of_iso (Iso.refl _) (Iso.refl _)
      (asIso (Spec.map ψ)) (asIso φ) (by simp) (by simp) (by simp) (by simpa using hsq)
  refine ⟨ε, h.isoPullback, h.isoPullback_hom_fst, ?_⟩
  rw [h.isoPullback_hom_snd, hψ]

theorem affineRestriction_pullback_iso_aux {X X' Z Z' : Scheme.{0}} (i : Z ⟶ X) [IsAffineHom i]
    (i' : Z' ⟶ X') (c : Z' ⟶ Z) (a : X' ⟶ X) (h : IsPullback i' c a i) (M : X.Modules)
    [M.IsQuasicoherent] :
    ∃ e : (Scheme.Modules.pullback a).obj
        ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M)) ≅
        (Scheme.Modules.pushforward i').obj
          ((Scheme.Modules.pullback i').obj ((Scheme.Modules.pullback a).obj M)),
      (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) ≫ e.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction i').unit.app
          ((Scheme.Modules.pullback a).obj M) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  let adj' := Scheme.Modules.pullbackPushforwardAdjunction i'
  let N := (Scheme.Modules.pullback i).obj M
  haveI : N.IsQuasicoherent := GrassmannianDegreeQuotientProofs.pullbackQuasicoherent i M
  let e := Scheme.Modules.pullbackComp i' a ≪≫ Scheme.Modules.pullbackCongr h.w ≪≫
    (Scheme.Modules.pullbackComp c i).symm
  let B := Scheme.Modules.pushforwardBaseChangeMap i i' c a h.w N
  haveI : IsIso B := Scheme.Modules.pushforwardBaseChangeMap_isIso_of_affine i i' c a h N
    inferInstance
  refine ⟨asIso B ≪≫ (Scheme.Modules.pushforward i').mapIso (e.app M).symm, ?_⟩
  let g := e.hom.app ((Scheme.Modules.pushforward i).obj N) ≫
    (Scheme.Modules.pullback c).map (adj.counit.app N)
  let k := e.inv.app M
  have key : (Scheme.Modules.pullback i').map ((Scheme.Modules.pullback a).map (adj.unit.app M)) ≫
      g ≫ k = 𝟙 _ := by
    have h1 := e.hom.naturality_assoc (adj.unit.app M)
      ((Scheme.Modules.pullback c).map (adj.counit.app N) ≫ e.inv.app M)
    dsimp only [Functor.comp_map] at h1
    refine h1.trans ?_
    rw [← Functor.map_comp_assoc]
    erw [adj.left_triangle_components M]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact e.hom_inv_id_app M
  have L1 := adj'.homEquiv_naturality_left
    ((Scheme.Modules.pullback a).map (adj.unit.app M)) (g ≫ k)
  have L2 := adj'.homEquiv_naturality_right g k
  have L3 : (adj'.homEquiv _ _)
      (𝟙 ((Scheme.Modules.pullback i').obj ((Scheme.Modules.pullback a).obj M))) =
      adj'.unit.app ((Scheme.Modules.pullback a).obj M) :=
    adj'.homEquiv_id _
  calc (Scheme.Modules.pullback a).map (adj.unit.app M) ≫
        (asIso B ≪≫ (Scheme.Modules.pushforward i').mapIso (e.app M).symm).hom
      = (Scheme.Modules.pullback a).map (adj.unit.app M) ≫
          ((adj'.homEquiv _ _) g ≫ (Scheme.Modules.pushforward i').map k) := rfl
    _ = (adj'.homEquiv _ _)
          ((Scheme.Modules.pullback i').map ((Scheme.Modules.pullback a).map (adj.unit.app M)) ≫
            g ≫ k) :=
        (L1.trans (congrArg ((Scheme.Modules.pullback a).map (adj.unit.app M) ≫ ·) L2)).symm
    _ = (adj'.homEquiv _ _)
          (𝟙 ((Scheme.Modules.pullback i').obj ((Scheme.Modules.pullback a).obj M))) :=
        congrArg (adj'.homEquiv _ _) key
    _ = _ := L3

namespace HilbertFibreIdentificationProofs

/-- The sections of a kernel inject into the sections of the source. -/
theorem kernel_ι_app_injective {X : Scheme.{u}} {P Q : X.Modules} (φ : P ⟶ Q)
    (U : X.Opens) : Function.Injective ((kernel.ι φ).app U) := by
  haveI : (Scheme.Modules.toPresheaf X).Additive := ⟨by intros; rfl⟩
  have hK₁ := KernelFork.mapIsLimit _ (kernelIsKernel φ) (Scheme.Modules.toPresheaf X)
  have hPL : PreservesLimitsOfShape WalkingParallelPair
      ((CategoryTheory.evaluation _ AddCommGrpCat.{u}).obj (Opposite.op U) :
        TopCat.Presheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u}) :=
    evaluation_preservesLimitsOfShape _
  have : ((CategoryTheory.evaluation _ AddCommGrpCat.{u}).obj (Opposite.op U) :
      TopCat.Presheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u}).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_evaluation_obj (Opposite.op U)
  have hK' := KernelFork.mapIsLimit _ hK₁
    ((CategoryTheory.evaluation _ AddCommGrpCat.{u}).obj (Opposite.op U) :
      TopCat.Presheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u})
  exact (AddCommGrpCat.mono_iff_injective _).mp (Fork.IsLimit.mono hK')

/-- A section killed by a module map lifts to the kernel on the same open. -/
theorem exists_kernel_ι_app_eq {X : Scheme.{u}} {P Q : X.Modules} (φ : P ⟶ Q)
    (U : X.Opens) (m : Γ(P, U)) (hm : φ.app U m = 0) :
    ∃ e : Γ(kernel φ, U), (kernel.ι φ).app U e = m := by
  haveI : (Scheme.Modules.toPresheaf X).Additive := ⟨by intros; rfl⟩
  have hK : IsLimit (KernelFork.ofι (kernel.ι φ) (kernel.condition φ)) := kernelIsKernel φ
  have hK₁ := KernelFork.mapIsLimit _ hK (Scheme.Modules.toPresheaf X)
  have hPL : PreservesLimitsOfShape WalkingParallelPair
      ((CategoryTheory.evaluation _ AddCommGrpCat.{u}).obj (Opposite.op U) :
        TopCat.Presheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u}) :=
    evaluation_preservesLimitsOfShape _
  have : ((CategoryTheory.evaluation _ AddCommGrpCat.{u}).obj (Opposite.op U) :
      TopCat.Presheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u}).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_evaluation_obj (Opposite.op U)
  have hK' := KernelFork.mapIsLimit _ hK₁
    ((CategoryTheory.evaluation _ AddCommGrpCat.{u}).obj (Opposite.op U) :
      TopCat.Presheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u})
  let k : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ Γ(P, U) :=
    AddCommGrpCat.ofHom ((zmultiplesHom Γ(P, U) m).comp AddEquiv.ulift.toAddMonoidHom)
  have hk1 : k (ULift.up (1 : ℤ)) = m := by
    change (zmultiplesHom Γ(P, U) m) (1 : ℤ) = m
    rw [zmultiplesHom_apply, one_zsmul]
  have hk : k ≫ φ.app U = 0 := by
    ext ⟨z⟩
    change (φ.app U) ((zmultiplesHom Γ(P, U) m) z) = 0
    rw [zmultiplesHom_apply, map_zsmul, hm, smul_zero]
  refine ⟨(KernelFork.IsLimit.lift' hK' k hk).1 (ULift.up (1 : ℤ)), ?_⟩
  have h := (KernelFork.IsLimit.lift' hK' k hk).2
  have h' := congr($h (ULift.up (1 : ℤ)))
  rw [hk1] at h'
  exact h'

/-- A module map bijective on an open stays bijective on a basic open inside it, when both
sides localize there. -/
theorem bijective_app_basicOpen {X : Scheme.{u}} {P Q : X.Modules} (φ : P ⟶ Q)
    {V : X.Opens} (g : Γ(X, V)) (hP : Scheme.Modules.BasicOpenLocalization P V g)
    (hQ : Scheme.Modules.BasicOpenLocalization Q V g) (hφ : Function.Bijective (φ.app V)) :
    Function.Bijective (φ.app (X.basicOpen g)) := by
  have hnat : ∀ y : Γ(P, V), φ.app (X.basicOpen g)
      (P.presheaf.map (homOfLE (X.basicOpen_le g)).op y) =
        Q.presheaf.map (homOfLE (X.basicOpen_le g)).op (φ.app V y) := fun y =>
    congrArg (fun k => k y) (φ.mapPresheaf.naturality (homOfLE (X.basicOpen_le g)).op)
  have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le g)).op g) :=
    X.toRingedSpace.isUnit_res_basicOpen g
  constructor
  · refine (injective_iff_map_eq_zero (φ.app (X.basicOpen g)).hom).mpr ?_
    intro x hx
    obtain ⟨n, y, hy⟩ := hP.1 x
    have h1 : Q.presheaf.map (homOfLE (X.basicOpen_le g)).op (φ.app V y) = 0 := by
      rw [← hnat, hy, Scheme.Modules.Hom.app_smul,
        show φ.app (X.basicOpen g) x = 0 from hx, smul_zero]
    obtain ⟨m, hm⟩ := hQ.2 (φ.app V y) h1
    have h2 : (g ^ m) • y = 0 := by
      apply hφ.1
      rw [Scheme.Modules.Hom.app_smul, hm, map_zero]
    have h3 : (X.presheaf.map (homOfLE (X.basicOpen_le g)).op (g ^ m) *
        X.presheaf.map (homOfLE (X.basicOpen_le g)).op (g ^ n)) • x = 0 := by
      rw [mul_smul, ← hy, ← Scheme.Modules.map_smul, h2, map_zero]
    have hunit : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le g)).op (g ^ m) *
        X.presheaf.map (homOfLE (X.basicOpen_le g)).op (g ^ n)) := by
      rw [map_pow, map_pow]
      exact (hu.pow m).mul (hu.pow n)
    exact hunit.smul_eq_zero.mp h3
  · intro z
    obtain ⟨n, w, hw⟩ := hQ.1 z
    obtain ⟨y, rfl⟩ := hφ.2 w
    obtain ⟨v, hv⟩ := hu.pow n
    refine ⟨(↑v⁻¹ : Γ(X, X.basicOpen g)) • P.presheaf.map (homOfLE (X.basicOpen_le g)).op y, ?_⟩
    rw [Scheme.Modules.Hom.app_smul, hnat, hw, map_pow, ← hv, smul_smul, Units.inv_mul,
      one_smul]

/-- A map of quasicoherent modules that is bijective on the opens of an affine open cover is an
isomorphism. -/
theorem isIso_of_bijective_app_of_affine_cover {X : Scheme.{u}} {P Q : X.Modules}
    [P.IsQuasicoherent] [Q.IsQuasicoherent] (φ : P ⟶ Q) (S : Set X.Opens)
    (hS : ∀ V ∈ S, IsAffineOpen V) (hcov : ∀ x : X, ∃ V ∈ S, x ∈ V)
    (hbij : ∀ V ∈ S, Function.Bijective (φ.app V)) : IsIso φ := by
  let C := {D : X.Opens | ∃ V ∈ S, ∃ g : Γ(X, V), D = X.basicOpen g}
  have hC : TopologicalSpace.Opens.IsBasis C := by
    apply TopologicalSpace.Opens.isBasis_iff_nbhd.mpr
    intro W x hx
    obtain ⟨V, hV, hxV⟩ := hcov x
    obtain ⟨g, hgW, hxg⟩ := (hS V hV).exists_basicOpen_le (V := W) ⟨x, hx⟩ hxV
    exact ⟨X.basicOpen g, ⟨V, hV, g, rfl⟩, hxg, hgW⟩
  haveI : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map φ) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (B := fun D : C => D.1)
      (by simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using hC)
    intro D
    obtain ⟨V, hV, g, hD⟩ := D.property
    have hb : Function.Bijective (φ.app D.1) := by
      rw [hD]
      exact bijective_app_basicOpen φ g
        (Scheme.Modules.basicOpenLocalization_of_isQuasicoherent P ⟨V, hS V hV⟩ g)
        (Scheme.Modules.basicOpenLocalization_of_isQuasicoherent Q ⟨V, hS V hV⟩ g)
        (hbij V hV)
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hb
  haveI : IsIso ((Scheme.Modules.toPresheaf X).map φ) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map φ)))
  exact isIso_of_reflects_iso φ (Scheme.Modules.toPresheaf X)

open Scheme.Modules Scheme.Modules.AffinePullbackQuasicoherent in
/-- Pullback of a quasicoherent module along any morphism of schemes is quasicoherent. -/
theorem pullback_isQuasicoherent {X Y : Scheme.{u}} (g : X ⟶ Y) (M : Y.Modules)
    [M.IsQuasicoherent] : ((Scheme.Modules.pullback g).obj M).IsQuasicoherent := by
  classical
  let N := (Scheme.Modules.pullback g).obj M
  let B := {UV : Y.affineOpens × X.affineOpens // UV.2.1 ≤ g ⁻¹ᵁ UV.1.1}
  let W (i : B) : X.Opens := i.1.2.1
  have hc : (⨆ i, W i) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open
        (show g x ∈ (⊤ : Y.Opens) from trivial) (⊤ : Y.Opens).isOpen
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ g ⁻¹ᵁ U from hxU) (g ⁻¹ᵁ U).isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hVU⟩, hxV⟩
  let Q : N.QuasicoherentData :=
    { I := B
      X := W
      coversTop := by rwa [Opens.coversTop_iff]
      presentation := fun i => by
        let U := i.1.1.1
        let V := W i
        have hU : IsAffineOpen U := i.1.1.2
        have hV : IsAffineOpen V := i.1.2.2
        let ε := g.appLE U V i.2
        let M₀ := (Scheme.Modules.pullback hU.fromSpec).obj M
        letI : M₀.IsQuasicoherent := BaseChange.affineChartPullback_quasicoherent M U hU
        let M₁ := (Scheme.Modules.pullback (Spec.map ε)).obj M₀
        letI : M₁.IsQuasicoherent :=
          affineSpecPullback_isQuasicoherent Γ(Y, U) Γ(X, V) ε M₀
        let e := (restrictFunctorIsoPullback hV.fromSpec).app N ≪≫
          (pullbackComp hV.fromSpec g).app M ≪≫
          (pullbackCongr (IsAffineOpen.SpecMap_appLE_fromSpec g hU hV i.2).symm).app M ≪≫
          ((pullbackComp (Spec.map ε) hU.fromSpec).app M).symm
        letI : (N.restrict hV.fromSpec).IsQuasicoherent :=
          (SheafOfModules.isQuasicoherent (Spec Γ(X, V)).ringCatSheaf).prop_of_iso
            ((sheafOfModulesEquivalence (Spec Γ(X, V))).functor.mapIso e.symm)
            (inferInstanceAs M₁.IsQuasicoherent)
        exact pullbackPresentationOfAffineRestriction N V hV
          (pullbackPresentationOfSpec (N.restrict hV.fromSpec)) }
  exact Q.isQuasicoherent

/-- The section map of a module morphism on an open, linear over the sections of the structure
sheaf on that open. -/
def sectionLinearMap {X : Scheme.{u}} {P Q : X.Modules} (φ : P ⟶ Q) (U : X.Opens) :
    Γ(P, U) →ₗ[Γ(X, U)] Γ(Q, U) where
  toFun x := φ.app U x
  map_add' x y := (φ.app U).hom.map_add x y
  map_smul' r x := Scheme.Modules.Hom.app_smul φ r x

/-- The tensor coordinates of the pulled-back sections over the preimage of an affine open are
natural in the module. -/
theorem affineOpenTensorEquiv_naturality {X Y : Scheme.{u}} (p : Y ⟶ X) {P Q : X.Modules}
    [P.IsQuasicoherent] [Q.IsQuasicoherent] (φ : P ⟶ Q) (U : X.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen (p ⁻¹ᵁ U)) :
    letI : Algebra Γ(X, U) Γ(Y, p ⁻¹ᵁ U) := (p.app U).hom.toAlgebra
    ∀ t : Γ(Y, p ⁻¹ᵁ U) ⊗[Γ(X, U)] Γ(P, U),
      ((Scheme.Modules.pullback p).map φ).app (p ⁻¹ᵁ U)
          (BaseChange.affineOpenTensorEquiv p P U hU hV t) =
        BaseChange.affineOpenTensorEquiv p Q U hU hV
          ((sectionLinearMap φ U).baseChange Γ(Y, p ⁻¹ᵁ U) t) := by
  letI : Algebra Γ(X, U) Γ(Y, p ⁻¹ᵁ U) := (p.app U).hom.toAlgebra
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c s =>
    have ht : c ⊗ₜ[Γ(X, U)] s = c • ((1 : Γ(Y, p ⁻¹ᵁ U)) ⊗ₜ[Γ(X, U)] s) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hu := congrArg (fun k => k.app U s)
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.naturality φ)
    change ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app Q).app U (φ.app U s) =
      ((Scheme.Modules.pullback p).map φ).app (p ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app P).app U s) at hu
    have hL : ((Scheme.Modules.pullback p).map φ).app (p ⁻¹ᵁ U)
        (BaseChange.affineOpenTensorEquiv p P U hU hV (c ⊗ₜ[Γ(X, U)] s)) =
        c • ((Scheme.Modules.pullback p).map φ).app (p ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app P).app U s) := by
      rw [ht, map_smul, Scheme.Modules.Hom.app_smul, BaseChange.affineOpenTensorEquiv_one_tmul]
    have hs : sectionLinearMap φ U s = φ.app U s := rfl
    have hR : BaseChange.affineOpenTensorEquiv p Q U hU hV
        ((sectionLinearMap φ U).baseChange Γ(Y, p ⁻¹ᵁ U) (c ⊗ₜ[Γ(X, U)] s)) =
        c • ((Scheme.Modules.pullback p).map φ).app (p ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app P).app U s) := by
      rw [ht, map_smul, map_smul, LinearMap.baseChange_tmul,
        BaseChange.affineOpenTensorEquiv_one_tmul, hs, hu]
    rw [hL, hR]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Over a pushout of rings `C = A ⊗_R B`, base change from `B` to `C` keeps a short exact
sequence of `B`-modules left exact when its last term is flat over `R`. -/
theorem baseChange_injective_exact_of_pushout (R A B C : Type u) [CommRing R] [CommRing A]
    [CommRing B] [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A C]
    [Algebra B C] [IsScalarTower R A C] [IsScalarTower R B C] [Algebra.IsPushout R A B C]
    {K M N : Type u} [AddCommGroup K] [AddCommGroup M] [AddCommGroup N] [Module B K]
    [Module B M] [Module B N] [Module R K] [Module R M] [Module R N] [IsScalarTower R B K]
    [IsScalarTower R B M] [IsScalarTower R B N] [Module.Flat R N]
    (ι : K →ₗ[B] M) (q : M →ₗ[B] N) (hι : Function.Injective ι) (hex : Function.Exact ι q)
    (hq : Function.Surjective q) :
    Function.Injective (ι.baseChange C) ∧ Function.Exact (ι.baseChange C) (q.baseChange C) := by
  constructor
  · have hR : Function.Injective ((ι.restrictScalars R).lTensor A) :=
      LinearMap.lTensor_injective_of_exact_of_flat (q.restrictScalars R) hq
        (ι.restrictScalars R) hι hex A
    have hcomm : ∀ x : A ⊗[R] K,
        ι.baseChange C ((Algebra.IsPushout.cancelBaseChange R A B C K).symm x) =
          (Algebra.IsPushout.cancelBaseChange R A B C M).symm
            ((ι.restrictScalars R).lTensor A x) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul s k =>
        simp only [Algebra.IsPushout.cancelBaseChange_symm_tmul, LinearMap.baseChange_tmul,
          LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply]
      | add x y hx hy => simp only [map_add, hx, hy]
    intro x y hxy
    have h1 := hcomm (Algebra.IsPushout.cancelBaseChange R A B C K x)
    have h2 := hcomm (Algebra.IsPushout.cancelBaseChange R A B C K y)
    rw [LinearEquiv.symm_apply_apply] at h1 h2
    rw [h1, h2] at hxy
    exact (Algebra.IsPushout.cancelBaseChange R A B C K).injective
      (hR ((Algebra.IsPushout.cancelBaseChange R A B C M).symm.injective hxy))
  · rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
    exact _root_.lTensor_exact C hex hq

/-- Over the preimage of an affine open under a base change along an affine scheme, pulling back
keeps a short exact sequence of quasicoherent sections left exact when the last term has flat
sections over the base. -/
theorem pullback_sections_exact_of_flat {R : Type u} [CommRing R] {X X' Y' : Scheme.{u}}
    [IsAffine Y'] (f : X ⟶ Spec (.of R)) (f' : X' ⟶ Y') (a : X' ⟶ X)
    (b : Y' ⟶ Spec (.of R)) (h : IsPullback f' a b f) {K M N : X.Modules}
    [K.IsQuasicoherent] [M.IsQuasicoherent] [N.IsQuasicoherent] (ι : K ⟶ M) (q : M ⟶ N)
    (U : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (a ⁻¹ᵁ U))
    (hι : Function.Injective (ι.app U)) (hex : Function.Exact (ι.app U) (q.app U))
    (hq : Function.Surjective (q.app U))
    (hN : Module.Flat R (Scheme.Modules.sectionModuleOverBase f N U)) :
    Function.Injective (((Scheme.Modules.pullback a).map ι).app (a ⁻¹ᵁ U)) ∧
      Function.Exact (((Scheme.Modules.pullback a).map ι).app (a ⁻¹ᵁ U))
        (((Scheme.Modules.pullback a).map q).app (a ⁻¹ᵁ U)) := by
  have hUY : a ⁻¹ᵁ U = f' ⁻¹ᵁ ⊤ ⊓ a ⁻¹ᵁ U := by simp
  have hUST : U ≤ f ⁻¹ᵁ ⊤ := by simp
  have hUSX : (⊤ : Y'.Opens) ≤ b ⁻¹ᵁ ⊤ := by simp
  have hpush := (isIso_pushoutSection_iff h hUST hUSX hUY).mp
    (isIso_pushoutSection_of_isAffineOpen h hUST hUSX hUY (isAffineOpen_top _) hU
      (isAffineOpen_top _))
  let e := Scheme.ΓSpecIso (CommRingCat.of R)
  letI : Algebra R Γ(Y', ⊤) := (e.inv ≫ b.appLE ⊤ ⊤ hUSX).hom.toAlgebra
  letI : Algebra R Γ(X, U) := (f.constToPresheaf.app (Opposite.op U)).hom.toAlgebra
  letI : Algebra Γ(X, U) Γ(X', a ⁻¹ᵁ U) := (a.app U).hom.toAlgebra
  letI : Algebra Γ(Y', ⊤) Γ(X', a ⁻¹ᵁ U) :=
    (f'.appLE ⊤ (a ⁻¹ᵁ U) (by simp)).hom.toAlgebra
  letI : Algebra R Γ(X', a ⁻¹ᵁ U) :=
    ((algebraMap Γ(Y', ⊤) Γ(X', a ⁻¹ᵁ U)).comp (algebraMap R Γ(Y', ⊤))).toAlgebra
  haveI : IsScalarTower R Γ(Y', ⊤) Γ(X', a ⁻¹ᵁ U) := IsScalarTower.of_algebraMap_eq' rfl
  have hpush' : IsPushout (e.inv ≫ b.appLE ⊤ ⊤ hUSX) (f.constToPresheaf.app (Opposite.op U))
      (f'.appLE ⊤ (a ⁻¹ᵁ U) (by simp)) (a.app U) := by
    rw [← a.appLE_eq_app]
    refine IsPushout.of_iso hpush e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · change f.appLE ⊤ U hUST ≫ 𝟙 _ = e.hom ≫ (e.inv ≫ f.appLE ⊤ U le_top)
      simp
    · simp
    · simp
  haveI : IsScalarTower R Γ(X, U) Γ(X', a ⁻¹ᵁ U) :=
    IsScalarTower.of_algebraMap_eq' (by exact congrArg CommRingCat.Hom.hom hpush'.w)
  haveI : Algebra.IsPushout R Γ(Y', ⊤) Γ(X, U) Γ(X', a ⁻¹ᵁ U) :=
    CommRingCat.isPushout_iff_isPushout.mp hpush'
  letI : Module R Γ(K, U) := Module.compHom Γ(K, U) (algebraMap R Γ(X, U))
  letI : Module R Γ(M, U) := Module.compHom Γ(M, U) (algebraMap R Γ(X, U))
  letI : Module R Γ(N, U) := Module.compHom Γ(N, U) (algebraMap R Γ(X, U))
  haveI : IsScalarTower R Γ(X, U) Γ(K, U) := IsScalarTower.of_compHom R Γ(X, U) Γ(K, U)
  haveI : IsScalarTower R Γ(X, U) Γ(M, U) := IsScalarTower.of_compHom R Γ(X, U) Γ(M, U)
  haveI : IsScalarTower R Γ(X, U) Γ(N, U) := IsScalarTower.of_compHom R Γ(X, U) Γ(N, U)
  haveI : Module.Flat R Γ(N, U) := hN
  obtain ⟨hinj, hexact⟩ := baseChange_injective_exact_of_pushout R Γ(Y', ⊤) Γ(X, U)
    Γ(X', a ⁻¹ᵁ U) (sectionLinearMap ι U) (sectionLinearMap q U) hι hex hq
  have nι := affineOpenTensorEquiv_naturality a ι U hU hV
  have nq := affineOpenTensorEquiv_naturality a q U hU hV
  constructor
  · intro x y hxy
    have h1 := nι ((BaseChange.affineOpenTensorEquiv a K U hU hV).symm x)
    have h2 := nι ((BaseChange.affineOpenTensorEquiv a K U hU hV).symm y)
    rw [LinearEquiv.apply_symm_apply] at h1 h2
    rw [h1, h2] at hxy
    exact (BaseChange.affineOpenTensorEquiv a K U hU hV).symm.injective
      (hinj ((BaseChange.affineOpenTensorEquiv a M U hU hV).injective hxy))
  · intro m
    constructor
    · intro hm
      have h1 := nq ((BaseChange.affineOpenTensorEquiv a M U hU hV).symm m)
      rw [LinearEquiv.apply_symm_apply, hm] at h1
      have h2 : (sectionLinearMap q U).baseChange Γ(X', a ⁻¹ᵁ U)
          ((BaseChange.affineOpenTensorEquiv a M U hU hV).symm m) = 0 :=
        (BaseChange.affineOpenTensorEquiv a N U hU hV).injective (h1.symm.trans (map_zero _).symm)
      obtain ⟨t, ht⟩ := (hexact _).mp h2
      refine ⟨BaseChange.affineOpenTensorEquiv a K U hU hV t, ?_⟩
      rw [nι t, ht, LinearEquiv.apply_symm_apply]
    · rintro ⟨k, rfl⟩
      have h1 := nι ((BaseChange.affineOpenTensorEquiv a K U hU hV).symm k)
      rw [LinearEquiv.apply_symm_apply] at h1
      rw [h1, nq, hexact.apply_apply_eq_zero, map_zero]

end HilbertFibreIdentificationProofs

open HilbertFibreIdentificationProofs in
theorem kernel_pullback_isIso_of_flatTarget_aux {R : Type u} [CommRing R]
    {X X' Y' : Scheme.{u}} [IsAffine Y'] (f : X ⟶ Spec (.of R)) (f' : X' ⟶ Y') (a : X' ⟶ X)
    (b : Y' ⟶ Spec (.of R)) (h : IsPullback f' a b f) {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (q : M ⟶ N) [Epi q]
    (hN : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (Scheme.Modules.sectionModuleOverBase f N U)) :
    IsIso (kernelComparison q (Scheme.Modules.pullback a)) := by
  haveI : IsAffineHom a := MorphismProperty.of_isPullback h inferInstance
  haveI : (kernel q).IsQuasicoherent := Scheme.Modules.isQuasicoherent_kernel q
  haveI : ((Scheme.Modules.pullback a).obj (kernel q)).IsQuasicoherent :=
    pullback_isQuasicoherent a (kernel q)
  haveI : ((Scheme.Modules.pullback a).obj M).IsQuasicoherent := pullback_isQuasicoherent a M
  haveI : ((Scheme.Modules.pullback a).obj N).IsQuasicoherent := pullback_isQuasicoherent a N
  haveI : (kernel ((Scheme.Modules.pullback a).map q)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_kernel _
  refine isIso_of_bijective_app_of_affine_cover _
    {V | ∃ U : X.Opens, IsAffineOpen U ∧ V = a ⁻¹ᵁ U} ?_ ?_ ?_
  · rintro V ⟨U, hU, rfl⟩
    exact hU.preimage a
  · intro x
    obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (TopologicalSpace.Opens.mem_top (a x))
    exact ⟨a ⁻¹ᵁ U, ⟨U, hU, rfl⟩, hxU⟩
  · rintro V ⟨U, hU, rfl⟩
    have hV : IsAffineOpen (a ⁻¹ᵁ U) := hU.preimage a
    have hex : Function.Exact ((kernel.ι q).app U) (q.app U) := by
      intro m
      constructor
      · intro hm
        exact exists_kernel_ι_app_eq q U m hm
      · rintro ⟨k, rfl⟩
        have hk := congrArg (fun φ => φ.app U k) (kernel.condition q)
        exact hk
    obtain ⟨hinj, hexact⟩ := pullback_sections_exact_of_flat f f' a b h (kernel.ι q) q U hU hV
      (kernel_ι_app_injective q U) hex
      (Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen q U hU) (hN U hU)
    have hc : ∀ y, (kernel.ι ((Scheme.Modules.pullback a).map q)).app (a ⁻¹ᵁ U)
        ((kernelComparison q (Scheme.Modules.pullback a)).app (a ⁻¹ᵁ U) y) =
          ((Scheme.Modules.pullback a).map (kernel.ι q)).app (a ⁻¹ᵁ U) y := fun y =>
      congrArg (fun φ => φ.app (a ⁻¹ᵁ U) y)
        (kernelComparison_comp_ι (f := q) (G := Scheme.Modules.pullback a))
    constructor
    · intro y z hyz
      apply hinj
      rw [← hc, ← hc, hyz]
    · intro z
      have hz : ((Scheme.Modules.pullback a).map q).app (a ⁻¹ᵁ U)
          ((kernel.ι ((Scheme.Modules.pullback a).map q)).app (a ⁻¹ᵁ U) z) = 0 := by
        have hk := congrArg (fun φ => φ.app (a ⁻¹ᵁ U) z)
          (kernel.condition ((Scheme.Modules.pullback a).map q))
        exact hk
      obtain ⟨y, hy⟩ := (hexact _).mp hz
      refine ⟨y, kernel_ι_app_injective _ _ ?_⟩
      rw [hc, hy]

#print axioms residueFibre_specResidueField_iso_aux
#print axioms affineRestriction_pullback_iso_aux
#print axioms kernel_pullback_isIso_of_flatTarget_aux

end HodgeLean.Foundations.Library.Hilbert

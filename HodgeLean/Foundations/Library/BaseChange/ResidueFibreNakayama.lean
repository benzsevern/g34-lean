module

public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentCokernel
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeQuotient
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.FiniteType.FiniteTypeSchemeRestriction
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.LocalMorphisms
public import HodgeLean.Foundations.Library.BaseChange.AffineCoherentPushforward
public import HodgeLean.Foundations.Program.SchoenCycleS3AffinePullback
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.AlgebraicGeometry.ResidueField

/-! # Fibrewise Nakayama for quasicoherent sheaves of finite type

Helpers for `epi_of_residueFibre_pullback_epi_aux` (unit 6, statement 3).

* `subsingleton_of_isZero_extendScalars_residueField`: a finite module whose base change to
  every residue field vanishes is zero.
* `isZero_pullback_spec_field`: a sheaf that vanishes on every residue fibre of a family
  vanishes after pullback along every morphism from the spectrum of a field.
* `isZero_fromSpec_pullback_of_spec_field`: on an affine chart, vanishing after pullback to
  every residue field forces the chart restriction of a quasicoherent sheaf of finite type
  to vanish.
* `isZero_of_isZero_pullback_spec_field`: the global form, through affine charts.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.BaseChange.ResidueFibreNakayama

/-- A finite module whose base change to every residue field vanishes is zero.
Source: Atiyah-Macdonald, Introduction to Commutative Algebra, Proposition 2.6 and
Corollary 2.7 (Nakayama), citation not checked against the text; through Mathlib's
`Module.mem_support_iff_nontrivial_residueField_tensorProduct`. -/
theorem subsingleton_of_isZero_extendScalars_residueField {A : CommRingCat.{u}}
    (Q : ModuleCat.{u} A) [Module.Finite A Q]
    (h : ∀ p : PrimeSpectrum A, IsZero ((ModuleCat.extendScalars
      (CommRingCat.ofHom (algebraMap A p.asIdeal.ResidueField)).hom).obj Q)) :
    Subsingleton Q := by
  rw [← Module.support_eq_empty_iff (R := A)]
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hp
  let κ := p.asIdeal.ResidueField
  let f := (CommRingCat.ofHom (algebraMap A κ)).hom
  have hz : Subsingleton
      (TensorProduct A ((ModuleCat.restrictScalars f).obj (ModuleCat.of κ κ)) Q) :=
    ModuleCat.subsingleton_of_isZero (h p)
  let e : (ModuleCat.restrictScalars f).obj (ModuleCat.of κ κ) ≃ₗ[A] κ :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => (Algebra.smul_def (A := κ) r x).symm }
  have := (TensorProduct.congr e (LinearEquiv.refl A Q)).symm.toEquiv.subsingleton
  exact false_of_nontrivial_of_subsingleton (TensorProduct A κ Q)

/-- A sheaf whose pullback to every residue fibre of a family vanishes also vanishes after
pullback along any morphism from the spectrum of a field: such a morphism lifts to the fibre
over the image point.
Source: Stacks Project, Schemes, Lemma 26.13.3 (Tag 01J5, morphisms from the spectrum of a
field), citation not checked against the text. -/
theorem isZero_pullback_spec_field {S X : Scheme.{u}} (g : X ⟶ S)
    (Xf : S → Scheme.{u}) (gf : ∀ y, Xf y ⟶ Spec (S.residueField y)) (af : ∀ y, Xf y ⟶ X)
    (sq : ∀ y, IsPullback (af y) (gf y) g (S.fromSpecResidueField y))
    (C : X.Modules) (hC : ∀ y, IsZero ((Scheme.Modules.pullback (af y)).obj C))
    (K : Type u) [Field K] (t : Spec (CommRingCat.of K) ⟶ X) :
    IsZero ((Scheme.Modules.pullback t).obj C) := by
  obtain ⟨y, e, he⟩ : ∃ (y : S) (e : S.residueField y ⟶ CommRingCat.of K),
      Spec.map e ≫ S.fromSpecResidueField y = t ≫ g :=
    ⟨_, _, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S (t ≫ g)⟩
  let l : Spec (CommRingCat.of K) ⟶ Xf y := (sq y).lift t (Spec.map e) he.symm
  have hlt : l ≫ af y = t := (sq y).lift_fst t (Spec.map e) he.symm
  exact ((Scheme.Modules.pullback l).map_isZero (hC y)).of_iso
    (((Scheme.Modules.pullbackCongr hlt).symm ≪≫
      (Scheme.Modules.pullbackComp l (af y)).symm).app C)

/-- On an affine chart, a quasicoherent sheaf of finite type whose pullback to the spectrum of every
field vanishes restricts to zero. Source: Hartshorne, Algebraic Geometry, II.5.5 (quasicoherent
sheaves on an affine scheme as associated sheaves) and Atiyah-Macdonald, Corollary 2.7, citation not
checked against the text. -/
theorem isZero_fromSpec_pullback_of_spec_field {X : Scheme.{u}} (C : X.Modules)
    [C.IsQuasicoherent] [C.IsFiniteType]
    (hC : ∀ (K : Type u) [Field K] (t : Spec (CommRingCat.of K) ⟶ X),
      IsZero ((Scheme.Modules.pullback t).obj C))
    (V : X.Opens) (hV : IsAffineOpen V) :
    IsZero ((Scheme.Modules.pullback hV.fromSpec).obj C) := by
  let A : CommRingCat.{u} := Γ(X, V)
  let j : Spec A ⟶ X := hV.fromSpec
  haveI : IsOpenImmersion j := hV.isOpenImmersion_fromSpec
  let D : (Spec A).Modules := (Scheme.Modules.restrictFunctor j).obj C
  haveI : D.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor j C
  haveI : D.IsFiniteType := Scheme.Modules.isFiniteType_restrictFunctor j C inferInstance
  let Q : ModuleCat.{u} A := (moduleSpecΓFunctor (R := A)).obj D
  haveI : Module.Finite A Q := Scheme.Modules.finite_moduleSpecΓ_of_coherent D
  let ε : (tilde.functor A).obj Q ⟶ D := Scheme.Modules.fromTildeΓ (R := A) D
  have hε : IsIso (C := (Spec A).Modules) ε :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := A) D
  let eD : (tilde.functor A).obj Q ≅ D := asIso (C := (Spec A).Modules) ε
  have hQ : Subsingleton Q := by
    refine subsingleton_of_isZero_extendScalars_residueField Q fun p => ?_
    let κ := p.asIdeal.ResidueField
    let f : A ⟶ CommRingCat.of κ := CommRingCat.ofHom (algebraMap A κ)
    have ht : IsZero ((Scheme.Modules.pullback (Spec.map f ≫ j)).obj C) := hC κ (Spec.map f ≫ j)
    let E : ModuleCat.{u} (CommRingCat.of κ) := (ModuleCat.extendScalars.{u, u, u} f.hom).obj Q
    have hT : IsZero ((tilde.functor (CommRingCat.of κ)).obj E) :=
      ht.of_iso ((HodgeLean.Foundations.Program.s2e_affinePullbackTildeIso f).symm.app Q ≪≫
        (Scheme.Modules.pullback (Spec.map f)).mapIso
          (eD ≪≫ (Scheme.Modules.restrictFunctorIsoPullback j).app C) ≪≫
        (Scheme.Modules.pullbackComp (Spec.map f) j).app C)
    have h0 : (tilde.functor (CommRingCat.of κ)).map (𝟙 E) =
        (tilde.functor (CommRingCat.of κ)).map (0 : E ⟶ E) := hT.eq_of_src _ _
    have h1 : (𝟙 E) = 0 := (tilde.fullyFaithfulFunctor (R := CommRingCat.of κ)).map_injective h0
    exact (IsZero.iff_id_eq_zero E).mpr h1
  have hD : IsZero D :=
    ((tilde.functor A).map_isZero (ModuleCat.isZero_of_subsingleton Q)).of_iso eD.symm
  exact hD.of_iso ((Scheme.Modules.restrictFunctorIsoPullback j).app C).symm

/-- A quasicoherent sheaf of finite type whose pullback to the spectrum of every field
vanishes is zero.
Source: Hartshorne, Algebraic Geometry, II Exercise 5.6(a) and Atiyah-Macdonald,
Corollary 2.7, citation not checked against the text. -/
theorem isZero_of_isZero_pullback_spec_field {X : Scheme.{u}} (C : X.Modules)
    [C.IsQuasicoherent] [C.IsFiniteType]
    (hC : ∀ (K : Type u) [Field K] (t : Spec (CommRingCat.of K) ⟶ X),
      IsZero ((Scheme.Modules.pullback t).obj C)) :
    IsZero C := by
  refine Scheme.Modules.isZero_of_forall_exists_isZero_pullback_obj C fun x => ?_
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  refine ⟨V, hxV, ?_⟩
  exact ((Scheme.Modules.pullback hV.isoSpec.hom).map_isZero
    (isZero_fromSpec_pullback_of_spec_field C hC V hV)).of_iso
    (((Scheme.Modules.pullbackCongr hV.isoSpec_hom_fromSpec).symm ≪≫
      (Scheme.Modules.pullbackComp hV.isoSpec.hom hV.fromSpec).symm).app C)

end HodgeLean.Foundations.Library.BaseChange.ResidueFibreNakayama

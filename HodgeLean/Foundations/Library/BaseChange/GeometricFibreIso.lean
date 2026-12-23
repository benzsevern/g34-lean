module

public import HodgeLean.Foundations.Library.BaseChange.ResidueFibreNakayama
public import HodgeLean.Foundations.Algebraic.ConstantRankDefs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-! # Isomorphisms of modules detected on geometric fibres

A morphism `φ : M ⟶ N` of sheaves of modules on a scheme, with `M` quasicoherent of finite
type and `N` locally free of finite rank, is an isomorphism as soon as its pullback along every
morphism from the spectrum of an algebraically closed field is one.

* `isZero_of_isZero_extendScalars_field`: extension of scalars along a field homomorphism
  reflects zero modules.
* `subsingleton_of_isZero_extendScalars_algebraicClosure`: a finite module whose base change
  to an algebraic closure of every residue field vanishes is zero.
* `isIso_of_isIso_extendScalars_algebraicClosure`: a map from a finite module to a finite free
  module that becomes an isomorphism after base change to an algebraic closure of every residue
  field is an isomorphism.
* `isIso_of_geometricFibres_of_free_affine`: the same on the spectrum of a ring, for sheaves.
* `AlgebraicGeometry.Scheme.Modules.isIso_of_geometricFibres_of_locallyFree`: the global form.

No Noetherian hypothesis is needed: finite type of the source and local freeness of the target
suffice.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeLean.Foundations.Library.BaseChange.GeometricFibreIso

/-- Extension of scalars along a homomorphism of fields reflects zero modules: a nonzero vector space
stays nonzero after base change to an extension field. Source: Bourbaki, Algebra I, Chapters 1-3 (1989
English edition), Ch. II §5.1 (extension of scalars), citation not checked against the text; through
Mathlib's `Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right`. -/
theorem isZero_of_isZero_extendScalars_field {k K : Type} [Field k] [Field K] (h : k →+* K)
    (V : ModuleCat.{0} k) (hV : IsZero ((ModuleCat.extendScalars.{0, 0, 0} h).obj V)) :
    IsZero V := by
  let K' := (ModuleCat.restrictScalars h).obj (ModuleCat.of K K)
  haveI : Nontrivial K' := inferInstanceAs (Nontrivial K)
  haveI : Module.Free k K' := Module.Free.of_divisionRing k K'
  have hs : Subsingleton (TensorProduct k K' V) := ModuleCat.subsingleton_of_isZero hV
  haveI : Subsingleton V :=
    (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right k K').mp hs
  exact ModuleCat.isZero_of_subsingleton V

/-- The homomorphism from a commutative ring to an algebraic closure of the residue field at a
prime. -/
abbrev geometricPointHom {A : CommRingCat.{0}} (p : PrimeSpectrum A) :
    A ⟶ CommRingCat.of (AlgebraicClosure p.asIdeal.ResidueField) :=
  CommRingCat.ofHom ((algebraMap p.asIdeal.ResidueField
    (AlgebraicClosure p.asIdeal.ResidueField)).comp (algebraMap A p.asIdeal.ResidueField))

/-- A finite module whose base change to an algebraic closure of every residue field vanishes is
zero. Source: Atiyah-Macdonald, Introduction to Commutative Algebra (1969), Corollary 2.7
(Nakayama), citation not checked against the text; through
`ResidueFibreNakayama.subsingleton_of_isZero_extendScalars_residueField`. -/
theorem subsingleton_of_isZero_extendScalars_algebraicClosure {A : CommRingCat.{0}}
    (X : ModuleCat.{0} A) [Module.Finite A X]
    (h : ∀ p : PrimeSpectrum A,
      IsZero ((ModuleCat.extendScalars.{0, 0, 0} (geometricPointHom p).hom).obj X)) :
    Subsingleton X := by
  refine ResidueFibreNakayama.subsingleton_of_isZero_extendScalars_residueField X fun p => ?_
  refine isZero_of_isZero_extendScalars_field
    (algebraMap p.asIdeal.ResidueField (AlgebraicClosure p.asIdeal.ResidueField)) _ ?_
  exact (h p).of_iso ((ModuleCat.extendScalarsComp.{0, 0}
    (algebraMap A p.asIdeal.ResidueField)
    (algebraMap p.asIdeal.ResidueField (AlgebraicClosure p.asIdeal.ResidueField))).app X).symm

/-- A map from a finite module to a finite free module that becomes an isomorphism after base change to an
algebraic closure of every residue field is an isomorphism. Source: Stacks Project (2026), Tag 00NX, and
Atiyah-Macdonald, Introduction to Commutative Algebra (1969), Corollary 2.7, citation not checked against
the text. The cokernel and the kernel (a direct summand, the target being projective) are finite and vanish
on every geometric fibre. -/
theorem isIso_of_isIso_extendScalars_algebraicClosure {A : CommRingCat.{0}}
    {P Q : ModuleCat.{0} A} [Module.Finite A P] [Module.Finite A Q] [Projective Q]
    (f : P ⟶ Q)
    (h : ∀ p : PrimeSpectrum A,
      IsIso ((ModuleCat.extendScalars.{0, 0, 0} (geometricPointHom p).hom).map f)) :
    IsIso f := by
  -- the cokernel vanishes
  have hEpi : Epi f := by
    apply Abelian.epi_of_cokernel_π_eq_zero
    let C : ModuleCat.{0} A := cokernel f
    let π : Q ⟶ C := cokernel.π f
    have hπs : Function.Surjective π.hom := (ModuleCat.epi_iff_surjective π).mp inferInstance
    haveI : Module.Finite A C := Module.Finite.of_surjective π.hom hπs
    haveI : Subsingleton C := by
      refine subsingleton_of_isZero_extendScalars_algebraicClosure C fun p => ?_
      let F := ModuleCat.extendScalars.{0, 0, 0} (geometricPointHom p).hom
      haveI := h p
      haveI : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj _).isLeftAdjoint
      have hz : F.map π = 0 := by
        rw [← cancel_epi (F.map f), ← F.map_comp, cokernel.condition, F.map_zero, comp_zero]
      exact IsZero.of_epi_eq_zero (F.map π) hz
    exact (ModuleCat.isZero_of_subsingleton C).eq_of_tgt _ _
  -- the kernel is a direct summand and vanishes
  have hMono : Mono f := by
    apply Abelian.mono_of_kernel_ι_eq_zero
    let Kf : ModuleCat.{0} A := kernel f
    let ι : Kf ⟶ P := kernel.ι f
    let s : Q ⟶ P := Projective.factorThru (𝟙 Q) f
    have hs : s ≫ f = 𝟙 Q := Projective.factorThru_comp (𝟙 Q) f
    let r : P ⟶ Kf := kernel.lift f (𝟙 P - f ≫ s) (by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, Category.comp_id,
        sub_self])
    have hr : ι ≫ r = 𝟙 _ := by
      rw [← cancel_mono ι, Category.assoc, kernel.lift_ι, Category.id_comp,
        Preadditive.comp_sub, Category.comp_id, ← Category.assoc, kernel.condition,
        zero_comp, sub_zero]
    have hrs : Function.Surjective r.hom := by
      intro x
      refine ⟨ι.hom x, ?_⟩
      exact congrArg (fun m => m.hom x) hr
    haveI : Module.Finite A Kf := Module.Finite.of_surjective r.hom hrs
    haveI : Subsingleton Kf := by
      refine subsingleton_of_isZero_extendScalars_algebraicClosure Kf fun p => ?_
      let F := ModuleCat.extendScalars.{0, 0, 0} (geometricPointHom p).hom
      haveI := h p
      have hFr : F.map ι ≫ F.map r = 𝟙 _ := by rw [← F.map_comp, hr, F.map_id]
      haveI : Mono (F.map ι) := mono_of_mono_fac hFr
      have hz : F.map ι = 0 := by
        rw [← cancel_mono (F.map f), ← F.map_comp, kernel.condition, F.map_zero, zero_comp]
      exact IsZero.of_mono_eq_zero (F.map ι) hz
    exact (ModuleCat.isZero_of_subsingleton Kf).eq_of_src _ _
  exact isIso_of_mono_of_epi f

/-- On the spectrum of a ring: a map from a quasicoherent module of finite type to a free module
of finite rank that is an isomorphism after pullback to every geometric point is an isomorphism.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. II Prop. 5.2 and Cor. 5.5
(quasicoherent modules on an affine scheme are associated to modules), with Stacks Project
(2026), Tag 00NX, citation not checked against the text. -/
theorem isIso_of_geometricFibres_of_free_affine {A : CommRingCat.{0}}
    {M N : (Spec A).Modules} [M.IsQuasicoherent] [M.IsFiniteType] {n : ℕ}
    (e : N ≅ SheafOfModules.free (Fin n)) (φ : M ⟶ N)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Spec A),
      IsIso ((Scheme.Modules.pullback t).map φ)) :
    IsIso φ := by
  let P : ModuleCat.{0} A := (moduleSpecΓFunctor (R := A)).obj M
  haveI : Module.Finite A P := Scheme.Modules.finite_moduleSpecΓ_of_coherent M
  have hε : IsIso (C := (Spec A).Modules) (Scheme.Modules.fromTildeΓ (R := A) M) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := A) M
  let εM : (tilde.functor A).obj P ≅ M :=
    @asIso (Spec A).Modules _ _ _ (Scheme.Modules.fromTildeΓ (R := A) M) hε
  let Q : ModuleCat.{0} A := ModuleCat.of A (Fin n →₀ A)
  haveI : Projective Q := ModuleCat.projective_of_free (Finsupp.basisSingleOne (R := A))
  let eN : (tilde.functor A).obj Q ≅ N := tildeFinsupp (R := A) (Fin n) ≪≫ e.symm
  let f : P ⟶ Q := (tilde.fullyFaithfulFunctor (R := A)).preimage (εM.hom ≫ φ ≫ eN.inv)
  have hf : (tilde.functor A).map f = εM.hom ≫ φ ≫ eN.inv :=
    (tilde.fullyFaithfulFunctor (R := A)).map_preimage _
  have hφ : φ = εM.inv ≫ (tilde.functor A).map f ≫ eN.hom := by
    rw [hf]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  suffices hfi : IsIso f by rw [hφ]; infer_instance
  refine isIso_of_isIso_extendScalars_algebraicClosure f fun p => ?_
  let g := geometricPointHom p
  have h1 : IsIso ((Scheme.Modules.pullback (Spec.map g)).map ((tilde.functor A).map f)) := by
    haveI := h (AlgebraicClosure p.asIdeal.ResidueField) (Spec.map g)
    rw [hf, Functor.map_comp, Functor.map_comp]
    infer_instance
  have h2 : IsIso ((tilde.functor A ⋙ Scheme.Modules.pullback (Spec.map g)).map f) := h1
  rw [NatIso.isIso_map_iff (HodgeLean.Foundations.Program.s2e_affinePullbackTildeIso g) f] at h2
  have h3 : IsIso ((tilde.functor (CommRingCat.of (AlgebraicClosure p.asIdeal.ResidueField))).map
      ((ModuleCat.extendScalars.{0, 0, 0} g.hom).map f)) := h2
  exact (tilde.fullyFaithfulFunctor (R := CommRingCat.of
    (AlgebraicClosure p.asIdeal.ResidueField))).isIso_of_isIso_map _

end HodgeLean.Foundations.Library.BaseChange.GeometricFibreIso

namespace AlgebraicGeometry.Scheme.Modules

open HodgeLean.Foundations.Library.BaseChange.GeometricFibreIso

/-- A morphism `φ : M ⟶ N` of sheaves of modules on a scheme, with `M` quasicoherent of finite type
and `N` locally free of finite rank, is an isomorphism once its pullback along every morphism from
the spectrum of an algebraically closed field is an isomorphism. Source: Stacks Project (2026), Tags
00NX and 051H, via Nakayama's lemma at the residue fields (Atiyah-Macdonald, Introduction to
Commutative Algebra (1969), Corollary 2.7), citation not checked against the text. -/
theorem isIso_of_geometricFibres_of_locallyFree {X : Scheme.{0}} {M N : X.Modules}
    [M.IsQuasicoherent] [M.IsFiniteType]
    (hN : HodgeLean.Foundations.Algebraic.ConstantRank.FiniteLocallyFree N) (φ : M ⟶ N)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ X),
      IsIso ((Scheme.Modules.pullback t).map φ)) :
    IsIso φ := by
  refine Hom.isIso_of_forall_exists_isIso_pullback_map φ fun x => ?_
  obtain ⟨U, n, hxU, ⟨e⟩⟩ := hN x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
  let V : X.Opens := V
  have hVU : V ≤ U := hVU
  refine ⟨V, hxV, ?_⟩
  let j := hV.fromSpec
  haveI : IsOpenImmersion j := hV.isOpenImmersion_fromSpec
  let j' : Spec Γ(X, V) ⟶ U := hV.isoSpec.inv ≫ X.homOfLE hVU
  have hj : j' ≫ U.ι = j := by
    change hV.isoSpec.inv ≫ X.homOfLE hVU ≫ U.ι = hV.fromSpec
    rw [Scheme.homOfLE_ι, ← hV.isoSpec_hom_fromSpec, Iso.inv_hom_id_assoc]
  haveI : (M.restrict j).IsFiniteType := isFiniteType_restrictFunctor j M inferInstance
  let e' : N.restrict j ≅ SheafOfModules.free (Fin n) :=
    (restrictFunctorIsoPullback j).app N ≪≫ (pullbackCongr hj).symm.app N ≪≫
      (pullbackComp j' U.ι).symm.app N ≪≫
      (pullback j').mapIso ((restrictFunctorIsoPullback U.ι).app N).symm ≪≫
      (pullback j').mapIso e ≪≫ HodgeLean.Foundations.Algebraic.f5_pullbackFreeIso j' (Fin n)
  have hres : IsIso ((restrictFunctor j).map φ) := by
    refine isIso_of_geometricFibres_of_free_affine e' ((restrictFunctor j).map φ) ?_
    intro K _ _ t
    have hα : restrictFunctor j ⋙ pullback t ≅ pullback (t ≫ j) :=
      Functor.isoWhiskerRight (restrictFunctorIsoPullback j) (pullback t) ≪≫ pullbackComp t j
    haveI := h K (t ≫ j)
    exact (NatIso.isIso_map_iff hα φ).mpr inferInstance
  have hpull : IsIso ((pullback j).map φ) :=
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback j) φ).mp hres
  have hβ : pullback V.ι ≅ pullback j ⋙ pullback hV.isoSpec.hom :=
    (pullbackCongr hV.isoSpec_hom_fromSpec).symm ≪≫ (pullbackComp hV.isoSpec.hom j).symm
  exact (NatIso.isIso_map_iff hβ φ).mpr (by dsimp only [Functor.comp_map]; infer_instance)

end AlgebraicGeometry.Scheme.Modules

#print axioms HodgeLean.Foundations.Library.BaseChange.GeometricFibreIso.isIso_of_isIso_extendScalars_algebraicClosure
#print axioms HodgeLean.Foundations.Library.BaseChange.GeometricFibreIso.isIso_of_geometricFibres_of_free_affine
#print axioms AlgebraicGeometry.Scheme.Modules.isIso_of_geometricFibres_of_locallyFree

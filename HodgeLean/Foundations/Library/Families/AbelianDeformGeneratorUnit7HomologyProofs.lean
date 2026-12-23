module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Tangent
public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesDefs

/-! # Homology of the coefficient functor: proofs

Degree-`n` homology of the coefficient functor over a field, pinned on pure tensors of
cycles and natural in cochain maps and in coefficient maps (S3 of the Unit 7 transport
split). The unit of the group object rebuilt from a relative group law over a field is kept
here for `AbelianDeformGeneratorUnit7SplitProofs` and
`AbelianDeformGeneratorUnit7Body4MulSteps`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformUnpolarized.AbelianDeformTangentCoordinates (coefficientFunctor)

universe u

/-- The group object rebuilt from the relative group law of a group object over a field has the
same unit. -/
private theorem groupLaw_grpObjOverMk_one {k : Type u} [Field k]
    (Y : Over (Spec (CommRingCat.of k))) [GrpObj Y] :
    (AbelianDeformGeneratorUnit7Tangent.groupLaw Y).grpObjOverMk.one =
      (η[Y] : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y) := by
  apply (GoodReductionJacobian.overHomEquivSchemeHomOver
    (𝟙_ (Over (Spec (CommRingCat.of k)))) Y.hom).injective
  refine (GoodReductionJacobian.RelativeGroupLaw.grpObjOverMk_one_eq
    (AbelianDeformGeneratorUnit7Tangent.groupLaw Y)).trans (Subtype.ext ?_)
  rw [MonObj.one_eq_one]
  rfl

/-- The class map commutes with the comparison of homology under a functor that preserves the
left homology of a short complex. -/
private theorem homologyπ_comp_mapHomologyIso_hom {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [S.HasHomology] [(S.map F).HasHomology]
    [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  rw [S.leftHomologyData.mapHomologyIso_eq F, S.leftHomologyData.mapCyclesIso_eq F]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc,
    ShortComplex.LeftHomologyData.map_π, ← F.map_comp,
    ShortComplex.LeftHomologyData.π_comp_homologyIso_inv, F.map_comp]

theorem exists_homology_coefficientFunctor_equiv_aux
    {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k) (T : ModuleCat.{u} k) (n : ℕ) :
    let E := (coefficientFunctor ρ T).mapHomologicalComplex (ComplexShape.up ℕ)
    ∃ e : ∀ C : CochainComplex (ModuleCat.{u} k) ℕ, (E.obj C).homology n ≃+ (C.homology n ⊗[k] T),
      (∀ (C : CochainComplex (ModuleCat.{u} k) ℕ) (w : (E.obj C).cycles n) (z : C.cycles n) (t : T),
        ((E.obj C).iCycles n).hom w =
            (show ((E.obj C).X n : Type u) from (C.iCycles n).hom z ⊗ₜ[k] t) →
          e C (((E.obj C).homologyπ n).hom w) = (C.homologyπ n).hom z ⊗ₜ[k] t) ∧
      (∀ (C C' : CochainComplex (ModuleCat.{u} k) ℕ) (f : C ⟶ C') (x : (E.obj C).homology n),
        e C' ((HomologicalComplex.homologyMap (E.map f) n).hom x) =
          (HomologicalComplex.homologyMap f n).hom.rTensor T (e C x)) ∧
      ∀ (D : T ⟶ T) (C : CochainComplex (ModuleCat.{u} k) ℕ) (x : (E.obj C).homology n),
        e C ((HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex
          (Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map D)
            (ModuleCat.restrictScalars ρ)) (ComplexShape.up ℕ)).app C) n).hom x) =
          D.hom.lTensor _ (e C x) := by
  intro E
  let F := coefficientFunctor ρ T
  have : PreservesFiniteColimits (MonoidalCategory.tensorRight T) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight T)
  have : PreservesFiniteColimits F := comp_preservesFiniteColimits
    (MonoidalCategory.tensorRight T) (ModuleCat.restrictScalars ρ)
  have : F.PreservesHomology := Functor.preservesHomologyOfExact F
  let a : ∀ C : CochainComplex (ModuleCat.{u} k) ℕ, (E.obj C).homology n ≅ F.obj (C.homology n) :=
    fun C => (C.sc n).mapHomologyIso F
  refine ⟨fun C => (a C).toLinearEquiv.toAddEquiv, ?_, ?_, ?_⟩
  · intro C w z t hw
    have hi : Function.Injective (C.iCycles n).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    have hcyc : ((C.sc n).mapCyclesIso F).hom.hom w = (z ⊗ₜ[k] t : C.cycles n ⊗[k] T) := by
      apply Module.Flat.rTensor_preserves_injective_linearMap (M := T) _ hi
      have h := congrArg (fun g => g.hom w) ((C.sc n).mapCyclesIso_hom_iCycles F)
      exact h.trans hw
    have h := congrArg (fun g => g.hom w) (homologyπ_comp_mapHomologyIso_hom (C.sc n) F)
    exact h.trans (congrArg (F.map (C.homologyπ n)).hom hcyc)
  · intro C C' f x
    exact congrArg (fun g => g.hom x) (ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.up ℕ) n).map f) F)
  · intro D C x
    let τ : F ⟶ F := Functor.whiskerRight
      ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map D) (ModuleCat.restrictScalars ρ)
    have h : ShortComplex.homologyMap ((C.sc n).mapNatTrans τ) ≫ (a C).hom =
        (a C).hom ≫ τ.app (C.sc n).homology := by
      rw [ShortComplex.homologyMap_mapNatTrans (C.sc n) τ]
      simp only [a, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (fun g => g.hom x) h

#print axioms exists_homology_coefficientFunctor_equiv_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

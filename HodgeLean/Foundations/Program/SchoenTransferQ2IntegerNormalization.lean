module

public import HodgeLean.Foundations.Library.Topology.RationalSheafComparisonDefs
public import HodgeLean.Foundations.ComplexSheafSingularParts.EdgeMap

@[expose] public section

/-! Integer-generator normalization for the two comparison constructions. -/
noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open HodgeLean.Topology.RationalSheafComparison
namespace HodgeLean.Foundations.Program.Q2

/-- Evaluation at the integer generator respects the integer lift isomorphism. -/
theorem integerHomIso_ulift (X : TopCat.{0}) (F : TopCat.Sheaf AddCommGrpCat X)
    (f : (TopCat.Sheaf.constantFunctor X).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ F) :
    (integerHomIso X).hom.app F f =
      TopCat.Sheaf.integerConstantHomAddEquivGlobalSections F
        ((TopCat.Sheaf.constantFunctor X).map
          (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.inv ≫ f) := by
  let adj := constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat isTerminalTop
  let c : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ULift ℤ) :=
    (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.inv
  change (adj.homEquiv _ F f) (ULift.up 1) =
    (adj.homEquiv _ F ((TopCat.Sheaf.constantFunctor X).map c ≫ f)) 1
  rw [adj.homEquiv_naturality_left]
  rfl

/-- The integer-generator identification commutes with the Hom-complex comparison. -/
theorem integerHomComplexIso_ulift (X : TopCat.{0})
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat X) ℤ) :
    CochainComplex.HomComplex.precompMap
        ((CochainComplex.singleFunctor _ 0).map
          ((TopCat.Sheaf.constantFunctor X).map
            (show AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ULift ℤ) from
              (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.inv))) K ≫
      (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections X K).hom =
        (integerHomComplexIso X K).hom := by
  dsimp only [TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections,
    integerHomComplexIso, Iso.trans_hom, TopCat.Sheaf.integerConstantSingleComplex]
  rw [← Category.assoc,
    CochainComplex.HomComplex.precompMap_single_fromSingleZeroIsoPreadditiveCoyoneda,
    Category.assoc]
  congr 1
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.hom_ext
  ext f
  exact (integerHomIso_ulift X (K.X n) f).symm

universe w v u

/-- Localization of a cohomology class commutes with precomposition. -/

theorem integerPrecompClass_localization
    {C : Type u} [Category.{v} C] [Abelian C]
    {K K' L : CochainComplex C ℤ}
    [Localization.HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K L]
    [Localization.HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K' L]
    [Localization.HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ K' K]
    [Localization.HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ L L]
    (g : K' ⟶ K) (n : ℤ) (x : CochainComplex.HomComplex.CohomologyClass K L n) :
    (CochainComplex.HomComplex.precompClass g L n x).toSmallShiftedHom.{w} =
      (Localization.SmallShiftedHom.mk₀.{w} (HomologicalComplex.quasiIso C (.up ℤ)) (0 : ℤ) rfl g).comp
        x.toSmallShiftedHom.{w} (add_zero n) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  letI := HasDerivedCategory.standard C
  apply (Localization.SmallShiftedHom.equiv _ DerivedCategory.Q).injective
  rw [CochainComplex.HomComplex.precompClass_mk,
    Localization.SmallShiftedHom.equiv_comp,
    CochainComplex.HomComplex.CohomologyClass.equiv_toSmallShiftedHom_mk,
    CochainComplex.HomComplex.CohomologyClass.equiv_toSmallShiftedHom_mk,
    Localization.SmallShiftedHom.equiv_mk₀,
    CochainComplex.HomComplex.Cocycle.equivHomShift_symm_precomp,
    ShiftedHom.mk₀_comp]
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]

end HodgeLean.Foundations.Program.Q2

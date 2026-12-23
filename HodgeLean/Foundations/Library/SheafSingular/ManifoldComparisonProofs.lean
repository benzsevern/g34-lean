module

public import HodgeLean.Foundations.Library.SheafSingular.ManifoldComparisonDefs
public import HodgeLean.Ported.Stacks.Weil.Topology.Sheaves.Cohomology.PullbackMap

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace AlgebraicTopology.Singular
open HodgeLean.Topology

namespace HodgeLean.Foundations.Library.SheafSingular

/-- Source: main `RationalSheafComparison.comparison_linearEquiv` (the equivalence is the
inverse of the canonical comparison by construction). -/
theorem sheafH_constant_equiv_singular_symm_apply_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (X : TopCat.{0}) [ChartedSpace E X]
    [SigmaCompactSpace X] [T2Space X]
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (n : ℕ) (w : Cohomology ℚ X n) :
    (sheafH_constant_equiv_singular (E := E) X n).symm w =
      RationalSheafComparison.comparison X hX n w :=
  rfl

/-- Source: main `RationalSheafComparison.comparison_linearEquiv`. -/
theorem sheafH_constant_equiv_singular_apply_comparison_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (X : TopCat.{0})
    [ChartedSpace E X] [SigmaCompactSpace X] [T2Space X]
    (hX : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ ContractibleSpace V ∧ V ≤ U)
    (n : ℕ) (w : Cohomology ℚ X n) :
    sheafH_constant_equiv_singular (E := E) X n (RationalSheafComparison.comparison X hX n w) =
      w := by
  rw [← sheafH_constant_equiv_singular_symm_apply_aux (E := E) X hX n w]
  exact LinearEquiv.apply_symm_apply _ w

/-- Main's inverse-image isomorphism `f⁻¹ A_Y ≅ A_X` is the inverse of F1's
`constantSheafIsoPullback`: both come from uniqueness of left adjoints of global sections.
Source: Mathlib `Adjunction.leftAdjointUniq_inv_app`. -/
theorem pullbackConstantsIso_eq_aux {X Y : TopCat.{0}} (f : X ⟶ Y) (A : AddCommGrpCat.{0}) :
    RationalSheafComparison.pullbackConstantsIso f A =
      ((TopCat.SheafCohomology.constantSheafIsoPullback f).app A).symm := by
  ext1
  exact (Adjunction.leftAdjointUniq_inv_app (TopCat.SheafCohomology.constantSheafAdjunction X)
    (TopCat.SheafCohomology.constantPullbackAdjunction f) A).symm

/-- Source: Mathlib `Adjunction.leftAdjointUniq_inv_app`; F1 `constantCohomologyPullback_apply`. -/
theorem constantCohomologyPullback_eq_sheafPullback_aux {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (v : Sheaf.H (RationalSheafComparison.constants Y) n) :
    TopCat.SheafCohomology.constantCohomologyPullback f (AddCommGrpCat.of ℚ) n v =
      RationalSheafComparison.sheafPullback f n v := by
  rw [TopCat.SheafCohomology.constantCohomologyPullback_apply,
    TopCat.SheafCohomology.cohomologyPullback_apply]
  simp only [RationalSheafComparison.sheafPullback, pullbackConstantsIso_eq_aux,
    AddMonoidHom.comp_apply, Iso.symm_hom, Iso.symm_inv, Iso.app_hom, Iso.app_inv,
    CategoryTheory.Sheaf.H.map_apply]
  rfl

/-- Source: main `RationalSheafComparison.comparison_naturality`. -/
theorem sheafH_constant_equiv_singular_naturality_aux {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (X Y : TopCat.{0}) [ChartedSpace E X] [SigmaCompactSpace X]
    [T2Space X] [ChartedSpace E' Y] [SigmaCompactSpace Y] [T2Space Y] (f : X ⟶ Y) (n : ℕ)
    (v : Sheaf.H (RationalSheafComparison.constants Y) n) :
    sheafH_constant_equiv_singular (E := E) X n
        (TopCat.SheafCohomology.constantCohomologyPullback f (AddCommGrpCat.of ℚ) n v) =
      cohomologyMap ℚ n f (sheafH_constant_equiv_singular (E := E') Y n v) := by
  haveI : ∀ U : Opens X, ParacompactSpace U :=
    fun U => paracompactSpace_opens_of_chartedSpace (E := E) U
  haveI : ∀ U : Opens Y, ParacompactSpace U :=
    fun U => paracompactSpace_opens_of_chartedSpace (E := E') U
  have hX := exists_contractibleOpen_le_of_chartedSpace (E := E) (M := X)
  have hY := exists_contractibleOpen_le_of_chartedSpace (E := E') (M := Y)
  obtain ⟨w, rfl⟩ : ∃ w, v = RationalSheafComparison.comparison Y hY n w :=
    ⟨sheafH_constant_equiv_singular (E := E') Y n v, by
      rw [← sheafH_constant_equiv_singular_symm_apply_aux (E := E') Y hY n]
      exact (LinearEquiv.symm_apply_apply _ v).symm⟩
  rw [constantCohomologyPullback_eq_sheafPullback_aux,
    ← RationalSheafComparison.comparison_naturality X hX Y hY f n w,
    sheafH_constant_equiv_singular_apply_comparison_aux (E := E) X hX,
    sheafH_constant_equiv_singular_apply_comparison_aux (E := E') Y hY]

end HodgeLean.Foundations.Library.SheafSingular

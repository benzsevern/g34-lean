module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import HodgeLean.Ported.FLT.Theorems.Thm_CategoryTheory_MorphismProperty_widePullback_base
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_isReduced_subscheme_vanishingIdeal_and_le_ker

/-! # Reduced irreducible components of an ordered finite fibre product -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.IdealSheafData

namespace HodgeLean.Foundations.Library.Hilbert.FiniteFibreProductComponents

private theorem baseProperty_of_isLimit {Q : MorphismProperty Scheme.{0}}
    [Q.IsMultiplicative] [Q.IsStableUnderBaseChange] {M : Scheme.{0}}
    {n : ℕ} {X : Fin n → Scheme.{0}} {f : ∀ j, X j ⟶ M}
    (P : WidePullbackCone f) (hP : IsLimit P) (hf : ∀ j, Q (f j)) : Q P.base := by
  let e : P.pt ≅ widePullback M X f := hP.conePointUniqueUpToIso (limit.isLimit _)
  have he : e.hom ≫ WidePullback.base f = P.base :=
    hP.conePointUniqueUpToIso_hom_comp (limit.isLimit _) none
  exact he ▸ Q.comp_mem _ _ (Q.of_isIso e.hom) (Q.widePullback_base X f hf)

/-- The reduced irreducible components of a finite fibre product over a Noetherian scheme are
indexed bijectively by `Fin n`. Their closed immersions into the original product cover its
complex points by scheme-morphism factorization.
Source: The Stacks Project (2026), Properties of Schemes Lemma 28.5.7 (Tag 0BA8), and Schemes
Lemma 26.12.4 (Tag 01J3), checked against source.
Consumer: W3, then `G34PaperHmwcProofs.exists_resolvedHilbertWords_aux`, for Benjamin Severn,
*Weil classes on abelian sixfolds and eightfolds of Weil type*, v1.5, Lemma `lem:locus`, TeX
lines 359 and 361, checked against source. The reduced structures belong to the word components. -/
theorem exists_reducedIrreducibleComponents {M : Scheme.{0}} [IsNoetherian M]
    {k : ℕ} {X : Fin k → Scheme.{0}} {f : ∀ j, X j ⟶ M}
    (P : WidePullbackCone f) (hP : IsLimit P)
    (hft : ∀ j, LocallyOfFiniteType (f j)) (hqc : ∀ j, QuasiCompact (f j)) :
    ∃ (n : ℕ) (e : Fin n ≃ irreducibleComponents P.pt)
      (Y : Fin n → Scheme.{0}) (ι : ∀ j, Y j ⟶ P.pt),
      (∀ j, IsIntegral (Y j) ∧ IsClosedImmersion (ι j) ∧ Set.range (ι j) = (e j).val) ∧
      ∀ z : Spec (CommRingCat.of ℂ) ⟶ P.pt, ∃ j, ∃ w, w ≫ ι j = z := by
  let : LocallyOfFiniteType P.base := baseProperty_of_isLimit (Q := @LocallyOfFiniteType) P hP hft
  let : QuasiCompact P.base := baseProperty_of_isLimit (Q := @QuasiCompact) P hP hqc
  let : IsLocallyNoetherian P.pt := LocallyOfFiniteType.isLocallyNoetherian P.base
  let : CompactSpace P.pt := QuasiCompact.compactSpace_of_compactSpace P.base
  let : IsNoetherian P.pt := AlgebraicGeometry.IsNoetherian.mk
  let : Fintype (irreducibleComponents P.pt) := finite_irreducibleComponents_of_isNoetherian.fintype
  let e := (Fintype.equivFin (irreducibleComponents P.pt)).symm
  let Z (j : Fin _) : Closeds P.pt := ⟨(e j).val, isClosed_of_mem_irreducibleComponents _ (e j).2⟩
  let I (j) := vanishingIdeal (Z j)
  have hr (j) : Set.range (I j).subschemeι = (e j).val :=
    (range_subschemeι (I j)).trans (coe_support_vanishingIdeal (Z j))
  refine ⟨_, e, fun j ↦ (I j).subscheme, fun j ↦ (I j).subschemeι, ?_, ?_⟩
  · intro j
    have : IsReduced (I j).subscheme := (isReduced_subscheme_vanishingIdeal_and_le_ker (Z j)).1
    have : IrreducibleSpace (I j).subscheme := by
      change IrreducibleSpace ((I j).support : Set P.pt)
      rw [coe_support_vanishingIdeal (Z j)]
      exact Subtype.irreducibleSpace (e j).2.1
    exact ⟨isIntegral_of_irreducibleSpace_of_isReduced _, inferInstance, hr j⟩
  · intro z
    let x := z (default : Spec (CommRingCat.of ℂ))
    let c : irreducibleComponents P.pt :=
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
    let j := e.symm c
    have hzr : Set.range z ⊆ Z j := by
      rintro _ ⟨p, rfl⟩
      rw [Subsingleton.elim p default]
      change x ∈ (e (e.symm c)).val
      rw [e.apply_symm_apply]
      exact mem_irreducibleComponent
    have hk : (I j).subschemeι.ker ≤ z.ker := by
      rw [ker_subschemeι]
      exact (isReduced_subscheme_vanishingIdeal_and_le_ker (Z j)).2 z hzr
    exact ⟨j, IsClosedImmersion.lift _ z hk, IsClosedImmersion.lift_fac _ z hk⟩

#print axioms exists_reducedIrreducibleComponents

end HodgeLean.Foundations.Library.Hilbert.FiniteFibreProductComponents

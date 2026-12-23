module

public import HodgeLean.Ported.Stacks.StacksFrontier.CategoryTheory.Sites.CechComplex
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-! Shared support for the structure sheaf Čech complexes: the comparison between the Čech
complex of a presheaf of modules and that of its underlying abelian presheaf, and finite
ordered affine covers subordinate to a pointwise covering family. These are
helpers of `AbelianDeformCohomologyRefinement`. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.CategoryTheory.CechComplex (inter π d_comp_π)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

universe u

variable {k : Type u} [Field k]

section AffineComparison

/-- The forgetful functor from base-field modules to abelian groups.
Source: Mathlib `forget₂ (ModuleCat k) AddCommGrpCat` (library, no paper statement). -/
abbrev forgetModuleScalars (k : Type u) [Field k] :
    ModuleCat.{u} k ⥤ AddCommGrpCat.{u} :=
  forget₂ _ _

/-- The Čech complex of a presheaf of base-field modules, viewed in abelian groups, is the
Čech complex of the underlying abelian presheaf.
Source: Mathlib `CategoryTheory.Limits.PreservesProduct.iso` (the forgetful functor from
modules to abelian groups preserves products, `Mathlib.Algebra.Category.ModuleCat.Limits`)
applied termwise to `CategoryTheory.cechComplexFunctor`; library, no paper statement. -/
def cechForgetIso {V : Scheme.{u}} {I : Type u} (U : I → V.Opens)
    (S : V.Opensᵒᵖ ⥤ ModuleCat.{u} k) :
    ((forgetModuleScalars k).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        ((cechComplexFunctor U).obj S) ≅
      (cechComplexFunctor U).obj (S ⋙ forgetModuleScalars k) := by
  let M := forgetModuleScalars k
  let C := (cechComplexFunctor U).obj S
  let D := (cechComplexFunctor U).obj (S ⋙ M)
  let e (n : ℕ) : M.obj (C.X n) ≅ D.X n :=
    PreservesProduct.iso M (fun s : Fin (n + 1) → I => S.obj (op (inter U s)))
  have hπ (n : ℕ) (s : Fin (n + 1) → I) :
      (e n).hom ≫ π U (S ⋙ M) n s = M.map (π U S n s) :=
    piComparison_comp_π _ _ _
  refine HomologicalComplex.Hom.isoOfComponents e (fun i j hij => ?_)
  obtain rfl : i + 1 = j := hij
  apply Stacks.CategoryTheory.CechComplex.hom_ext U (S ⋙ M)
  intro s
  change ((e i).hom ≫ ((cechComplexFunctor U).obj (S ⋙ M)).d i (i + 1)) ≫
      π U (S ⋙ M) (i + 1) s =
    (M.map (((cechComplexFunctor U).obj S).d i (i + 1)) ≫ (e (i + 1)).hom) ≫
      π U (S ⋙ M) (i + 1) s
  rw [Category.assoc, d_comp_π, Preadditive.comp_sum, Category.assoc, hπ,
    ← Functor.map_comp, d_comp_π, Functor.map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Preadditive.comp_zsmul, ← Category.assoc, hπ, Functor.map_zsmul, Functor.map_comp,
    Functor.comp_map]

#print axioms cechForgetIso

end AffineComparison

/-- A scheme with a finite ordered affine cover has a finite ordered affine cover each of
whose charts lies in a member of any given family of opens that covers every point.
Source: Mathlib `AlgebraicGeometry.Scheme.isBasis_affineOpens` (affine opens form a basis)
and `IsCompact.elim_finite_subcover` (the scheme is quasi-compact, being a finite union of
affine opens); library, no paper statement. -/
theorem exists_orderedAffineCover_subordinate {X : Scheme.{u}}
    (K : X.OrderedAffineCover) {I : Type u} (W : I → X.Opens)
    (hW : ∀ x : X, ∃ i, x ∈ W i) :
    ∃ L : X.OrderedAffineCover, ∀ j, ∃ i, L.U j ≤ W i := by
  classical
  have hCompact : IsCompact (Set.univ : Set X) := by
    rw [show (Set.univ : Set X) = ⋃ i : K.ι, (K.U i : Set X) by
      rw [← TopologicalSpace.Opens.coe_iSup, K.iSup_eq_top, TopologicalSpace.Opens.coe_top]]
    exact isCompact_iUnion fun i => (K.isAffineOpen i).isCompact
  have hAffine (x : X) : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ∃ i, V ≤ W i := by
    obtain ⟨i, hi⟩ := hW x
    obtain ⟨V, hV, hx, hle⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hi
    exact ⟨V, hV, hx, i, hle⟩
  choose V hV hx hle using hAffine
  obtain ⟨t, ht⟩ := hCompact.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let e : ULift.{u} (Fin (Fintype.card ↥t)) ≃ ↥t :=
    Equiv.ulift.trans (Fintype.equivFin ↥t).symm
  let L : X.OrderedAffineCover :=
    { «ι» := ULift.{u} (Fin (Fintype.card ↥t))
      U := fun j => V (e j)
      isAffineOpen := fun j => hV (e j)
      iSup_eq_top := by
        apply le_antisymm le_top
        intro x _
        obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
        apply TopologicalSpace.Opens.mem_iSup.mpr
        exact ⟨e.symm ⟨y, hy⟩, by simpa only [Equiv.apply_symm_apply, SetLike.mem_coe] using hxy⟩ }
  exact ⟨L, fun j => hle (e j)⟩

/-- Every point of a scheme lies in some chart of a finite ordered affine cover.
Source: the covering field `Scheme.OrderedAffineCover.iSup_eq_top`; library, no paper
statement. -/
theorem orderedAffineCover_chart_at {X : Scheme.{u}} (K : X.OrderedAffineCover) (x : X) :
    ∃ i, x ∈ K.U i := by
  apply TopologicalSpace.Opens.mem_iSup.mp
  rw [K.iSup_eq_top]
  trivial

#print axioms exists_orderedAffineCover_subordinate
#print axioms orderedAffineCover_chart_at

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

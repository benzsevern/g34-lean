module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCechSupport
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_OrderedAffineCover_nonempty_of_compactSpace
import HodgeLean.Ported.Stacks.StacksFrontier.Topology.Sheaves.Cohomology.Cech.VanishingAboveCardinality
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

open CategoryTheory.CartesianMonoidalCategory (fst snd)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)

theorem structureCech_homology_subsingleton_of_card_le_aux
    (X : Over B) (K : X.left.OrderedAffineCover) (n : ℕ) (hn : Fintype.card K.ι ≤ n) :
    Subsingleton ((structureCech X K).homology n) := by
  let S := structureSections X ⋙ forgetModuleScalars k
  have hAb : ((cechComplexFunctor K.U).obj S).ExactAt n :=
    (((cechComplexFunctor K.U).obj S).exactAt_iff_isZero_homology n).mpr
      (Stacks.Cech.isZero_homology_cechComplexFunctor K.U S hn)
  have hForget :=
    (exactAt_iff_of_quasiIsoAt (cechForgetIso K.U (structureSections X)).hom n).mpr hAb
  rw [HomologicalComplex.exactAt_iff, ShortComplex.ab_exact_iff] at hForget
  have hExact : (structureCech X K).ExactAt n := by
    rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff]
    exact hForget
  exact ModuleCat.subsingleton_of_isZero
    (((structureCech X K).exactAt_iff_isZero_homology n).mp hExact)

theorem exists_kunneth_addition_cover_aux
    (A : Over B) [MonObj A] [IsSeparated A.hom] (K : A.left.OrderedAffineCover) :
    ∃ P : (A ⊗ A).left.OrderedAffineCover,
      (∀ i, ∃ j, P.U i ≤ (fst A A).left ⁻¹ᵁ K.U j) ∧
      (∀ i, ∃ j, P.U i ≤ (snd A A).left ⁻¹ᵁ K.U j) ∧
      (∀ i, ∃ j, P.U i ≤ μ[A].left ⁻¹ᵁ K.U j) := by
  let f := fst A A
  let g := snd A A
  let m : A ⊗ A ⟶ A := μ[A]
  let W (ijl : K.ι × K.ι × K.ι) := f.left ⁻¹ᵁ K.U ijl.1 ⊓
    (g.left ⁻¹ᵁ K.U ijl.2.1 ⊓ m.left ⁻¹ᵁ K.U ijl.2.2)
  have hW (z : (A ⊗ A).left) : ∃ ijl, z ∈ W ijl := by
    obtain ⟨i, hi⟩ := orderedAffineCover_chart_at K (f.left z)
    obtain ⟨j, hj⟩ := orderedAffineCover_chart_at K (g.left z)
    obtain ⟨l, hl⟩ := orderedAffineCover_chart_at K (m.left z)
    exact ⟨(i, j, l), hi, hj, hl⟩
  have : CompactSpace A.left := by
    refine ⟨?_⟩
    rw [show (Set.univ : Set A.left) = ⋃ i : K.ι, (K.U i : Set A.left) by
      rw [← TopologicalSpace.Opens.coe_iSup, K.iSup_eq_top, TopologicalSpace.Opens.coe_top]]
    exact isCompact_iUnion fun i => (K.isAffineOpen i).isCompact
  have : CompactSpace (A ⊗ A).left :=
    inferInstanceAs (CompactSpace (Limits.pullback A.hom A.hom : Scheme.{u}))
  obtain ⟨L⟩ := Scheme.OrderedAffineCover.nonempty_of_compactSpace (A ⊗ A).left
  obtain ⟨P, hP⟩ := exists_orderedAffineCover_subordinate L W hW
  refine ⟨P, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨ijl, h⟩ := hP i
    exact ⟨ijl.1, h.trans inf_le_left⟩
  · obtain ⟨ijl, h⟩ := hP i
    exact ⟨ijl.2.1, h.trans (inf_le_right.trans inf_le_left)⟩
  · obtain ⟨ijl, h⟩ := hP i
    exact ⟨ijl.2.2, h.trans (inf_le_right.trans inf_le_right)⟩

#print axioms structureCech_homology_subsingleton_of_card_le_aux
#print axioms exists_kunneth_addition_cover_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

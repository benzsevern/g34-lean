module

public import HodgeLean.Adapters.NormalConeB4Defs

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

theorem a3b4b_symmetricAlgebra_finiteType (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] : Algebra.FiniteType R (SymmetricAlgebra R M) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine ⟨⟨s.image (SymmetricAlgebra.ι R M), ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  clear ‹x ∈ ⊤›
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | ι x =>
    have hle : Submodule.span R (s : Set M) ≤
        (Subalgebra.toSubmodule (Algebra.adjoin R
          ((s.image (SymmetricAlgebra.ι R M) : Finset _) : Set _))).comap
          (SymmetricAlgebra.ι R M) := by
      rw [Submodule.span_le]
      intro y hy
      exact Algebra.subset_adjoin (by simpa using ⟨y, hy, rfl⟩)
    exact hle (hs ▸ Submodule.mem_top)
  | mul a b ha hb => exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb => exact Subalgebra.add_mem _ ha hb

theorem a3b4b_conormalAlg_finiteType {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) :
    Algebra.FiniteType R (a3b3_conormalAlg I) := by
  have : Module.Finite R I := Module.Finite.iff_fg.2 hI
  have : Module.Finite R I.Cotangent :=
    Module.Finite.of_surjective I.toCotangent I.toCotangent_surjective
  have := a3b4b_symmetricAlgebra_finiteType R I.Cotangent
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R _)
    (Ideal.Quotient.mkₐ_surjective R _)

set_option backward.isDefEq.respectTransparency.types false in

theorem a3b4b_relativeGluing_toBase {X : Scheme.{u}} {F : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u}}
    {α : (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf ⟶ F} (H : α.Coequifibered)
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (hP : ∀ U : X.AffineZariskiSite, P (Spec.map (α.app (Opposite.op U)))) :
    P (Scheme.AffineZariskiSite.relativeGluingData H).toBase := by
  apply IsZariskiLocalAtTarget.of_openCover (Scheme.AffineZariskiSite.directedCover X)
  intro U
  have h := ((Scheme.AffineZariskiSite.relativeGluingData H).isPullback_natTrans_ι_toBase U).flip
  have hU : P ((Scheme.AffineZariskiSite.relativeGluingData H).natTrans.app U) := by
    change P (Spec.map (α.app (Opposite.op U)) ≫ _)
    exact (MorphismProperty.cancel_right_of_respectsIso P _ _).2 (hP U)
  rw [← h.isoPullback_hom_snd] at hU
  exact (MorphismProperty.cancel_left_of_respectsIso P _ _).1 hU

set_option backward.isDefEq.respectTransparency.types false in

theorem a3b4b_normalBundle_finiteType (X : Scheme.{u}) [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (H : (a3b3_normalDiagramMap X I).Coequifibered) :
    LocallyOfFiniteType (a3b3_normalBundleProj X I H) ∧
      IsAffineHom (a3b3_normalBundleProj X I H) := by
  refine ⟨a3b4b_relativeGluing_toBase H (@LocallyOfFiniteType : MorphismProperty Scheme.{u})
    fun U => ?_, a3b4b_relativeGluing_toBase H (@IsAffineHom : MorphismProperty Scheme.{u})
    fun U => inferInstance⟩
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian ⟨U.1, U.2⟩
  have := a3b4b_conormalAlg_finiteType (I.ideal ⟨U.1, U.2⟩) (IsNoetherian.noetherian _)
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 this

end HodgeLean.Adapters

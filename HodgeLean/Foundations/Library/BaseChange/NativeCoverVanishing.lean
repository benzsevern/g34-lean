module

public import HodgeLean.Foundations.Library.BaseChange.OrderedAffineCoverComparison

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- Transfer positive native vanishing between two ordered affine covers,
with the structure map and its geometric instances supplied explicitly.
Source: Hartshorne, Algebraic Geometry, III.4.5;
Stacks Project, Tag 01FG (Čech cohomology of sheaves).
Consumer: OpenConsumer.lean:29, residue-fibre cover vanishing for U2 frames.
-/
theorem native_cover_positive_vanishing_transfer
    (A : Type u) (hA : CommRing A) (Z : Scheme.{u})
    (g : Z ⟶ Spec (.of A)) (hg : IsSeparated g)
    (M : Z.Modules) (hM : M.IsQuasicoherent)
    (K L : Z.OrderedAffineCover) (q : ℕ)
    (hv : Subsingleton ((Scheme.Modules.toOModulePresheaf g M).HSucc K q)) :
    Subsingleton ((Scheme.Modules.toOModulePresheaf g M).HSucc L q) := by
  obtain ⟨e⟩ := @Scheme.Modules.orderedAffineCover_positive_cohomology_equiv
    A hA Z g hg M hM K L q
  exact ⟨fun a b => e.symm.injective (hv.elim _ _)⟩

#print axioms native_cover_positive_vanishing_transfer
end HodgeLean.Foundations.Library.BaseChange

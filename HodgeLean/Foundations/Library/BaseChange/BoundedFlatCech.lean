module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveCoherentFiniteness
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.OModulePresheafHom
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.DFinsupp

@[expose] public section

/-! # Bounded flat native Čech complexes before projective replacement -/
noncomputable section
universe u
open CategoryTheory
namespace AlgebraicGeometry

/-- No increasing simplex has more vertices than the finite cover. -/
theorem Scheme.OrderedAffineCover.idx_isEmpty_of_card_le
    {X : Scheme.{u}} (K : X.OrderedAffineCover) (q : ℕ)
    (hq : Fintype.card K.ι ≤ q) : IsEmpty (K.Idx q) := by
  refine ⟨fun s => ?_⟩
  have h := Fintype.card_le_of_injective s.1 s.2.injective
  rw [Fintype.card_fin] at h
  omega

/-- The literal ordered Čech cochains vanish above the size of the cover. -/
theorem OModulePresheaf.cochain_subsingleton_of_card_le
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    (F : OModulePresheaf f) (K : X.OrderedAffineCover) (q : ℕ)
    (hq : Fintype.card K.ι ≤ q) : Subsingleton (F.cochain K q) := by
  letI := K.idx_isEmpty_of_card_le q hq
  exact inferInstance

/-- Finite products preserve flatness; the factors need not be finite modules. -/
theorem flat_finite_pi {R : Type u} [CommRing R] {ι : Type u} [Fintype ι]
    (P : ι → Type u) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Flat R (P i)] : Module.Flat R (∀ i, P i) := by
  exact Module.Flat.of_linearEquiv
    (DFinsupp.linearEquivFunOnFintype : (Π₀ i, P i) ≃ₗ[R] (∀ i, P i)).symm

/-- Affine S-flatness makes every original Čech term flat over the base.
Source: Hartshorne, Algebraic Geometry, III.12.1, affine-cover construction. -/
theorem Scheme.Modules.orderedCech_flat
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsSeparated f] (M : X.Modules)
    (hflat : ∀ U : X.Opens, IsAffineOpen U →
      Module.Flat R (Scheme.Modules.sectionModuleOverBase f M U))
    (K : X.OrderedAffineCover) (q : ℕ) :
    Module.Flat R ((Scheme.Modules.toOModulePresheaf f M).cochain K q) := by
  letI (s : K.Idx q) : Module.Flat R
      ((Scheme.Modules.toOModulePresheaf f M).obj (K.inter s)) :=
    hflat _ (K.affineInter f s).property
  exact flat_finite_pi _

/-- A projective coherent S-flat sheaf has an actual bounded flat Čech
complex with finite cohomology, using its original section restrictions.
Source: Hartshorne, Algebraic Geometry, III.5.2, III.8.8 and III.12.1. -/
theorem Scheme.Modules.projective_exists_bounded_flat_cech
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsProjective f]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U →
      Module.Flat R (Scheme.Modules.sectionModuleOverBase f M U)) :
    ∃ K : X.OrderedAffineCover,
      (∀ q, Module.Flat R ((Scheme.Modules.toOModulePresheaf f M).cochain K q)) ∧
      (∀ q, Fintype.card K.ι ≤ q →
        Subsingleton ((Scheme.Modules.toOModulePresheaf f M).cochain K q)) ∧
      Module.Finite R ((Scheme.Modules.toOModulePresheaf f M).H0 K) ∧
      ∀ q, Module.Finite R ((Scheme.Modules.toOModulePresheaf f M).HSucc K q) := by
  obtain ⟨K, h0, hpos⟩ := Scheme.Modules.projective_exists_finite_cohomology_cover f M
  exact ⟨K, Scheme.Modules.orderedCech_flat f M hflat K,
    (Scheme.Modules.toOModulePresheaf f M).cochain_subsingleton_of_card_le K, h0, hpos⟩

#print axioms Scheme.OrderedAffineCover.idx_isEmpty_of_card_le
#print axioms OModulePresheaf.cochain_subsingleton_of_card_le
#print axioms flat_finite_pi
#print axioms Scheme.Modules.orderedCech_flat
#print axioms Scheme.Modules.projective_exists_bounded_flat_cech
end AlgebraicGeometry

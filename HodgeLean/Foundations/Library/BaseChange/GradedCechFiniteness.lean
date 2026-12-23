module

public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.TwistingSheafSerreVanishing
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechGradedModuleFiniteCohomology

@[expose] public section

/-! # Finiteness of native cohomology through an actual graded comparison

The input is a degreewise comparison commuting with the original differential.
In particular, an arbitrary choice of cohomology isomorphisms is not an input.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory

namespace AlgebraicGeometry.OModulePresheaf

/-- Restrict a commuting pair of linear equivalences to the original kernels. -/
def kernelEquivOfCommuting
    {R A B A' B' : Type u} [CommRing R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B']
    [Module R A] [Module R B] [Module R A'] [Module R B']
    (d : A →ₗ[R] B) (d' : A' →ₗ[R] B')
    (e : A ≃ₗ[R] A') (e' : B ≃ₗ[R] B')
    (h : ∀ x, e' (d x) = d' (e x)) :
    LinearMap.ker d ≃ₗ[R] LinearMap.ker d' where
  toFun x := ⟨e x, LinearMap.mem_ker.mpr (by rw [← h, x.2, map_zero])⟩
  invFun x := ⟨e.symm x, LinearMap.mem_ker.mpr (by
    apply e'.injective
    rw [h, LinearEquiv.apply_symm_apply, x.2, map_zero])⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' r x := Subtype.ext (map_smul e r x.val)

/-- A commuting degreewise equivalence identifies the actual kernel/image quotients. -/
def quotientKernelEquivOfCommuting
    {R A B C A' B' C' : Type u} [CommRing R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    [Module R A] [Module R B] [Module R C]
    [Module R A'] [Module R B'] [Module R C']
    (d : A →ₗ[R] B) (δ : B →ₗ[R] C)
    (d' : A' →ₗ[R] B') (δ' : B' →ₗ[R] C')
    (eA : A ≃ₗ[R] A') (eB : B ≃ₗ[R] B') (eC : C ≃ₗ[R] C')
    (hd : ∀ x, eB (d x) = d' (eA x))
    (hδ : ∀ x, eC (δ x) = δ' (eB x)) :
    (LinearMap.ker δ ⧸ (LinearMap.range d).comap (LinearMap.ker δ).subtype) ≃ₗ[R]
      (LinearMap.ker δ' ⧸ (LinearMap.range d').comap (LinearMap.ker δ').subtype) := by
  let E := kernelEquivOfCommuting δ δ' eB eC hδ
  apply Submodule.Quotient.equiv _ _ E
  ext z
  constructor
  · rintro ⟨x, ⟨y, hy⟩, rfl⟩
    exact ⟨eA y, (hd y).symm.trans (congrArg eB hy)⟩
  · rintro ⟨y, hy⟩
    refine ⟨E.symm z, ?_, E.apply_symm_apply z⟩
    refine ⟨eA.symm y, ?_⟩
    apply eB.injective
    change eB (d (eA.symm y)) = eB (eB.symm z.val)
    rw [hd, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hy]
    rfl

open ProjSpaceCech
attribute [local instance] GradedModule.acg GradedModule.modR
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule
  GradedModule.H.addCommGroup GradedModule.H.module

/-- An actual graded presentation with a commuting comparison proves native
Čech finiteness in every degree, over any Noetherian coefficient ring.
Source: Hartshorne, Algebraic Geometry, III.5.2, graded-module computation. -/
theorem finite_cohomology_of_graded_comparison
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    (F : OModulePresheaf f) (K : X.OrderedAffineCover)
    {n : ℕ} (D : GradedModule R n) (hD : GradedModule.IsFG D)
    (e : ∀ q, GradedModule.cochain D q ≃ₗ[R] F.cochain K q)
    (he : ∀ q x, e (q + 1) (GradedModule.d D q x) = F.d K q (e q x)) :
    Module.Finite R (F.H0 K) ∧ ∀ q, Module.Finite R (F.HSucc K q) := by
  constructor
  · have : Module.Finite R (GradedModule.H D 0) :=
      GradedModule.finite_cohomology_of_isFG D hD 0
    exact Module.Finite.equiv (M := GradedModule.H D 0)
      (kernelEquivOfCommuting (GradedModule.d D 0) (F.d K 0) (e 0) (e 1) (he 0))
  · intro q
    have : Module.Finite R (GradedModule.H D (q + 1)) :=
      GradedModule.finite_cohomology_of_isFG D hD (q + 1)
    exact Module.Finite.equiv (M := GradedModule.H D (q + 1))
      (quotientKernelEquivOfCommuting
        (GradedModule.d D q) (GradedModule.d D (q + 1))
        (F.d K q) (F.d K (q + 1)) (e q) (e (q + 1)) (e (q + 2))
        (he q) (he (q + 1)))

#print axioms kernelEquivOfCommuting
#print axioms quotientKernelEquivOfCommuting
#print axioms finite_cohomology_of_graded_comparison

end AlgebraicGeometry.OModulePresheaf

namespace AlgebraicGeometry.ProjSpace
open ProjSpaceCech
attribute [local instance] GradedModule.acg GradedModule.modR
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule
  GradedModule.H.addCommGroup GradedModule.H.module
attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] [IsNoetherianRing R] (n : ℕ)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

/-- Finiteness of every native cohomology group of a nonnegative twisting
sheaf, with the actual standard cover and structural coefficient action.
Source: Hartshorne, Algebraic Geometry, III.5.1–5.2. -/
theorem twistingSectionPresheaf_finite_cohomology (d : ℕ) :
    Module.Finite R ((twistingSectionPresheaf R n d).H0
      (stdCoverPullback (𝟙 (Proj 𝒜)))) ∧
      ∀ q, Module.Finite R ((twistingSectionPresheaf R n d).HSucc
        (stdCoverPullback (𝟙 (Proj 𝒜))) q) := by
  constructor
  · have : Module.Finite R (GradedModule.H (GradedModule.FD R n d) 0) :=
      GradedModule.finite_cohomology_FD R n d 0
    exact Module.Finite.equiv (M := GradedModule.H (GradedModule.FD R n d) 0)
      (OModulePresheaf.kernelEquivOfCommuting _ _
        (twistingCochainEquiv R n d 0) (twistingCochainEquiv R n d 1)
        (twistingCochainEquiv_d R n d 0))
  · intro q
    have : Module.Finite R (GradedModule.H (GradedModule.FD R n d) (q + 1)) :=
      GradedModule.finite_cohomology_FD R n d (q + 1)
    exact Module.Finite.equiv (M := GradedModule.H (GradedModule.FD R n d) (q + 1))
      (OModulePresheaf.quotientKernelEquivOfCommuting _ _ _ _
        (twistingCochainEquiv R n d q) (twistingCochainEquiv R n d (q + 1))
        (twistingCochainEquiv R n d (q + 2))
        (twistingCochainEquiv_d R n d q) (twistingCochainEquiv_d R n d (q + 1)))

#print axioms twistingSectionPresheaf_finite_cohomology

end AlgebraicGeometry.ProjSpace

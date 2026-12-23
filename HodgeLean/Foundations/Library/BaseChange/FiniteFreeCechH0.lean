module

public import HodgeLean.Foundations.Library.BaseChange.GradedCechFiniteness

@[expose] public section

/-! # Finite H⁰ for finite sums of native twisting sheaves -/
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (L : X.Modules) (J : Type u) [Finite J]
    (K : X.OrderedAffineCover)

/-- Finite sums of native module sheaves preserve finite degree-zero Čech
cohomology. The injection is induced by the actual finite-free section maps.
Source: Hartshorne, Algebraic Geometry, III.4, additivity of Čech cohomology. -/
theorem finiteFreeTensor_finite_H0
    [Module.Finite R ((toOModulePresheaf f L).H0 K)] :
    Module.Finite R ((toOModulePresheaf f
      (tensor (X := X) (SheafOfModules.free J : X.Modules) L)).H0 K) := by
  let F := toOModulePresheaf f
    (tensor (X := X) (SheafOfModules.free J : X.Modules) L)
  let G := toOModulePresheaf f L
  let E (q : ℕ) := finiteFreeTensorCochainEquiv f L J K q
  let p : F.H0 K →ₗ[R] (J → G.H0 K) :=
    LinearMap.pi fun j =>
      LinearMap.codRestrict (G.H0 K)
        (((LinearMap.proj j).comp (E 0).toLinearMap).comp (F.H0 K).subtype)
        (fun z => by
          apply LinearMap.mem_ker.mpr
          have h := congrFun (finiteFreeTensorCochainEquiv_d f L J K 0 z.val) j
          rw [z.2, map_zero] at h
          exact h.symm)
  have hp : Function.Injective p := by
    intro z w h
    apply Subtype.ext
    apply (E 0).injective
    funext j
    exact congrArg Subtype.val (congrFun h j)
  exact Module.Finite.of_injective p hp

#print axioms finiteFreeTensor_finite_H0

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.ProjSpace
open CategoryTheory Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Finite H⁰ for an arbitrary finite free tensor product with O(d).
Source: Hartshorne, Algebraic Geometry, III.5.1. -/
theorem finiteFreeTwisting_finite_H0
    (R : Type u) [CommRing R] [IsNoetherianRing R] (n d : ℕ)
    (J : Type u) [Finite J] :
    let X := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
    Module.Finite R ((toOModulePresheaf ((𝟙 X) ≫ π R n)
      (tensor (X := X) (SheafOfModules.free J : X.Modules)
        ((twistingSheaf R n).tensorPow d))).H0 (stdCoverPullback (𝟙 X))) := by
  have := (twistingSectionPresheaf_finite_cohomology R n d).1
  exact finiteFreeTensor_finite_H0 _ _ J _

#print axioms finiteFreeTwisting_finite_H0
end AlgebraicGeometry.ProjSpace

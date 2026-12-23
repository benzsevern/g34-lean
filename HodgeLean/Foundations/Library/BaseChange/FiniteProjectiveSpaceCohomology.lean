module

public import HodgeLean.Foundations.Library.BaseChange.FiniteProjectiveSpaceH0
public import HodgeLean.Foundations.Library.BaseChange.PushforwardCochains

@[expose] public section

/-! # Coherent finiteness on inverse-image coordinate covers -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory
namespace AlgebraicGeometry.ProjSpace
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (n : ℕ)
include R n
variable {X : Scheme.{u}} (ι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) [IsFinite ι]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]

/-- A finite map to coordinate projective space transports all-degree
coherent finiteness through the actual pushforward cochain equivalence.
In particular this applies to every closed immersion into projective space.
Source: Hartshorne, Algebraic Geometry, III.5.2 and II.5.8(d). -/
theorem finite_cohomology_of_finite_map :
    Module.Finite R ((toOModulePresheaf (R := R) (ι ≫ π R n) F).H0 (stdCoverPullback ι)) ∧
      ∀ q, Module.Finite R ((toOModulePresheaf (R := R) (ι ≫ π R n) F).HSucc
        (stdCoverPullback ι) q) := by
  have := isQuasicoherent_affinePushforward ι F
  have := isFiniteType_finitePushforward ι F
  refine ⟨finite_H0_anyCover_of_finite_map R n ι F _, ?_⟩
  intro q
  have hfin := (coherent_finite_cohomology R n ((pushforward ι).obj F)).2 q
  have : Module.Finite R ((toOModulePresheaf (R := R) (π R n)
      ((pushforward ι).obj F)).HSucc
      (stdCoverPullback (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)))) q) :=
    Eq.mp (congrArg (fun f => Module.Finite R
      ((toOModulePresheaf (R := R) f ((pushforward ι).obj F)).HSucc
        (stdCoverPullback (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)))) q))
      (Category.id_comp (π R n))) hfin
  exact Module.Finite.equiv (pushforwardHSuccEquiv ι (π R n) F
    (stdCoverPullback (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)))) q)

/-- The existing projective-space theorem is recovered by taking the
identity finite morphism in the general finite-map result.
Source: Hartshorne, Algebraic Geometry, III.5.2. -/
theorem finite_cohomology_identity (G : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).Modules)
    [SheafOfModules.IsQuasicoherent
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatSheaf) G]
    [SheafOfModules.IsFiniteType
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).ringCatSheaf) G] :
    Module.Finite R ((toOModulePresheaf (R := R) ((𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))) ≫ π R n) G).H0
      (stdCoverPullback (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))))) ∧
      ∀ q, Module.Finite R ((toOModulePresheaf (R := R) ((𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))) ≫ π R n) G).HSucc
        (stdCoverPullback (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)))) q) :=
  finite_cohomology_of_finite_map R n (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))) G

#print axioms finite_cohomology_of_finite_map
#print axioms finite_cohomology_identity
end AlgebraicGeometry.ProjSpace

module

public import HodgeLean.Foundations.Library.BaseChange.InverseImageCechTransport
public import HodgeLean.Foundations.Library.BaseChange.KernelComparison

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.Scheme.Modules
universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsSeparated f]
    (g : Y ⟶ Spec (.of A)) (p : Y ⟶ X) [IsAffineHom p]
    (hp : IsPullback p g f (Scheme.TwoAffineOpenCover.specMap R A))
    (M : X.Modules) [M.IsQuasicoherent] (K : X.OrderedAffineCover)

/-- The original scalar section comparison followed by intersection transport. -/
def geometricCechEquiv (q : ℕ) :
    TensorProduct R A ((toOModulePresheaf f M).cochain K q) ≃ₗ[A]
      (toOModulePresheaf g ((pullback p).obj M)).cochain (K.affinePullback p) q :=
  (LinearEquiv.ofBijective (geometricCochainComparison f g p hp.w M K q)
    (geometricCochainComparison_bijective f g p hp.w M K hp q)).trans
      (inverseImageCochainEquiv g p M K q)

/-- The geometric equivalence commutes with the original differential.
Source: Hartshorne, Algebraic Geometry, III.12.1. -/
theorem geometricCechEquiv_d (q : ℕ) :
    ((toOModulePresheaf g ((pullback p).obj M)).d (K.affinePullback p) q).comp
      (geometricCechEquiv f g p hp M K q).toLinearMap =
    (geometricCechEquiv f g p hp M K (q + 1)).toLinearMap.comp
      (((toOModulePresheaf f M).d K q).baseChange A) := by
  apply LinearMap.ext
  intro c
  change (toOModulePresheaf g ((pullback p).obj M)).d (K.affinePullback p) q
    (inverseImageCochainEquiv g p M K q
      (geometricCochainComparison f g p hp.w M K q c)) = _
  rw [← inverseImageCochainEquiv_d]
  exact congrArg (inverseImageCochainEquiv g p M K (q + 1))
    (LinearMap.congr_fun (geometricCochainComparison_d f g p hp.w M K q) c)

/-- The original maps identify degree-zero scalar Čech cycles with the
native cycles on the inverse-image affine cover.
Source: Hartshorne, Algebraic Geometry, III.12.1. -/
def geometricCechH0Equiv :
    LinearMap.ker (((toOModulePresheaf f M).d K 0).baseChange A) ≃ₗ[A]
      (toOModulePresheaf g ((pullback p).obj M)).H0 (K.affinePullback p) :=
  LinearEquiv.ofBijective _ (TwoChartCech.kernelComparison_bijective _ _ _ _
    (geometricCechEquiv_d f g p hp M K 0)
    (geometricCechEquiv f g p hp M K 0).bijective
    (geometricCechEquiv f g p hp M K 1).injective)

/-- The original maps identify every positive scalar Čech cohomology group
with native cohomology on the inverse-image affine cover.
Source: Hartshorne, Algebraic Geometry, III.12.1. -/
def geometricCechHSuccEquiv (q : ℕ) :
    (LinearMap.ker (((toOModulePresheaf f M).d K (q + 1)).baseChange A) ⧸
      (LinearMap.range (((toOModulePresheaf f M).d K q).baseChange A)).comap
        (LinearMap.ker (((toOModulePresheaf f M).d K (q + 1)).baseChange A)).subtype) ≃ₗ[A]
      (toOModulePresheaf g ((pullback p).obj M)).HSucc (K.affinePullback p) q :=
  HodgeLean.Foundations.Library.BaseChange.cohomologyEquivOfCochainEquiv _ _ _ _
    (geometricCechEquiv f g p hp M K q)
    (geometricCechEquiv f g p hp M K (q + 1))
    (geometricCechEquiv f g p hp M K (q + 2))
    (geometricCechEquiv_d f g p hp M K q)
    (geometricCechEquiv_d f g p hp M K (q + 1))

#print axioms geometricCechEquiv
#print axioms geometricCechEquiv_d
#print axioms geometricCechH0Equiv
#print axioms geometricCechHSuccEquiv
end AlgebraicGeometry.Scheme.Modules

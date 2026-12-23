module

public import HodgeLean.Foundations.Library.BaseChange.GeometricCochainDifferential
public import HodgeLean.Foundations.Library.BaseChange.AffineCoverPullback
public import HodgeLean.Foundations.Library.BaseChange.OrderedVertices
public import HodgeLean.Foundations.Library.BaseChange.CohomologyEquiv

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
namespace AlgebraicGeometry.Scheme.Modules
universe u
variable {A : Type u} [CommRing A] {X Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) (p : Y ⟶ X) [IsAffineHom p]
    (M : X.Modules) (K : X.OrderedAffineCover)

/-- Section restriction across the equality of actual inverse-image intersections. -/
def inverseImageCochainEquiv (q : ℕ) :
    (∀ s : K.Idx q, sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ K.inter s)) ≃ₗ[A]
      (toOModulePresheaf g ((pullback p).obj M)).cochain (K.affinePullback p) q :=
  LinearEquiv.piCongrRight fun s =>
    (toOModulePresheaf g ((pullback p).obj M)).resEq
      (K.affinePullback_inter p s).symm

/-- The section transports commute with the literal alternating differentials.
Source: Hartshorne, Algebraic Geometry, III.4, restriction maps in the Čech complex. -/
theorem inverseImageCochainEquiv_d (q : ℕ)
    (c : ∀ s : K.Idx q,
      sectionModuleOverBase g ((pullback p).obj M) (p ⁻¹ᵁ K.inter s)) :
    inverseImageCochainEquiv g p M K (q + 1)
      (inverseImageCechDifferential g p M K q c) =
      (toOModulePresheaf g ((pullback p).obj M)).d (K.affinePullback p) q
        (inverseImageCochainEquiv g p M K q c) := by
  funext s
  change (toOModulePresheaf g ((pullback p).obj M)).res _
    (inverseImageCechDifferential g p M K q c s) = _
  simp only [inverseImageCechDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum,
    OModulePresheaf.d_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  apply congrArg (fun x => (-1 : ℤ) ^ (j : ℕ) • x)
  change (toOModulePresheaf g ((pullback p).obj M)).res _
    ((toOModulePresheaf g ((pullback p).obj M)).res _ _) =
    (toOModulePresheaf g ((pullback p).obj M)).res _
      ((toOModulePresheaf g ((pullback p).obj M)).res _ _)
  rw [OModulePresheaf.res_res, OModulePresheaf.res_res]
  rfl

/-- The literal inverse-image complex has the native cohomology of the
pulled-back cover, through the original section transports.
Source: Hartshorne, Algebraic Geometry, III.4 and III.12.1. -/
theorem inverseImageCech_HSucc_affinePullback (q : ℕ) :
    let d := inverseImageCechDifferential g p M K
    let F := toOModulePresheaf g ((pullback p).obj M)
    Nonempty
      ((LinearMap.ker (d (q + 1)) ⧸
        (LinearMap.range (d q)).comap (LinearMap.ker (d (q + 1))).subtype) ≃ₗ[A]
        F.HSucc (K.affinePullback p) q) := by
  let E := inverseImageCochainEquiv g p M K
  let d := inverseImageCechDifferential g p M K
  let F := toOModulePresheaf g ((pullback p).obj M)
  have h (i : ℕ) : (F.d (K.affinePullback p) i).comp (E i).toLinearMap =
      (E (i + 1)).toLinearMap.comp (d i) := by
    apply LinearMap.ext
    intro c
    exact (inverseImageCochainEquiv_d g p M K i c).symm
  exact ⟨HodgeLean.Foundations.Library.BaseChange.cohomologyEquivOfCochainEquiv
    (d q) (d (q + 1)) (F.d (K.affinePullback p) q)
    (F.d (K.affinePullback p) (q + 1))
    (E q) (E (q + 1)) (E (q + 2)) (h q) (h (q + 1))⟩

#print axioms inverseImageCochainEquiv
#print axioms inverseImageCochainEquiv_d
#print axioms inverseImageCech_HSucc_affinePullback
end AlgebraicGeometry.Scheme.Modules

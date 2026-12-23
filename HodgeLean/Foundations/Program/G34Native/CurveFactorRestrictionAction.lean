module

public import HodgeLean.Foundations.Program.G34Native.CurveFactorQuadraticCharacters
public import HodgeLean.Foundations.Library.Curves.JacobianDeckCharacters

/-! # Group-ring actions through a character-restricting map to a curve factor

Let `i : H¹(J(C)) → H¹(P)` be any linear map whose effect on period characters is restriction
to the saturated factor lattice `Λ_P ⊆ Λ` of a `CurveFactorData`. With `e` the primitive numerator
and `q` the quadratic numerator, and `ρ` the inverse deck representation on `H¹(J(C))`:
- `i ∘ ρ[e*] = d • i`, where `ρ[a*] = ∑ a(g⁻¹) ρ(g)` is precomposition with `a` on characters;
- `ρ[e*] = s ∘ i` for an explicit `s`, and `i ∘ s = d • id` (so `i` is onto);
- `W.J ∘ i = i ∘ ρ[q*]`.
Generic over the group, the cover and the factor. -/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations HodgeLean.Papers
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
namespace HodgeLean.Foundations.Program.G34Native
attribute [local irreducible] b5_model b2_abelianF b5_periodEquiv

namespace CurveFactorRestriction

/-- Pointwise integer multiples of additive homomorphisms. -/
theorem addHom_zsmul_apply {A C : Type} [AddCommGroup A] [AddCommGroup C] (k : ℤ) (f : A →+ C)
    (x : A) : (k • f) x = k • f x := rfl

/-- Pointwise natural multiples of additive homomorphisms. -/
theorem addHom_nsmul_apply {A C : Type} [AddCommGroup A] [AddCommGroup C] (k : ℕ) (f : A →+ C)
    (x : A) : (k • f) x = k • f x := rfl

/-- Pointwise integer multiples of linear endomorphisms. -/
theorem linearMap_zsmul_apply {M : Type} [AddCommGroup M] [Module ℚ M] (k : ℤ)
    (f : M →ₗ[ℚ] M) (x : M) : (k • f) x = k • f x := rfl

/-- Pointwise finite sums of additive homomorphisms. -/
theorem addHom_sum_apply {I A C : Type} [AddCommGroup A] [AddCommGroup C] (s : Finset I)
    (f : I → A →+ C) (x : A) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (f a x + ·) ih

variable {G : Type} [Group G] [Fintype G] {n : ℕ} (D : GaloisCurveCover G n)
  (B : CurveFactorData D)

/-- The group-ring element `∑ a(g⁻¹) g` acting on rational `H¹` of the Jacobian through the inverse
deck representation; on period characters it is precomposition with `∑ a(g) g_*`. Source: Serre,
*Linear representations of finite groups* (1977), §6.1 (citation not checked against the text);
`curveJacobianRepresentation`. -/
def groupRingH1 (a : G → ℤ) : Module.End ℚ (HQ (curveJacobian D.C).X 1) :=
  ∑ g, a g⁻¹ • curveJacobianRepresentation D.C D.holomorphic_action g

set_option maxHeartbeats 400000 in
/-- On period characters `ρ[a*]` is precomposition with the period action of `a`. Source:
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §§1.2, 11.4 (citation not checked
against the text); `curveJacobianRepresentation_h1_apply`. -/
theorem groupRingH1_h1 (a : G → ℤ) (χ : HQ (curveJacobian D.C).X 1)
    (l : b3_periodLattice ℂ D.C) :
    curveJacobian_h1 D.C (groupRingH1 D a χ) l =
      curveJacobian_h1 D.C χ (b4_groupEnd ℂ a l) := by
  have hg : ∀ g : G, curveJacobian_h1 D.C
      ((a g⁻¹ • curveJacobianRepresentation D.C D.holomorphic_action g) χ) l =
        a g⁻¹ • curveJacobian_h1 D.C χ (b4_latticeAct ℂ g⁻¹ l) := by
    intro g
    rw [linearMap_zsmul_apply, map_zsmul, addHom_zsmul_apply, curveJacobianRepresentation_h1_apply]
  have hL : curveJacobian_h1 D.C (groupRingH1 D a χ) l =
      ∑ g : G, a g⁻¹ • curveJacobian_h1 D.C χ (b4_latticeAct ℂ g⁻¹ l) := by
    unfold groupRingH1
    rw [LinearMap.sum_apply, map_sum, addHom_sum_apply]
    exact Finset.sum_congr rfl fun g _ => hg g
  have hR : curveJacobian_h1 D.C χ (b4_groupEnd ℂ a l) =
      ∑ g : G, a g • curveJacobian_h1 D.C χ (b4_latticeAct ℂ g l) := by
    unfold b4_groupEnd
    rw [addHom_sum_apply, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [addHom_zsmul_apply, map_zsmul]
  rw [hL, hR]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => rfl

/-- The primitive numerator, corestricted to the saturated factor lattice.
Source: `CurveFactorData.projector_sq`, `mem_projectorLattice`. -/
def projectorCorestrict : b3_periodLattice ℂ D.C →+ B.lattice D where
  toFun l := ⟨b4_groupEnd ℂ B.coefficient l,
    (mem_projectorLattice _ _ _).mpr (B.projector_sq l)⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

/-- Precomposition of factor characters with the corestricted numerator, read on `H¹`.
Source: `curveJacobian_h1`, `CurveFactorData.h1`. -/
def extendH1 : HQ (B.fiber D).X 1 →ₗ[ℚ] HQ (curveJacobian D.C).X 1 :=
  (curveJacobian_h1 D.C).symm.toLinearMap ∘ₗ
    ({ toFun := fun ψ : B.lattice D →+ ℚ => ψ.comp (projectorCorestrict D B)
       map_add' := fun _ _ => AddMonoidHom.ext fun _ => rfl
       map_smul' := fun _ _ => AddMonoidHom.ext fun _ => rfl } :
      (B.lattice D →+ ℚ) →ₗ[ℚ] (b3_periodLattice ℂ D.C →+ ℚ)) ∘ₗ
    (B.h1 D).toLinearMap

variable {D B}
variable (i : HQ (curveJacobian D.C).X 1 →ₗ[ℚ] HQ (B.fiber D).X 1)
  (hi : ∀ (χ : HQ (curveJacobian D.C).X 1) (x : B.lattice D),
    B.h1 D (i χ) x = curveJacobian_h1 D.C χ (x : b3_periodLattice ℂ D.C))
include hi

set_option maxHeartbeats 400000 in
/-- `i ∘ ρ[e*] = d • i`.
Source: `groupRingH1_h1`, `mem_projectorLattice`. -/
theorem restrict_projector (χ : HQ (curveJacobian D.C).X 1) :
    i (groupRingH1 D B.coefficient χ) = B.denominator • i χ := by
  apply (B.h1 D).injective
  refine AddMonoidHom.ext fun x => ?_
  have hx : b4_groupEnd ℂ B.coefficient (x : b3_periodLattice ℂ D.C) =
      B.denominator • (x : b3_periodLattice ℂ D.C) :=
    (mem_projectorLattice _ _ _).mp x.2
  rw [hi, groupRingH1_h1, hx, map_nsmul, map_nsmul, addHom_nsmul_apply, hi]

set_option maxHeartbeats 400000 in
/-- `ρ[e*] = s ∘ i` with `s = extendH1`.
Source: `groupRingH1_h1`. -/
theorem groupRing_eq_extend :
    groupRingH1 D B.coefficient = extendH1 D B ∘ₗ i := by
  refine LinearMap.ext fun χ => ?_
  apply (curveJacobian_h1 D.C).injective
  refine AddMonoidHom.ext fun l => ?_
  rw [groupRingH1_h1, LinearMap.comp_apply]
  change _ = curveJacobian_h1 D.C ((curveJacobian_h1 D.C).symm
    ((B.h1 D (i χ)).comp (projectorCorestrict D B))) l
  rw [LinearEquiv.apply_symm_apply, AddMonoidHom.comp_apply, hi]
  rfl

set_option maxHeartbeats 400000 in
/-- `i ∘ s = d • id`.
Source: `mem_projectorLattice`. -/
theorem restrict_extend (y : HQ (B.fiber D).X 1) :
    i (extendH1 D B y) = B.denominator • y := by
  apply (B.h1 D).injective
  refine AddMonoidHom.ext fun x => ?_
  have hx : projectorCorestrict D B (x : b3_periodLattice ℂ D.C) = B.denominator • x :=
    Subtype.ext ((mem_projectorLattice _ _ _).mp x.2)
  rw [hi, map_nsmul, addHom_nsmul_apply]
  change curveJacobian_h1 D.C ((curveJacobian_h1 D.C).symm
    ((B.h1 D y).comp (projectorCorestrict D B))) _ = _
  rw [LinearEquiv.apply_symm_apply, AddMonoidHom.comp_apply, hx, map_nsmul]

set_option maxHeartbeats 400000 in
/-- `W.J ∘ i = i ∘ ρ[q*]`.
Source: `CurveFactorData.h1_quadratic`, `groupRingH1_h1`. -/
theorem restrict_quadratic (χ : HQ (curveJacobian D.C).X 1) :
    (B.fiber D).W.J (i χ) = i (groupRingH1 D B.quadratic_coefficient χ) := by
  apply (B.h1 D).injective
  refine AddMonoidHom.ext fun x => ?_
  rw [CurveFactorData.h1_quadratic, hi, hi, groupRingH1_h1]
  rfl

end CurveFactorRestriction

end HodgeLean.Foundations.Program.G34Native

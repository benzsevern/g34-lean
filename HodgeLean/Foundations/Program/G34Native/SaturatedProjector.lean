module

public import HodgeLean.Foundations.Program.G34Native.ImageOperators
public import HodgeLean.Foundations.Program.PrymVariationLatticeSaturation

@[expose] public section

/-! # The saturated lattice of a rational projector

For `a² = N a`, the integral lattice of its rational image is the `N`-eigenlattice.
This keeps the saturation needed for an embedded abelian factor.
-/

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

variable {Λ : Type} [AddCommGroup Λ] [Module.IsTorsionFree ℤ Λ]

/-- The integral eigenlattice of the rational projector `a/N`.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§5.3, 12.1. -/
def projectorLattice (a : Λ →+ Λ) (N : ℕ) : Submodule ℤ Λ :=
  LinearMap.ker (a.toIntLinearMap - (N : ℤ) • LinearMap.id)

/-- Membership in the integral eigenlattice is the original operator equation.
Source: the kernel definition of `projectorLattice`. -/
theorem mem_projectorLattice (a : Λ →+ Λ) (N : ℕ) (x : Λ) :
    x ∈ projectorLattice a N ↔ a x = N • x := by
  change a x - (N : ℤ) • x = 0 ↔ _
  rw [sub_eq_zero, natCast_zsmul]

/-- The integral eigenlattice is the saturation of the scaled image.
Source: Birkenhake–Lange, §§5.3, 12.1; Bourbaki, Algebra, Ch. VII, §1. -/
theorem projectorLattice_eq_saturation (a : Λ →+ Λ) (N : ℕ) (hN : N ≠ 0)
    (ha : ∀ x, a (a x) = N • a x) :
    projectorLattice a N = b63l_saturation (LinearMap.range a.toIntLinearMap) := by
  ext x
  rw [mem_projectorLattice]
  constructor
  · intro hx
    refine ⟨(N : ℤ), Int.natCast_ne_zero.mpr hN, x, ?_⟩
    change a x = (N : ℤ) • x
    simpa only [natCast_zsmul] using hx
  · rintro ⟨n, hn, y, hy⟩
    have heq : n • a x = n • (N • x) := by
      calc
        n • a x = a (n • x) := (map_zsmul a n x).symm
        _ = a (a y) := congrArg a hy.symm
        _ = N • a y := ha y
        _ = N • (n • x) := congrArg (fun z : Λ ↦ N • z) hy
        _ = n • (N • x) := by rw [smul_comm]
    exact (smul_right_injective Λ hn) heq

/-- The scaled projector lands in the saturated image lattice.
Source: Birkenhake–Lange, §12.1; the equation `a² = N a`. -/
def projectorLift (a : Λ →+ Λ) (N : ℕ) (ha : ∀ x, a (a x) = N • a x) :
    Λ →+ projectorLattice a N where
  toFun x := ⟨a x, (mem_projectorLattice a N (a x)).mpr (ha x)⟩
  map_zero' := Subtype.ext a.map_zero
  map_add' x y := Subtype.ext (a.map_add x y)

/-- On the saturated image, the scaled projector is multiplication by its denominator.
Source: Birkenhake–Lange, §12.1; `projectorLattice`. -/
theorem projectorLift_subtype (a : Λ →+ Λ) (N : ℕ)
    (ha : ∀ x, a (a x) = N • a x) (x : projectorLattice a N) :
    projectorLift a N ha x = N • x :=
  Subtype.ext ((mem_projectorLattice a N x).mp x.property)

/-- A commuting operator preserves the saturated image.
Source: Birkenhake–Lange, §§5.3, 12.1. -/
def saturatedImageOperator (a j : Λ →+ Λ) (N : ℕ)
    (hcomm : ∀ x, a (j x) = j (a x)) : projectorLattice a N →+ projectorLattice a N where
  toFun x := ⟨j x, (mem_projectorLattice a N _).mpr (by
    rw [hcomm, (mem_projectorLattice a N x).mp x.property, map_nsmul])⟩
  map_zero' := Subtype.ext j.map_zero
  map_add' x y := Subtype.ext (j.map_add x y)

/-- The quadratic equation is unchanged on the saturated image.
Source: Birkenhake–Lange, §§5.3, 12.1. -/
theorem saturatedImageOperator_sq (a j : Λ →+ Λ) (N : ℕ)
    (hcomm : ∀ x, a (j x) = j (a x)) (d : ℤ)
    (hj : ∀ x, j (j x) = d • x) (x : projectorLattice a N) :
    saturatedImageOperator a j N hcomm (saturatedImageOperator a j N hcomm x) = d • x :=
  Subtype.ext (hj x)

end HodgeLean.Foundations.Program.G34Native

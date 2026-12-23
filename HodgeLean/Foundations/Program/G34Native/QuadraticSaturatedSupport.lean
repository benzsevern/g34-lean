module

public import HodgeLean.Foundations.Program.G34Native.SaturatedProjector

@[expose] public section

/-! # Quadratic identities on saturated projector images -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- An operator identity on the numerator image extends to its saturated eigenlattice.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§5.3, 12.1;
torsion cancellation in an integral lattice. -/
theorem projectorLattice_identity_of_image {Λ : Type} [AddCommGroup Λ]
    [Module.IsTorsionFree ℤ Λ] (a f g : Λ →+ Λ) (N : ℕ) (hN : N ≠ 0)
    (h : ∀ x, f (a x) = g (a x)) (x : projectorLattice a N) :
    f x = g x := by
  have hx := (mem_projectorLattice a N x).mp x.property
  have he := h x
  rw [hx, map_nsmul, map_nsmul] at he
  exact (smul_right_injective Λ (Int.natCast_ne_zero.mpr hN))
    (by simpa only [natCast_zsmul] using he)

/-- The square equation needs only the numerator image, rather than all periods.
Source: Birkenhake–Lange, §§5.3, 12.1; restriction of rational group-ring operators. -/
theorem projectorLattice_quadratic_of_image {Λ : Type} [AddCommGroup Λ]
    [Module.IsTorsionFree ℤ Λ] (a j : Λ →+ Λ) (N : ℕ) (hN : N ≠ 0)
    (d : ℤ) (h : ∀ x, j (j (a x)) = d • a x) (x : projectorLattice a N) :
    j (j x) = d • (x : Λ) := by
  exact projectorLattice_identity_of_image a (j.comp j) (d • AddMonoidHom.id Λ)
    N hN h x

#print axioms projectorLattice_identity_of_image
#print axioms projectorLattice_quadratic_of_image
end HodgeLean.Foundations.Program.G34Native

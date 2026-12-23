module

public import HodgeLean.Foundations.Library.Hilbert.SectionMultiplication
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.ProjSpaceCechShiftedFractions

@[expose] public section

/-! # Coordinate trivializations between arbitrary adjacent twists -/

noncomputable section
open ProjSpaceCech

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: the coordinate product for one copy of a coordinate is its original
linear coordinate operator, for every native graded module.
Source: the definition of homogeneous localization; Hartshorne II.5. -/
theorem monMul_single_one {n : ℕ} (D : GradedModule ℂ n) (i : Fin (n + 1)) :
    GradedModule.monMul D (Pi.single (M := fun _ : Fin (n + 1) => ℕ) i 1) = D.xMul i := by
  rw [GradedModule.monMul_single, pow_one]

/-- Checked: adding one coordinate to a denominator raises its total degree by one.
Source: homogeneous localization; Hartshorne II.5. -/
theorem denominator_degree_add_one {n : ℕ} (a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    (∑ j, (((a + Pi.single (M := fun _ : Fin (n + 1) => ℕ) i 1) j : ℕ) : ℤ)) = (∑ j, (a j : ℤ)) + 1 := by
  have hs : (∑ j : Fin (n + 1), ((Pi.single (M := fun _ : Fin (n + 1) => ℕ) i 1 j : ℕ) : ℤ)) = 1 := by
    exact_mod_cast Fintype.sum_pi_single' i (1 : ℕ)
  simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, hs]

/-- Division by a coordinate on an actual homogeneous fraction, between arbitrary
adjacent integer twists.
Source: Hartshorne II.5, standard coordinate trivializations of O(1). -/
def adjacentCoordinateDenominator {n : ℕ} (D : GradedModule ℂ n) (t : ℤ)
    {S : Finset (Fin (n + 1))} (i : Fin (n + 1)) (hi : i ∈ S)
    (x : GradedModule.Frac (D.shift (t + 1)) S) : GradedModule.Frac (D.shift t) S where
  denExp := x.denExp + Pi.single (M := fun _ : Fin (n + 1) => ℕ) i 1
  hden j hj := by
    rw [Pi.add_apply, x.hden j hj, Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) => ℕ)
      (show j ≠ i from fun h => hj (h.symm ▸ hi)), add_zero]
  num := x.num
  hnum := by
    change x.num ∈ D.grade ((∑ j, (((x.denExp + Pi.single (M := fun _ : Fin (n + 1) => ℕ) i 1) j : ℕ) : ℤ)) + t)
    rw [denominator_degree_add_one]
    have hx := x.hnum
    change x.num ∈ D.grade ((∑ j, (x.denExp j : ℤ)) + (t + 1)) at hx
    convert hx using 1 <;> congr 1 <;> omega

/-- Checked: coordinate multiplication between adjacent twists is injective on
any chart intersection containing that coordinate, even for modules with torsion.
Source: Hartshorne II.5, invertibility of inverted coordinates. -/
theorem coordinateTwist_sec_injective {n : ℕ} (D : GradedModule ℂ n) (t : ℤ)
    {S : Finset (Fin (n + 1))} (i : Fin (n + 1)) (hi : i ∈ S) :
    Function.Injective (GradedModule.Hom.secMap (coordinateTwistHom D t i) S) := by
  rintro ⟨x⟩ ⟨y⟩ hxy
  obtain ⟨c, hc, h⟩ := (GradedModule.sec_mk_eq _ S).mp hxy
  apply (GradedModule.sec_mk_eq _ S).mpr
  refine ⟨c + Pi.single (M := fun _ : Fin (n + 1) => ℕ) i 1, ?_, ?_⟩
  · intro j hj
    rw [Pi.add_apply, hc j hj, Pi.single_eq_of_ne (M := fun _ : Fin (n + 1) => ℕ)
      (show j ≠ i from fun h => hj (h.symm ▸ hi)), add_zero]
  · change GradedModule.monMul D (c + y.denExp) (D.xMul i x.num) =
      GradedModule.monMul D (c + x.denExp) (D.xMul i y.num) at h
    rw [← monMul_single_one D i] at h
    erw [← GradedModule.monMul_add_apply, ← GradedModule.monMul_add_apply] at h
    change GradedModule.monMul D (c + Pi.single (M := fun _ : Fin (n + 1) => ℕ) i 1 + y.denExp) x.num =
      GradedModule.monMul D (c + Pi.single (M := fun _ : Fin (n + 1) => ℕ) i 1 + x.denExp) y.num
    rwa [add_right_comm c (Pi.single (M := fun _ : Fin (n + 1) => ℕ) i 1) y.denExp,
      add_right_comm c (Pi.single (M := fun _ : Fin (n + 1) => ℕ) i 1) x.denExp]

/-- Checked: coordinate multiplication between adjacent twists is surjective on
any chart intersection containing that coordinate; append that coordinate to the
representative's denominator to obtain a preimage.
Source: Hartshorne II.5, standard coordinate trivializations. -/
theorem coordinateTwist_sec_surjective {n : ℕ} (D : GradedModule ℂ n) (t : ℤ)
    {S : Finset (Fin (n + 1))} (i : Fin (n + 1)) (hi : i ∈ S) :
    Function.Surjective (GradedModule.Hom.secMap (coordinateTwistHom D t i) S) := by
  rintro ⟨x⟩
  refine ⟨GradedModule.sec.mk _ S (adjacentCoordinateDenominator D t i hi x), ?_⟩
  apply (GradedModule.sec_mk_eq _ S).mpr
  refine ⟨0, fun _ _ => rfl, ?_⟩
  change GradedModule.monMul D (0 + x.denExp) (D.xMul i x.num) =
    GradedModule.monMul D (0 + (x.denExp + Pi.single (M := fun _ : Fin (n + 1) => ℕ) i 1)) x.num
  rw [zero_add, zero_add, ← monMul_single_one D i]
  exact (GradedModule.monMul_add_apply D x.denExp (Pi.single (M := fun _ : Fin (n + 1) => ℕ) i 1) x.num).symm

/-- The actual linear coordinate trivialization between arbitrary adjacent twists.
Source: Hartshorne II.5, O(t+1) trivialized relative to O(t) on a coordinate chart. -/
def adjacentCoordinateEquiv {n : ℕ} (D : GradedModule ℂ n) (t : ℤ)
    {S : Finset (Fin (n + 1))} (i : Fin (n + 1)) (hi : i ∈ S) :
    GradedModule.sec (D.shift t) S ≃ₗ[ℂ] GradedModule.sec (D.shift (t + 1)) S :=
  LinearEquiv.ofBijective _
    ⟨coordinateTwist_sec_injective D t i hi, coordinateTwist_sec_surjective D t i hi⟩

#print axioms monMul_single_one
#print axioms denominator_degree_add_one
#print axioms adjacentCoordinateDenominator
#print axioms coordinateTwist_sec_injective
#print axioms coordinateTwist_sec_surjective
#print axioms adjacentCoordinateEquiv

end HodgeLean.Foundations.Library.Hilbert

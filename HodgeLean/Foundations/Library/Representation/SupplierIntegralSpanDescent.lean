module

public import HodgeLean.Papers.PapersSupplyDefs

/-! Coordinate retractions for descent of coefficient rings in integer lattices. -/
@[expose] public section
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

variable {ι R A M : Type*} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] {b : ι → M}

/-- Apply a scalar-ring retraction to the coordinates in a linearly independent family.
Source: Serre, Linear Representations of Finite Groups, §10.3, coefficient descent. -/
def supplierCoordinateRetraction (hb : LinearIndependent A b) (t : A →ₗ[R] R) :
    Submodule.span A (Set.range b) →ₗ[R] M :=
  (Finsupp.linearCombination R b).comp
    ((Finsupp.mapRange.linearMap t).comp (hb.repr.restrictScalars R))

/-- On a scalar multiple of a vector in the original lattice, coordinate retraction applies
 the coefficient map only to the scalar.
Source: Serre, Linear Representations of Finite Groups, §10.3, coefficient descent. -/
theorem supplier_coordinateRetraction_smul (hb : LinearIndependent A b) (t : A →ₗ[R] R)
    (a : A) (v : M) (hv : v ∈ Submodule.span R (Set.range b)) :
    supplierCoordinateRetraction hb t
      ⟨a • v, (Submodule.span A (Set.range b)).smul_mem a
        (Submodule.span_subset_span R A (Set.range b) hv)⟩ = t a • v := by
  classical
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    have he : hb.repr ⟨a • b i, (Submodule.span A (Set.range b)).smul_mem a
        (Submodule.subset_span ⟨i, rfl⟩)⟩ = Finsupp.single i a := by
      apply hb.repr_eq
      exact Finsupp.linearCombination_single A (v := b) a i
    change Finsupp.linearCombination R b
      ((hb.repr ⟨a • b i, _⟩).mapRange t (map_zero t)) = _
    rw [he]
    simp only [Finsupp.mapRange_single, Finsupp.linearCombination_single]
  | zero =>
    change supplierCoordinateRetraction hb t ⟨a • (0 : M), _⟩ = _
    simp only [smul_zero]
    change supplierCoordinateRetraction hb t 0 = 0
    exact map_zero _

  | add x y hx hy ihx ihy =>
    let N := Submodule.span A (Set.range b)
    have hxA : x ∈ N := Submodule.span_subset_span R A (Set.range b) hx
    have hyA : y ∈ N := Submodule.span_subset_span R A (Set.range b) hy
    have he : (⟨a • (x + y), N.smul_mem a (N.add_mem hxA hyA)⟩ : N) =
        (⟨a • x, N.smul_mem a hxA⟩ : N) + ⟨a • y, N.smul_mem a hyA⟩ :=
      Subtype.ext (smul_add a x y)
    rw [he, map_add, ihx, ihy, smul_add]
  | smul r x hx ih =>
    let N := Submodule.span A (Set.range b)
    have hxA : x ∈ N := Submodule.span_subset_span R A (Set.range b) hx
    have hrxA : r • x ∈ N := Submodule.span_subset_span R A (Set.range b)
      ((Submodule.span R (Set.range b)).smul_mem r hx)
    have he : (⟨a • (r • x), N.smul_mem a hrxA⟩ : N) =
        r • (⟨a • x, N.smul_mem a hxA⟩ : N) :=
      Subtype.ext (smul_comm a r x)
    rw [he, map_smul, ih, smul_comm]

/-- Enlarging coefficients adds no lattice vector when the coefficient ring retracts to
 the original scalar ring and the generating family stays linearly independent.
Source: Serre, Linear Representations of Finite Groups, §10.3, coefficient descent. -/
theorem supplier_integral_span_descent (hb : LinearIndependent A b) (t : A →ₗ[R] R)
    (ht : t 1 = 1) (V : Submodule R M) (hV : V ≤ Submodule.span R (Set.range b))
    (f : M) (hf : f ∈ Submodule.span R (Set.range b))
    (hfA : f ∈ Submodule.span A (V : Set M)) : f ∈ V := by
  let N := Submodule.span A (Set.range b)
  have hN : Submodule.span A (V : Set M) ≤ N := by
    apply Submodule.span_le.mpr
    intro v hv
    exact Submodule.span_subset_span R A (Set.range b) (hV hv)
  have hmem : ∀ x (hx : x ∈ Submodule.span A (V : Set M)), ∀ a : A,
      supplierCoordinateRetraction hb t ⟨a • x, N.smul_mem a (hN hx)⟩ ∈ V := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro a
      rw [supplier_coordinateRetraction_smul hb t a x (hV hx)]
      exact V.smul_mem _ hx
    | zero =>
      intro a
      simp only [smul_zero]
      change supplierCoordinateRetraction hb t 0 ∈ V
      rw [map_zero]
      exact V.zero_mem
    | add x y hx hy ihx ihy =>
      intro a
      have he : (⟨a • (x + y), N.smul_mem a (hN (Submodule.add_mem _ hx hy))⟩ : N) =
          (⟨a • x, N.smul_mem a (hN hx)⟩ : N) + ⟨a • y, N.smul_mem a (hN hy)⟩ :=
        Subtype.ext (smul_add a x y)
      rw [he, map_add]
      exact V.add_mem (ihx a) (ihy a)
    | smul r x hx ih =>
      intro a
      have he : (⟨a • (r • x), N.smul_mem a (hN (Submodule.smul_mem _ r hx))⟩ : N) =
          (⟨(a * r) • x, N.smul_mem (a * r) (hN hx)⟩ : N) :=
        Subtype.ext (smul_smul a r x)
      rw [he]
      exact ih (a * r)
  have hp : supplierCoordinateRetraction hb t ⟨f, hN hfA⟩ = f := by
    simpa only [one_smul, ht] using supplier_coordinateRetraction_smul hb t 1 f hf
  have hm := hmem f hfA 1
  simpa only [one_smul, hp] using hm

end HodgeLean.Foundations.Program.G34Native

module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryUntwistedEigenSplitProofs

/-! Implications from a flat Hodge endomorphism to stability of the simultaneous
untwist and from a split quadratic relation to the two eigensummands of a stable
plane. The marked application uses the reference operator and both fixed graph
charts. -/

@[expose] public section

noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Untwisting retains stability of the Hodge step under a flat rational operator.
Source: Griffiths, Periods of Integrals III, Publ. Math. IHÉS 38 (1970), §1;
Schmid, Invent. Math. 22 (1973), §4, equations (4.9)–(4.12). -/
theorem boundary_untwisted_stable_of_flat {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (p : ℤ) (z₀ z : Fin n → ℍ)
    (hF : ∀ x ∈ V.F p (boundary_cover n z),
      (J (boundary_cover n z)).baseChange ℂ x ∈ V.F p (boundary_cover n z)) :
    ∀ x ∈ boundary_untwisted V z₀ z p,
      (J (boundary_cover n z₀)).baseChange ℂ x ∈ boundary_untwisted V z₀ z p :=
  boundary_untwisted_stable_of_flat_aux V J hJ p z₀ z hF

example {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (J : ∀ b, Module.End ℚ (V.L.fiber b))
    (hJ : ∀ {b d} (γ : Path.Homotopic.Quotient b d) (x : V.L.fiber b),
      V.L.transport γ (J b x) = J d (V.L.transport γ x))
    (p : ℤ) (z₀ z : Fin n → ℍ)
    (hF : ∀ x ∈ V.F p (boundary_cover n z),
      (J (boundary_cover n z)).baseChange ℂ x ∈ V.F p (boundary_cover n z)) :
    ∀ x ∈ boundary_untwisted V z₀ z p,
      (J (boundary_cover n z₀)).baseChange ℂ x ∈ boundary_untwisted V z₀ z p :=
  boundary_untwisted_stable_of_flat V J hJ p z₀ z hF

/-- Split a stable subspace using the two distinct roots of the operator's quadratic.
Source: Axler, Linear Algebra Done Right, 4th ed., §5D, diagonalizability
via a minimal polynomial with distinct roots. -/
theorem submodule_eq_sup_inf_eigenspaces_of_quadratic {K M : Type*}
    [Field K] [AddCommGroup M] [Module K M]
    (A : Module.End K M) (a b : K) (hab : a ≠ b)
    (P : Submodule K M) (hP : ∀ x ∈ P, A x ∈ P)
    (hquad : ∀ x ∈ P, A (A x - b • x) = a • (A x - b • x)) :
    P = (P ⊓ A.eigenspace a) ⊔ (P ⊓ A.eigenspace b) :=
  submodule_eq_sup_inf_eigenspaces_of_quadratic_aux A a b hab P hP hquad

example {K M : Type*}
    [Field K] [AddCommGroup M] [Module K M]
    (A : Module.End K M) (a b : K) (hab : a ≠ b)
    (P : Submodule K M) (hP : ∀ x ∈ P, A x ∈ P)
    (hquad : ∀ x ∈ P, A (A x - b • x) = a • (A x - b • x)) :
    P = (P ⊓ A.eigenspace a) ⊔ (P ⊓ A.eigenspace b) :=
  submodule_eq_sup_inf_eigenspaces_of_quadratic A a b hab P hP hquad

end HodgeLean.Foundations.Program

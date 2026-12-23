module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryMonodromyLatticeProofs

/-! # Invariant integral lattices for Schmid's `Λ` / `hΛ`

G34 degeneration unit U2. The Schmid chain (`schmid_polydisc_extension_aux`,
`boundary_common_extension_aux`) takes an integral lattice `Λ` in the reference fibre with
`hΛ : ∀ j, e1_IsIntegralLattice (boundary_monodromy V z₀ j) Λ`. U2a supplies `hΛ` from any flat,
finitely generated, spanning lattice family (for example the `lattice` fields of
`MarkedDiagonalIntegralData`). U2b supplies `Λ` and `hΛ` for the cohomology variation
`b2b_vhs H F Q h` of a polarized torus family: the integer-valued characters of `H`, pinned by
membership. -/

@[expose] public section

noncomputable section
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program

/-- A flat, finitely generated, spanning family of integral lattices in the fibres of a variation over
the punctured polydisc is preserved by every coordinate monodromy at every reference point. Source:
Schmid, Variation of Hodge Structure: The Singularities of the Period Mapping, Invent. Math. 22 (1973),
§4, the integral structure used before (4.12) (citation not checked against the text); Deligne,
Équations différentielles à points singuliers réguliers, LNM 163 (1970), I.1, local systems of
ℤ-modules (citation not checked against the text). -/
theorem boundary_monodromy_integralLattice_of_flat {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (Λ : ∀ b, Submodule ℤ (V.L.fiber b))
    (hfg : ∀ b, (Λ b).FG)
    (hspan : ∀ b, Submodule.span ℚ (Λ b : Set (V.L.fiber b)) = ⊤)
    (hflat : ∀ b b' (path : Path.Homotopic.Quotient b b') x,
      x ∈ Λ b → V.L.transport path x ∈ Λ b')
    (z₀ : Fin n → ℍ) (j : Fin n) :
    e1_IsIntegralLattice (boundary_monodromy V z₀ j).toLinearMap (Λ (boundary_cover n z₀)) :=
  boundary_monodromy_integralLattice_of_flat_aux V Λ hfg hspan hflat z₀ j

example {n : ℕ} (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (Λ : ∀ b, Submodule ℤ (V.L.fiber b)) (hfg : ∀ b, (Λ b).FG)
    (hspan : ∀ b, Submodule.span ℚ (Λ b : Set (V.L.fiber b)) = ⊤)
    (hflat : ∀ b b' (path : Path.Homotopic.Quotient b b') x,
      x ∈ Λ b → V.L.transport path x ∈ Λ b')
    (z₀ : Fin n → ℍ) (j : Fin n) :
    e1_IsIntegralLattice (boundary_monodromy V z₀ j).toLinearMap (Λ (boundary_cover n z₀)) :=
  boundary_monodromy_integralLattice_of_flat V Λ hfg hspan hflat z₀ j

/-- The integer-valued characters of the lattice local system form an integral lattice in the reference
fibre of the cohomology variation `b2b_vhs`, preserved by every coordinate monodromy. This is the lattice
that `b2b_vhs` rationalizes; it is pinned by the membership criterion, not chosen. Source:
Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.1 (the lattice and its dual) and §1.3
(citation not checked against the text); Deligne, LNM 163 (1970), I.1, dual local systems (citation not
checked against the text); via `torus_integralCharacters_flat`. -/
theorem boundary_b2b_integralLattice {n : ℕ}
    (H : b2_LatticeLocalSystem (boundary_punctured n))
    (F : ∀ b, Submodule ℂ (H.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (H.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin n → ℂ) H F Q) (z₀ : Fin n → ℍ) :
    ∃ Λ : Submodule ℤ ((b2b_vhs (Fin n → ℂ) H F Q h).L.fiber (boundary_cover n z₀)),
      (∀ x : b2b_dual (H.fiber (boundary_cover n z₀)),
        x ∈ Λ ↔ ∀ l : H.fiber (boundary_cover n z₀), ∃ m : ℤ, x l = (m : ℚ)) ∧
      ∀ j, e1_IsIntegralLattice
        (boundary_monodromy (b2b_vhs (Fin n → ℂ) H F Q h) z₀ j).toLinearMap Λ :=
  boundary_b2b_integralLattice_aux H F Q h z₀

example {n : ℕ} (H : b2_LatticeLocalSystem (boundary_punctured n))
    (F : ∀ b, Submodule ℂ (H.cFiber b)) (Q : ∀ b, LinearMap.BilinForm ℤ (H.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin n → ℂ) H F Q) (z₀ : Fin n → ℍ) :
    ∃ Λ : Submodule ℤ ((b2b_vhs (Fin n → ℂ) H F Q h).L.fiber (boundary_cover n z₀)),
      (∀ x : b2b_dual (H.fiber (boundary_cover n z₀)),
        x ∈ Λ ↔ ∀ l : H.fiber (boundary_cover n z₀), ∃ m : ℤ, x l = (m : ℚ)) ∧
      ∀ j, e1_IsIntegralLattice
        (boundary_monodromy (b2b_vhs (Fin n → ℂ) H F Q h) z₀ j).toLinearMap Λ :=
  boundary_b2b_integralLattice H F Q h z₀

#print axioms boundary_monodromy_integralLattice_of_flat
#print axioms boundary_b2b_integralLattice

end HodgeLean.Foundations.Program

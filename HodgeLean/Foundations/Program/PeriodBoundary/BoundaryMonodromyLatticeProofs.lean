module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPolydiscGeometry
public import HodgeLean.Foundations.Program.MonodromyLinearDefs
public import HodgeLean.Foundations.Program.RelativeTorusVHS
public import HodgeLean.Foundations.Program.TorusCohomologyDescent

/-! # Invariant integral lattices for Schmid's `Λ` / `hΛ`: bodies

Bodies of G34 degeneration unit U2. U2a projects a flat lattice family to the
coordinate-monodromy invariance that the Schmid chain takes as `hΛ`. U2b
produces the integer-valued characters of a lattice local system as such a
lattice in the reference fibre of `b2b_vhs`. -/

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped UpperHalfPlane CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program

/-- Body of `boundary_monodromy_integralLattice_of_flat`: the coordinate
monodromy is a transport of `V.L`, so a flat lattice family is preserved.
Source: Schmid, Variation of Hodge Structure: The Singularities of the Period
Mapping, Invent. Math. 22 (1973), §4, the integral structure used before
(4.12) (citation not checked against the text). -/
theorem boundary_monodromy_integralLattice_of_flat_aux {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n))
    (Λ : ∀ b, Submodule ℤ (V.L.fiber b))
    (hfg : ∀ b, (Λ b).FG)
    (hspan : ∀ b, Submodule.span ℚ (Λ b : Set (V.L.fiber b)) = ⊤)
    (hflat : ∀ b b' (path : Path.Homotopic.Quotient b b') x,
      x ∈ Λ b → V.L.transport path x ∈ Λ b')
    (z₀ : Fin n → ℍ) (j : Fin n) :
    e1_IsIntegralLattice (boundary_monodromy V z₀ j).toLinearMap (Λ (boundary_cover n z₀)) where
  fg := hfg _
  span_eq := hspan _
  mapsTo x hx := hflat _ _ (Path.Homotopic.Quotient.mk (boundary_loop z₀ j)) x hx

/-- Body of `boundary_b2b_integralLattice`: the integral-character lattice of
`torus_integralCharacters_flat` (with an empty family of comparison points),
taken at the reference fibre.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed. (2004), §1.1
(citation not checked against the text); `torus_integralCharacters_flat`. -/
theorem boundary_b2b_integralLattice_aux {n : ℕ}
    (H : b2_LatticeLocalSystem (boundary_punctured n))
    (F : ∀ b, Submodule ℂ (H.cFiber b))
    (Q : ∀ b, LinearMap.BilinForm ℤ (H.fiber b))
    (h : b2_IsPolarizedTorusFamily (Fin n → ℂ) H F Q) (z₀ : Fin n → ℍ) :
    ∃ Λ : Submodule ℤ ((b2b_vhs (Fin n → ℂ) H F Q h).L.fiber (boundary_cover n z₀)),
      (∀ x : b2b_dual (H.fiber (boundary_cover n z₀)),
        x ∈ Λ ↔ ∀ l : H.fiber (boundary_cover n z₀), ∃ m : ℤ, x l = (m : ℚ)) ∧
      ∀ j, e1_IsIntegralLattice
        (boundary_monodromy (b2b_vhs (Fin n → ℂ) H F Q h) z₀ j).toLinearMap Λ := by
  let X : Empty → Over (Spec ↧ℂ) := fun p ↦ nomatch p
  letI : ∀ p, GrpObj (X p) := fun p ↦ nomatch p
  letI : ∀ p, IsIntegral (X p).left := fun p ↦ nomatch p
  letI : ∀ p, Smooth (X p).hom := fun p ↦ nomatch p
  letI : ∀ p, IsProjective (X p).hom := fun p ↦ nomatch p
  obtain ⟨_, Λ, _, hfg, hspan, hflat, hint, _⟩ :=
    torus_integralCharacters_flat H (C := Empty) (fun p ↦ nomatch p) X (fun p ↦ nomatch p)
  exact ⟨Λ (boundary_cover n z₀), hint _,
    boundary_monodromy_integralLattice_of_flat_aux (b2b_vhs (Fin n → ℂ) H F Q h)
      Λ hfg hspan hflat z₀⟩

end HodgeLean.Foundations.Program

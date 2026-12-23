module

public import HodgeLean.Foundations.Program.G34Native.CurvePeriodContinuationDefs
public import HodgeLean.Foundations.Program.RelativeTorusVHSDefs
public import HodgeLean.Foundations.Library.Topology.H1DualMark

@[expose] public section

/-! # The rational cohomology continuation of a family of compact covers (Leray chain S, unit L2)

For the data `D, P, move, hid, hcomp` of `curvePeriodContinuation`, `cohomologyContinuation` is the
local system `b ↦ H¹((D b).C; ℚ)` (singular cohomology) with transport along `γ : b ⇝ c` the
pullback `cohomologyMap ℚ 1 (move γ).symm`. Its functor laws follow from `hid` and `hcomp` (stated
on integral `H₁`) through the dual-homology mark `h1DualMark` of unit L1, which determines a class
of `H¹` from its values on `H₁(·; ℤ)`. Its fibres are finite over `ℚ` because the mark identifies
them with `Hom_ℤ(H₁, ℚ)` and `P b` identifies `H₁` with the finite free period lattice.

`cohomologyContinuationDualMark b` is the fibrewise isomorphism
`α ↦ h1DualMark α ∘ₗ (P b)⁻¹` onto the fibre
`b2b_dual Λ_b` of `b2b_dualLocalSystem (curvePeriodContinuation D P move hid hcomp)`.
-/

noncomputable section
open CategoryTheory AlgebraicTopology.Singular
open HodgeLean.Foundations.Library.Topology

namespace HodgeLean.Foundations.Program.G34Native

namespace CohomologyContinuation

/-- The integral homology equivalence of the inverse of a move fixing every class fixes every
class: `(move refl)⁻¹_* = id` on `H₁(·; ℤ)` when `(move refl)_* = id`.
Source: `b6m_H1Equiv_symm_aux` (the inverse homeomorphism induces the inverse equivalence). -/
theorem symm_apply_of_apply {C : Type} [TopologicalSpace C] (e : C ≃ₜ C)
    (h : ∀ z : b6m_H1 C, b6m_H1Equiv e z = z) (z : b6m_H1 C) :
    b6m_H1Equiv e.symm z = z :=
  (LinearEquiv.symm_apply_eq (b6m_H1Equiv e)).mpr (h z).symm

example {C : Type} [TopologicalSpace C] (z : b6m_H1 C) :
    b6m_H1Equiv (Homeomorph.refl C).symm z = z :=
  symm_apply_of_apply (Homeomorph.refl C) (fun _ ↦ by rw [b6m_H1Equiv_refl_aux]; rfl) z

/-- Inverses of composable moves compose in the opposite order on integral `H₁`.
Source: `b6m_H1Equiv_symm_aux`; `LinearEquiv.symm_apply_eq`. -/
theorem symm_apply_of_comp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (e : A ≃ₜ B) (f : B ≃ₜ C) (g : A ≃ₜ C)
    (h : ∀ z : b6m_H1 A, b6m_H1Equiv g z = b6m_H1Equiv f (b6m_H1Equiv e z)) (z : b6m_H1 C) :
    b6m_H1Equiv g.symm z = b6m_H1Equiv e.symm (b6m_H1Equiv f.symm z) := by
  refine (LinearEquiv.symm_apply_eq (b6m_H1Equiv g)).mpr ?_
  refine Eq.trans ?_ (h _).symm
  change z = b6m_H1Equiv f (b6m_H1Equiv e ((b6m_H1Equiv e).symm ((b6m_H1Equiv f).symm z)))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

example {A : Type} [TopologicalSpace A] (z : b6m_H1 A) :
    b6m_H1Equiv (Homeomorph.refl A).symm z =
      b6m_H1Equiv (Homeomorph.refl A).symm (b6m_H1Equiv (Homeomorph.refl A).symm z) :=
  symm_apply_of_comp (Homeomorph.refl A) (Homeomorph.refl A) (Homeomorph.refl A)
    (fun _ ↦ by rw [b6m_H1Equiv_refl_aux]; rfl) z

/-- A class of `H¹(Y; ℚ)` pulled back along a homeomorphism whose integral `H₁`-equivalence is
the identity is unchanged.
Source: `h1DualMark_homeomorph` and injectivity of `h1DualMark`. -/
theorem pullback_eq_self {Y : TopCat.{0}} (e : Y ≃ₜ Y)
    (h : ∀ z : b6m_H1 Y, b6m_H1Equiv e z = z) (α : Cohomology ℚ Y 1) :
    cohomologyMap ℚ 1 (TopCat.ofHom ⟨e, e.continuous⟩) α = α := by
  refine (h1DualMark Y).injective ((h1DualMark_homeomorph e α).trans ?_)
  exact LinearMap.ext fun z ↦ congrArg (h1DualMark Y α) (h z)

example (Y : TopCat.{0}) (α : Cohomology ℚ Y 1) :
    cohomologyMap ℚ 1 (TopCat.ofHom ⟨Homeomorph.refl Y, (Homeomorph.refl Y).continuous⟩) α = α :=
  pullback_eq_self (Homeomorph.refl Y) (fun _ ↦ by rw [b6m_H1Equiv_refl_aux]; rfl) α

/-- Pullback along a homeomorphism `g` whose integral `H₁`-equivalence is the composite of those
of `e` and `f` is the composite of the two pullbacks.
Source: `h1DualMark_homeomorph` and injectivity of `h1DualMark`. -/
theorem pullback_comp {X Y Z : TopCat.{0}} (e : X ≃ₜ Y) (f : Y ≃ₜ Z) (g : X ≃ₜ Z)
    (h : ∀ z : b6m_H1 X, b6m_H1Equiv g z = b6m_H1Equiv f (b6m_H1Equiv e z))
    (α : Cohomology ℚ Z 1) :
    cohomologyMap ℚ 1 (TopCat.ofHom ⟨g, g.continuous⟩) α =
      cohomologyMap ℚ 1 (TopCat.ofHom ⟨e, e.continuous⟩)
        (cohomologyMap ℚ 1 (TopCat.ofHom ⟨f, f.continuous⟩) α) := by
  refine (h1DualMark X).injective ((h1DualMark_homeomorph g α).trans ?_)
  refine Eq.trans ?_ (h1DualMark_homeomorph e _).symm
  refine LinearMap.ext fun z ↦ ?_
  refine (congrArg (h1DualMark Z α) (h z)).trans ?_
  exact (LinearMap.congr_fun (h1DualMark_homeomorph f α) (b6m_H1Equiv e z)).symm

example (X : TopCat.{0}) (α : Cohomology ℚ X 1) :
    cohomologyMap ℚ 1 (TopCat.ofHom ⟨Homeomorph.refl X, (Homeomorph.refl X).continuous⟩) α =
      cohomologyMap ℚ 1 (TopCat.ofHom ⟨Homeomorph.refl X, (Homeomorph.refl X).continuous⟩)
        (cohomologyMap ℚ 1 (TopCat.ofHom ⟨Homeomorph.refl X, (Homeomorph.refl X).continuous⟩) α) :=
  pullback_comp (Homeomorph.refl X) (Homeomorph.refl X) (Homeomorph.refl X)
    (fun _ ↦ by rw [b6m_H1Equiv_refl_aux]; rfl) α

end CohomologyContinuation

/-- **The rational cohomology continuation of a family of compact covers.** For the continuation
data of `curvePeriodContinuation`, the local system with fibre `H¹((D b).C; ℚ)` (singular
cohomology) and transport along `γ : b ⇝ c` the pullback along `(move γ)⁻¹ : (D c).C → (D b).C`. The
functor laws come from `hid` and `hcomp` through `h1DualMark`; the fibres are finite through
`h1DualMark` and the finite free period lattice `P b`. Source: Voisin, *Hodge Theory and Complex
Algebraic Geometry I* (2002), §9.1–9.2, Cambridge Stud. Adv. Math. 76; (the local system `R¹f_*ℚ` of
a family, transported by the topological trivialisations), citation not checked against the text;
Deligne, *Équations différentielles à points singuliers réguliers*, LNM 163 (1970), I.1 (local
systems as groupoid representations), citation not checked against the text. -/
def cohomologyContinuation
    {B : Type*} [TopologicalSpace B] {G : Type} [Group G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z)) :
    d1_LocalSystem B where
  functor :=
    { obj b := Cohomology ℚ (TopCat.of (D b.as).C) 1
      map {b c} path := ModuleCat.ofHom
        (cohomologyMap ℚ 1 (X := TopCat.of (D c.as).C) (Y := TopCat.of (D b.as).C)
          (TopCat.ofHom ⟨(move path).symm, (move path).symm.continuous⟩))
      map_id b := by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun α ↦ ?_
        exact CohomologyContinuation.pullback_eq_self (Y := TopCat.of (D b.as).C)
          (move (Path.Homotopic.Quotient.refl b.as)).symm
          (CohomologyContinuation.symm_apply_of_apply _ (hid b.as)) α
      map_comp {b c d} p q := by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun α ↦ ?_
        exact CohomologyContinuation.pullback_comp (X := TopCat.of (D d.as).C)
          (Y := TopCat.of (D c.as).C) (Z := TopCat.of (D b.as).C)
          (move q).symm (move p).symm (move (p.trans q)).symm
          (CohomologyContinuation.symm_apply_of_comp (move p) (move q) (move (p.trans q))
            (hcomp p q)) α }
  finite b := by
    haveI := b3_periodLattice_finite (C := (D b.as).C) (Module.finrank_self ℂ)
    haveI := b3_periodLattice_free (E := ℂ) (C := (D b.as).C)
    haveI : Module.Finite ℤ (b6m_H1 (D b.as).C) := Module.Finite.equiv (P b.as).symm
    haveI : Module.Free ℤ (b6m_H1 (D b.as).C) := Module.Free.of_equiv (P b.as).symm
    exact Module.Finite.equiv (h1DualMark (TopCat.of (D b.as).C)).symm

example {B : Type*} [TopologicalSpace B] {G : Type} [Group G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    {b c : B} (γ : Path.Homotopic.Quotient b c)
    (α : (cohomologyContinuation D P move hid hcomp).fiber b) :
    (cohomologyContinuation D P move hid hcomp).transport γ α =
      cohomologyMap ℚ 1 (X := TopCat.of (D c).C) (Y := TopCat.of (D b).C)
        (TopCat.ofHom ⟨(move γ).symm, (move γ).symm.continuous⟩) α := rfl

/-- **The fibrewise dual-homology isomorphism** from the cohomology continuation to the dual of the
period continuation: `α ↦ h1DualMark α ∘ₗ (P b)⁻¹`, a class of `H¹((D b).C; ℚ)` read as a rational
functional on the period lattice through the integral homology mark `P b`. Source: Hatcher,
*Algebraic Topology* (2002), §3.1, Theorem 3.2 (universal coefficients), citation not checked
against the text; `h1DualMark` (unit L1), `LinearEquiv.congrLeft`. -/
def cohomologyContinuationDualMark
    {B : Type*} [TopologicalSpace B] {G : Type} [Group G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (b : B) :
    (cohomologyContinuation D P move hid hcomp).fiber b ≃ₗ[ℚ]
      b2b_dual ((curvePeriodContinuation D P move hid hcomp).fiber b) :=
  (h1DualMark (TopCat.of (D b).C)).trans
    (LinearEquiv.congrLeft ℚ ℚ (P b).toAddEquiv.toIntLinearEquiv)

/-- Evaluation of the fibrewise dual-homology isomorphism: the functional attached to `α` sends a
period `x` to the mark of `α` at the integral class `(P b)⁻¹ x`.
Source: definition of `cohomologyContinuationDualMark`. -/
theorem cohomologyContinuationDualMark_apply
    {B : Type*} [TopologicalSpace B] {G : Type} [Group G] {n : ℕ}
    (D : B → GaloisCurveCover G n)
    (P : ∀ b, b6m_H1 (D b).C ≃ₗ[ℤ] b3_periodLattice ℂ (D b).C)
    (move : ∀ {b c}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C)
    (hid : ∀ b (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z)
    (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (D b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z))
    (b : B) (α : (cohomologyContinuation D P move hid hcomp).fiber b)
    (x : (curvePeriodContinuation D P move hid hcomp).fiber b) :
    cohomologyContinuationDualMark D P move hid hcomp b α x =
      h1DualMark (TopCat.of (D b).C) α ((P b).symm x) := rfl

end HodgeLean.Foundations.Program.G34Native

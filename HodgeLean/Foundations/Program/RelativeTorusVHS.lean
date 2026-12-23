module

public import HodgeLean.Foundations.Program.RelativeTorusVHSProofs

@[expose] public section

/-!
# The cohomology VHS and Kodaira--Spencer map of a B2 torus family

Track B2b.  B2's torus of a lattice `Λ` with filtration `F` is `((ℂ ⊗ Λ) ⧸ F) ⧸ Λ`, so `Λ` plays
the role of `H₁(X, ℤ)`.  This specification constructs, for a B2 family over a complex manifold
`B` (a lattice local system `L`, a filtration `F`, a flat form `Q`), the weight-one cohomology
variation on the dual local system `H¹ = Hom(Λ, ℚ)`, and its Kodaira--Spencer map, and compares
both with D1 and D2.

Claimed, each as the implication from the named B2 inputs:
* fibrewise: the annihilator of a weight-one `F` gives a Hodge filtration of weight one; the
  form dual to a nondegenerate integral form satisfies `Q^∨(Q(u, ·), Q(v, ·)) = Q(u, v)`; the
  dual of a Riemann form polarizes the annihilator filtration;
* the dual local system has the contragredient transport, which is the identity for a constant
  lattice system; the dual forms of a flat family of forms are flat;
* the annihilator filtration of a holomorphic weight-one B2 filtration is a holomorphic
  subbundle of `H¹ ⊗ 𝒪_B`, and Griffiths transversality holds; so every polarized B2 family
  carries the `d1_PolarizedVHS` `b2b_vhs`;
* the kernel of the differential of D1's chart period map of `b2b_vhs` is the kernel of the
  Kodaira--Spencer map `b2b_kodairaSpencer` (the derivative of the Hodge filtration); at an
  interior point this map is independent of the simply connected set used to define it; a
  constant B2 family has Kodaira--Spencer map `0`;
* for D2b's marked family of a D2 period family: the evaluation pairing and `F¹` are D2's in the
  marked coordinates, the dual form is D2's `d2_dualForm`, `b2b_vhs` is isomorphic to
  `d2_toriVHS` through the marked coordinates, the two Kodaira--Spencer maps agree, and the
  elliptic family has injective Kodaira--Spencer map.

Not claimed: a family of complex manifolds whose fibrewise singular cohomology is identified
with `Hom(Λ_b, ℚ)` (the local system is the algebraic dual of B2's lattice system); the
holomorphy of B2's total space as a complex manifold beyond B2's own statements; algebraicity of
the fibres; families of higher weight.
-/

noncomputable section

open CategoryTheory Manifold
open scoped TensorProduct ContDiff Matrix

namespace HodgeLean.Foundations.Program

open HodgeBlocks

/-! ## Fibrewise cohomology -/

section Fibre

variable (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The annihilator of a weight-one filtration `F ⊆ ℂ ⊗ Λ` is a weight-one Hodge filtration of
`H¹ = Hom(Λ, ℚ)`: `F¹ ⊕ \bar F¹ = ℂ ⊗ H¹`.
Source: Birkenhake--Lange, *Complex Abelian Varieties*, 2nd ed., §1.2 and §1.4; Deligne,
*Théorie de Hodge II*, Publ. Math. IHES 40 (1971), §1.2. -/
theorem b2b_filtration_isHodge (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F) :
    d1_IsHodgeFiltration 1 (b2b_filtration Λ F) :=
  b2b_filtration_isHodge_aux Λ F hF

example : d1_IsHodgeFiltration 1 (b2b_filtration (Fin 2 → ℤ) b2_stdF) :=
  b2b_filtration_isHodge _ _ b2_std_isWeightOne

/-- For a nondegenerate integral form, the dual form inverts `u ↦ Q(u, ·)`:
`Q^∨(Q(u, ·), Q(v, ·)) = Q(u, v)`.
Source: Birkenhake--Lange, *Complex Abelian Varieties*, 2nd ed., §4.1 (the dual polarization);
Bourbaki, *Algèbre*, ch. IX, §1. -/
theorem b2b_dualForm_flat_apply (Q : LinearMap.BilinForm ℤ Λ) (hQ : Q.Nondegenerate)
    (u v : Λ) :
    b2b_dualForm Λ Q (b2b_flat Λ Q ((1 : ℚ) ⊗ₜ u)) (b2b_flat Λ Q ((1 : ℚ) ⊗ₜ v)) =
      (Q u v : ℚ) :=
  b2b_dualForm_flat_apply_aux Λ Q hQ u v

example (hQ : b2_stdForm.Nondegenerate) :
    b2b_dualForm (Fin 2 → ℤ) b2_stdForm (b2b_flat _ b2_stdForm ((1 : ℚ) ⊗ₜ Pi.single 0 1))
      (b2b_flat _ b2_stdForm ((1 : ℚ) ⊗ₜ Pi.single 1 1)) =
      (b2_stdForm (Pi.single 0 1) (Pi.single 1 1) : ℚ) :=
  b2b_dualForm_flat_apply _ _ hQ _ _

/-- The form dual to a Riemann form polarizes the annihilator filtration: the Riemann bilinear
relations for `H¹` of the torus `((ℂ ⊗ Λ) ⧸ F) ⧸ Λ`.
Source: Griffiths, *Periods of integrals on algebraic manifolds I*, Amer. J. Math. 90 (1968),
§2; Birkenhake--Lange, *Complex Abelian Varieties*, 2nd ed., §4.1--§4.2. -/
theorem b2b_dualForm_isPolarized (F : Submodule ℂ (ℂ ⊗[ℤ] Λ))
    (Q : LinearMap.BilinForm ℤ Λ) (hF : b2_IsWeightOne Λ F) (hQ : b2_IsRiemannForm Λ F Q) :
    d1_IsPolarizedFiltration 1 (b2b_dualForm Λ Q) (b2b_filtration Λ F) :=
  b2b_dualForm_isPolarized_aux Λ F Q hF hQ

example : d1_IsPolarizedFiltration 1 (b2b_dualForm (Fin 2 → ℤ) b2_stdForm)
    (b2b_filtration (Fin 2 → ℤ) b2_stdF) :=
  b2b_dualForm_isPolarized _ _ _ b2_std_isWeightOne b2_std_isRiemannForm

end Fibre

/-! ## The dual local system -/

section LocalSystem

variable {B : Type*} [TopologicalSpace B]

/-- Transport in the dual local system is contragredient: `γ_* φ = φ ∘ γ_*⁻¹`.
Source: Deligne, *Équations différentielles à points singuliers réguliers*, LNM 163, I.1;
Voisin, *Hodge Theory and Complex Algebraic Geometry I*, ch. 9. -/
theorem b2b_dualTransport_apply (L : b2_LatticeLocalSystem B) {b b' : B}
    (γ : Path.Homotopic.Quotient b b') (φ : b2b_dual (L.fiber b)) :
    (b2b_dualLocalSystem L).transport γ φ =
      φ ∘ₗ (L.transport γ).symm.toIntLinearEquiv.toLinearMap :=
  b2b_dualTransport_apply_aux L γ φ

example (L : b2_LatticeLocalSystem B) (b : B) (γ : Path.Homotopic.Quotient b b)
    (φ : b2b_dual (L.fiber b)) :
    (b2b_dualLocalSystem L).transport γ φ =
      φ ∘ₗ (L.transport γ).symm.toIntLinearEquiv.toLinearMap :=
  b2b_dualTransport_apply L γ φ

/-- The dual of a constant lattice local system has trivial transport.
Source: Voisin, *Hodge Theory I*, ch. 9 (constant local systems). -/
theorem b2b_dualTransport_const (W : Type) [AddCommGroup W] [Module.Free ℤ W]
    [Module.Finite ℤ W] {b b' : B} (γ : Path.Homotopic.Quotient b b')
    (φ : (b2b_dualLocalSystem (b2_constLocalSystem B W)).fiber b) :
    (b2b_dualLocalSystem (b2_constLocalSystem B W)).transport γ φ = φ :=
  b2b_dualTransport_const_aux W γ φ

example {b b' : B} (γ : Path.Homotopic.Quotient b b')
    (φ : (b2b_dualLocalSystem (b2_constLocalSystem B (Fin 2 → ℤ))).fiber b) :
    (b2b_dualLocalSystem (b2_constLocalSystem B (Fin 2 → ℤ))).transport γ φ = φ :=
  b2b_dualTransport_const _ γ φ

/-- The dual forms of a flat family of integral forms are flat for the contragredient transport.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1; Deligne, LNM 163, I.1. -/
theorem b2b_dualForm_flat (L : b2_LatticeLocalSystem B)
    (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (hQ : ∀ (b b' : B) (γ : Path.Homotopic.Quotient b b') (x y : L.fiber b),
      Q b' (L.transport γ x) (L.transport γ y) = Q b x y)
    (b b' : B) (γ : Path.Homotopic.Quotient b b') (φ ψ : (b2b_dualLocalSystem L).fiber b) :
    b2b_dualForm (L.fiber b') (Q b') ((b2b_dualLocalSystem L).transport γ φ)
      ((b2b_dualLocalSystem L).transport γ ψ) = b2b_dualForm (L.fiber b) (Q b) φ ψ :=
  b2b_dualForm_flat_aux L Q hQ b b' γ φ ψ

example {b b' : B} (γ : Path.Homotopic.Quotient b b')
    (φ ψ : (b2b_dualLocalSystem (b2_constLocalSystem B (Fin 2 → ℤ))).fiber b) :
    b2b_dualForm (Fin 2 → ℤ) b2_stdForm
        ((b2b_dualLocalSystem (b2_constLocalSystem B (Fin 2 → ℤ))).transport γ φ)
        ((b2b_dualLocalSystem (b2_constLocalSystem B (Fin 2 → ℤ))).transport γ ψ) =
      b2b_dualForm (Fin 2 → ℤ) b2_stdForm φ ψ :=
  b2b_dualForm_flat (b2_constLocalSystem B (Fin 2 → ℤ)) (fun _ ↦ b2_stdForm)
    (fun _ _ _ _ _ ↦ rfl) _ _ γ φ ψ

end LocalSystem

/-! ## The cohomology variation of a family -/

section Family

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B]

/-- The annihilator filtration of a holomorphic weight-one B2 filtration is a holomorphic
subbundle of `H¹ ⊗ 𝒪_B` in every degree.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1; Griffiths--Harris, *Principles of Algebraic
Geometry*, ch. 0, §5 (dual and annihilator bundles); Huybrechts, *Complex Geometry*, §2.2. -/
theorem b2b_filtration_holomorphic (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (hF : L.IsHolomorphicSubbundle E F)
    (hw : ∀ b, b2_IsWeightOne (L.fiber b) (F b)) (p : ℤ) :
    (b2b_dualLocalSystem L).IsHolomorphicSubbundle E
      (fun b ↦ b2b_filtration (L.fiber b) (F b) p) :=
  b2b_filtration_holomorphic_aux E L F hF hw p

example : (b2b_dualLocalSystem (b2_constLocalSystem ℂ (Fin 2 → ℤ))).IsHolomorphicSubbundle ℂ
    (fun _ ↦ b2b_filtration (Fin 2 → ℤ) b2_stdF 1) :=
  b2b_filtration_holomorphic ℂ _ _ b2_const_isPolarizedTorusFamily.holomorphic
    b2_const_isPolarizedTorusFamily.hodge 1

/-- Griffiths transversality for the annihilator filtration, which is vacuous in weight one.
Source: Griffiths, *Periods of integrals on algebraic manifolds II*, Amer. J. Math. 90 (1968),
§1; Voisin, *Hodge Theory I*, ch. 10. -/
theorem b2b_filtration_transversal (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) :
    (b2b_dualLocalSystem L).IsTransversal E (fun p b ↦ b2b_filtration (L.fiber b) (F b) p) :=
  b2b_filtration_transversal_aux E L F

example : (b2b_dualLocalSystem (b2_constLocalSystem B (Fin 2 → ℤ))).IsTransversal E
    (fun p _ ↦ b2b_filtration (Fin 2 → ℤ) b2_stdF p) :=
  b2b_filtration_transversal E _ (b2_constF B (Fin 2 → ℤ) b2_stdF)

/-- **The cohomology VHS of a polarized B2 family**: the dual local system `Hom(Λ, ℚ)`, weight
one, `F¹` the annihilator of B2's filtration, and the forms dual to B2's Riemann forms.
Source: Griffiths, Publ. Math. IHES 38 (1970), §§1--3; Deligne, *Théorie de Hodge II*, §4.4;
Birkenhake--Lange, *Complex Abelian Varieties*, 2nd ed., §1.4 and §4.2. -/
def b2b_vhs [IsManifold 𝓘(ℂ, E) ω B] (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (h : b2_IsPolarizedTorusFamily E L F Q) : d1_PolarizedVHS E B :=
  b2b_mkVHS E L F Q (b2b_filtration_holomorphic E L F h.holomorphic h.hodge)
    (b2b_filtration_transversal E L F) (b2b_dualForm_flat L Q h.flat)
    (fun b ↦ b2b_dualForm_isPolarized (L.fiber b) (F b) (Q b) (h.hodge b) (h.polarized b))

example [IsManifold 𝓘(ℂ, E) ω B] (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (h : b2_IsPolarizedTorusFamily E L F Q) (b : B) :
    (b2b_vhs E L F Q h).F 1 b = b2b_hodgeOne (L.fiber b) (F b) := by
  simp only [b2b_vhs, b2b_mkVHS, b2b_filtration, b2b_weightOne]
  exact rfl

example : (b2b_vhs ℂ (b2_constLocalSystem ℂ (Fin 2 → ℤ)) (fun _ ↦ b2_stdF)
    (fun _ ↦ b2_stdForm) b2_const_isPolarizedTorusFamily).weight = 1 := rfl

/-- The kernel of the differential of D1's chart period map of `b2b_vhs` is the kernel of the
Kodaira--Spencer map, at every point of the chart domain.
Source: Griffiths, Amer. J. Math. 90 (1968), §1 and Proposition 1.20; Voisin, *Hodge Theory I*,
Theorem 10.21; Carlson--Müller-Stach--Peters, *Period Mappings and Period Domains*, ch. 4. -/
theorem b2b_periodDerivative [IsManifold 𝓘(ℂ, E) ω B] (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (h : b2_IsPolarizedTorusFamily E L F Q)
    (U : Set B) (hU : IsSimplyConnected U) (b₀ b : U)
    (hb : (b : B) ∈ d1_chartDomain (b2b_vhs E L F Q h) U hU b₀ 1 1) :
    LinearMap.ker (show E →L[ℂ] (Fin 1 →
        Fin (Module.finrank ℂ ((b2b_vhs E L F Q h).L.cFiber b₀)) →
        Fin (Module.finrank ℂ ((b2b_vhs E L F Q h).L.cFiber b₀)) → ℂ) from
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin 1 →
        Fin (Module.finrank ℂ ((b2b_vhs E L F Q h).L.cFiber b₀)) →
        Fin (Module.finrank ℂ ((b2b_vhs E L F Q h).L.cFiber b₀)) → ℂ)
        (d1_chartPeriod (b2b_vhs E L F Q h) U hU b₀ 1 1) b).toLinearMap =
      LinearMap.ker (b2b_kodairaSpencer E L F U hU b) :=
  b2b_periodDerivative_aux E L F Q _ _ _ _ U hU b₀ b hb

example [IsManifold 𝓘(ℂ, E) ω B] (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b)) (Q : ∀ b, LinearMap.BilinForm ℤ (L.fiber b))
    (h : b2_IsPolarizedTorusFamily E L F Q) (U : Set B) (hU : IsSimplyConnected U) (b₀ b : U)
    (hb : (b : B) ∈ d1_chartDomain (b2b_vhs E L F Q h) U hU b₀ 1 1)
    (v : E) (hv : b2b_kodairaSpencer E L F U hU b v = 0) :
    v ∈ LinearMap.ker (show E →L[ℂ] (Fin 1 →
        Fin (Module.finrank ℂ ((b2b_vhs E L F Q h).L.cFiber b₀)) →
        Fin (Module.finrank ℂ ((b2b_vhs E L F Q h).L.cFiber b₀)) → ℂ) from
      mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Fin 1 →
        Fin (Module.finrank ℂ ((b2b_vhs E L F Q h).L.cFiber b₀)) →
        Fin (Module.finrank ℂ ((b2b_vhs E L F Q h).L.cFiber b₀)) → ℂ)
        (d1_chartPeriod (b2b_vhs E L F Q h) U hU b₀ 1 1) b).toLinearMap := by
  rw [b2b_periodDerivative E L F Q h U hU b₀ b hb]
  exact hv

/-- At a common interior point, the Kodaira--Spencer map is independent of the simply connected
set used for flat coordinates.
Source: Griffiths, Amer. J. Math. 90 (1968), §1 and Proposition 1.20; Voisin, *Hodge Theory I*,
Theorem 10.21. -/
theorem b2b_kodairaSpencer_independent [IsManifold 𝓘(ℂ, E) ω B]
    (L : b2_LatticeLocalSystem B) (F : ∀ b, Submodule ℂ (L.cFiber b))
    (U U' : Set B) (hU : IsSimplyConnected U) (hU' : IsSimplyConnected U') (b : B)
    (hb : b ∈ interior U) (hb' : b ∈ interior U') :
    b2b_kodairaSpencer E L F U hU ⟨b, interior_subset hb⟩ =
      b2b_kodairaSpencer E L F U' hU' ⟨b, interior_subset hb'⟩ :=
  b2b_kodairaSpencer_independent_aux E L F U U' hU hU' b hb hb'

example [IsManifold 𝓘(ℂ, E) ω B] (L : b2_LatticeLocalSystem B)
    (F : ∀ b, Submodule ℂ (L.cFiber b))
    (U U' : Set B) (hU : IsSimplyConnected U) (hU' : IsSimplyConnected U') (b : B)
    (hb : b ∈ interior U) (hb' : b ∈ interior U') :
    b2b_kodairaSpencer E L F U hU ⟨b, interior_subset hb⟩ =
      b2b_kodairaSpencer E L F U' hU' ⟨b, interior_subset hb'⟩ :=
  b2b_kodairaSpencer_independent E L F U U' hU hU' b hb hb'

/-- A constant B2 family has zero Kodaira--Spencer map.
Source: Kodaira, *Complex Manifolds and Deformation of Complex Structures*, §4.1; Griffiths,
Amer. J. Math. 90 (1968), §1. -/
theorem b2b_kodairaSpencer_const (W : Type) [AddCommGroup W] [Module.Free ℤ W]
    [Module.Finite ℤ W] (F₀ : Submodule ℂ (ℂ ⊗[ℤ] W)) (U : Set B) (hU : IsSimplyConnected U)
    (b₀ : U) :
    b2b_kodairaSpencer E (b2_constLocalSystem B W) (b2_constF B W F₀) U hU b₀ = 0 :=
  b2b_kodairaSpencer_const_aux E W F₀ U hU b₀

example (b₀ : (Set.univ : Set E)) :
    b2b_kodairaSpencer E (b2_constLocalSystem E (Fin 2 → ℤ)) (b2_constF E (Fin 2 → ℤ) b2_stdF)
      Set.univ (d1_isSimplyConnected_univ E) b₀ = 0 :=
  b2b_kodairaSpencer_const E _ _ _ _ b₀

end Family

/-! ## The marked families of D2b -/

section Marked

variable {g : ℕ}

/-- In the marked coordinates the evaluation pairing is D2b's pairing.
Source: Hatcher, *Algebraic Topology*, §3.1; Birkenhake--Lange, §1.4. -/
theorem b2b_marked_pairing (x : ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ)) :
    b2b_pairing (Fin (2 * g) → ℤ) x =
      d2b_pairing g (LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv g) x) :=
  b2b_marked_pairing_aux x

example (x : ℂ ⊗[ℚ] b2b_dual (Fin (2 * 1) → ℤ)) :
    b2b_pairing (Fin (2 * 1) → ℤ) x =
      d2b_pairing 1 (LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv 1) x) :=
  b2b_marked_pairing x

/-- In the marked coordinates the annihilator line of D2b's homology filtration is D2's `F¹`.
Source: Birkenhake--Lange, *Complex Abelian Varieties*, 2nd ed., §1.4. -/
theorem b2b_marked_hodgeOne (P : Fin g → Fin (2 * g) → ℂ) :
    (b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF P)).map
      (LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv g)).toLinearMap = d2_hodgeOne P :=
  b2b_marked_hodgeOne_aux P

example : (b2b_hodgeOne (Fin (2 * 1) → ℤ) (d2b_homologyF (d2_ellipticPeriod Complex.I))).map
    (LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv 1)).toLinearMap = ℂ ∙ d1_hodgeVector := by
  rw [b2b_marked_hodgeOne, d2_hodgeOne_gauss]

/-- In the marked coordinates the dual of the integral matrix `A` is D2's `d2_dualForm A`.
Source: Birkenhake--Lange, §4.1; Griffiths--Harris, *Principles of Algebraic Geometry*, ch. 2,
§6. -/
theorem b2b_marked_dualForm (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (φ ψ : b2b_dual (Fin (2 * g) → ℤ)) :
    b2b_dualForm (Fin (2 * g) → ℤ) (Matrix.toLinearMap₂' ℤ A) φ ψ =
      d2_dualForm A (b2b_markedEquiv g φ) (b2b_markedEquiv g ψ) :=
  b2b_marked_dualForm_aux A φ ψ

example (φ ψ : b2b_dual (Fin (2 * 1) → ℤ)) :
    b2b_dualForm (Fin (2 * 1) → ℤ) (Matrix.toLinearMap₂' ℤ d2_stdRiemann) φ ψ =
      d1_sympForm (b2b_markedEquiv 1 φ) (b2b_markedEquiv 1 ψ) := by
  rw [b2b_marked_dualForm, d2_dualForm_stdRiemann]

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace B] [ChartedSpace E B]

/-- **D2's variation is the cohomology VHS of D2b's B2 family**: `d2_toriVHS X A hA` and
`b2b_vhs` of the marked family are isomorphic through the marked coordinates.
Source: Griffiths, Publ. Math. IHES 38 (1970), §§1--3; Birkenhake--Lange, §1.4 and §8.1. -/
theorem b2b_d2_vhs_comparison [IsManifold 𝓘(ℂ, E) ω B]
    (X : d2_MarkedPeriodFamily E B g) (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (hA : ∀ b, d2_IsRiemannForm (X.period b) A) :
    b2b_IsVHSIso E
      (b2b_vhs E (d2b_localSystem B g) (fun b ↦ d2b_homologyF (X.period b))
        (fun _ ↦ Matrix.toLinearMap₂' ℤ A) (d2b_isPolarizedTorusFamily X A hA))
      (d2_toriVHS X A hA) (fun _ ↦ b2b_markedEquiv g) :=
  b2b_d2_vhs_comparison_aux X A hA _ _ _ _

example (hA : ∀ τ : d2_upperHalf,
    d2_IsRiemannForm (d2_ellipticPeriodFamily.period τ) d2_stdRiemann) :
    b2b_IsVHSIso ℂ
      (b2b_vhs ℂ (d2b_localSystem d2_upperHalf 1)
        (fun τ ↦ d2b_homologyF (d2_ellipticPeriodFamily.period τ))
        (fun _ ↦ Matrix.toLinearMap₂' ℤ d2_stdRiemann)
        (d2b_isPolarizedTorusFamily d2_ellipticPeriodFamily d2_stdRiemann hA))
      (d2_toriVHS d2_ellipticPeriodFamily d2_stdRiemann hA) (fun _ ↦ b2b_markedEquiv 1) :=
  b2b_d2_vhs_comparison d2_ellipticPeriodFamily d2_stdRiemann hA

/-- **The B2 and D2 Kodaira--Spencer maps agree** in the marked coordinates: if `x ∈ F¹` is the
class of the constant form `φ` and `y` represents the B2 value at `(v, x)`, then `y` represents
D2's value at `(v, φ)`.
Source: Griffiths, Amer. J. Math. 90 (1968), §1; Voisin, *Hodge Theory I*, Theorem 10.21. -/
theorem b2b_d2_kodairaSpencer_comparison [IsManifold 𝓘(ℂ, E) ω B]
    (X : d2_MarkedPeriodFamily E B g) (U : Set B) (hU : IsSimplyConnected U) (hUo : IsOpen U)
    (b : U) (v : E) (φ : Module.Dual ℂ (Fin g → ℂ))
    (x : b2b_hodgeOne (Fin (2 * g) → ℤ) (d2b_homologyF (X.period b)))
    (y : ℂ ⊗[ℚ] b2b_dual (Fin (2 * g) → ℤ))
    (hx : LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv g) x = d2_evalBilin (X.period b) φ)
    (hy : b2b_kodairaSpencer E (d2b_localSystem B g) (fun b ↦ d2b_homologyF (X.period b))
      U hU b v x = Submodule.Quotient.mk y) :
    d2_kodairaSpencer X b v φ =
      Submodule.Quotient.mk (LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv g) y) :=
  b2b_d2_kodairaSpencer_comparison_aux X U hU hUo b v φ x y hx hy

example (U : Set d2_upperHalf) (hU : IsSimplyConnected U) (hUo : IsOpen U) (τ : U)
    (φ : Module.Dual ℂ (Fin 1 → ℂ))
    (x : b2b_hodgeOne (Fin (2 * 1) → ℤ) (d2b_homologyF (d2_ellipticPeriodFamily.period τ)))
    (hx : LinearEquiv.baseChange ℚ ℂ _ _ (b2b_markedEquiv 1) x =
      d2_evalBilin (d2_ellipticPeriodFamily.period τ) φ)
    (hy : b2b_kodairaSpencer ℂ (d2b_localSystem d2_upperHalf 1)
      (fun τ ↦ d2b_homologyF (d2_ellipticPeriodFamily.period τ)) U hU τ 1 x = 0) :
    d2_kodairaSpencer d2_ellipticPeriodFamily τ 1 φ = 0 := by
  have h := b2b_d2_kodairaSpencer_comparison d2_ellipticPeriodFamily U hU hUo τ 1 φ x 0 hx hy
  rw [h, map_zero]
  rfl

/-- The elliptic B2 family over the upper half plane has injective Kodaira--Spencer map.
Source: Kodaira, *Complex Manifolds and Deformation of Complex Structures*, §4.1; Griffiths,
Amer. J. Math. 90 (1968), §1. -/
theorem b2b_kodairaSpencer_elliptic_injective (U : Set d2_upperHalf)
    (hU : IsSimplyConnected U) (hUo : IsOpen U) (τ : U) :
    Function.Injective (b2b_kodairaSpencer ℂ (d2b_localSystem d2_upperHalf 1)
      (fun τ ↦ d2b_homologyF (d2_ellipticPeriodFamily.period τ)) U hU τ) :=
  b2b_kodairaSpencer_elliptic_injective_aux U hU hUo τ

example (U : Set d2_upperHalf) (hU : IsSimplyConnected U) (hUo : IsOpen U) (τ : U) :
    b2b_kodairaSpencer ℂ (d2b_localSystem d2_upperHalf 1)
      (fun τ ↦ d2b_homologyF (d2_ellipticPeriodFamily.period τ)) U hU τ 1 ≠ 0 := by
  intro h
  have := b2b_kodairaSpencer_elliptic_injective U hU hUo τ (h.trans (map_zero _).symm)
  exact one_ne_zero this

end Marked

end HodgeLean.Foundations.Program

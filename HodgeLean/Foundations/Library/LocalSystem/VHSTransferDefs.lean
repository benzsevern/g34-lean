module

public import HodgeLean.Foundations.Program.VariationHodgeDefs

@[expose] public section

/-!
# Transfer of a polarized VHS along a flat isomorphism of local systems: definitions

Definitions for unit L4 of the Leray chain S. A flat isomorphism `Φ : L' ≅ L` of
rational local systems is a family of fibrewise `ℚ`-linear equivalences intertwining transport.
Given a polarized VHS `V` with local system `V.L` and `Φ : L' ≅ V.L`, the transferred filtration is
`F' p b := (V.F p b).comap (Φ_b ⊗ ℂ)` and the transferred form is `Q' b := (V.Q b).comp Φ_b Φ_b`.
The bundled VHS `d1_PolarizedVHS.transfer` is assembled in `VHSTransfer` from the field
statements of `VHSTransferProofs`.
-/

noncomputable section

open CategoryTheory Manifold
open scoped TensorProduct ContDiff

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type*} [TopologicalSpace B]

/-- A flat isomorphism `L' ≅ L` of rational local systems: fibrewise `ℚ`-linear equivalences
`Φ_b : L'_b ≃ L_b` with `T^L_γ ∘ Φ_b = Φ_{b'} ∘ T^{L'}_γ` for every homotopy class `γ : b ⇝ b'`
(a natural isomorphism of the groupoid representations, stated fibrewise).
Source: Deligne, *Équations différentielles à points singuliers réguliers*, LNM 163 (1970),
ch. I, §1 (morphisms of local systems as morphisms of representations of the fundamental
groupoid, citation not checked against the text). -/
structure FlatIso (L' L : d1_LocalSystem B) where
  /-- The fibrewise linear equivalences. -/
  equiv : ∀ b, L'.fiber b ≃ₗ[ℚ] L.fiber b
  /-- Compatibility with transport. -/
  flat : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L'.fiber b),
    L.transport γ (equiv b x) = equiv b' (L'.transport γ x)

/-- The identity flat isomorphism of a local system.
Source: Deligne, LNM 163 (1970), ch. I, §1 (citation not checked against the text). -/
def FlatIso.refl (L : d1_LocalSystem B) : FlatIso L L where
  equiv _ := LinearEquiv.refl ℚ _
  flat _ _ := rfl

example (B : Type*) [TopologicalSpace B] : FlatIso (d1_constLocalSystem B ℚ)
    (d1_constLocalSystem B ℚ) :=
  FlatIso.refl _

/-- The composite of two flat isomorphisms, fibrewise `Ψ_b ∘ Φ_b`. Source: Deligne, LNM 163 (1970),
ch. I, §1 (composition of morphisms of local systems, citation not checked against the text). -/
def FlatIso.trans {L'' L' L : d1_LocalSystem B} (Φ : FlatIso L'' L') (Ψ : FlatIso L' L) :
    FlatIso L'' L where
  equiv b := (Φ.equiv b).trans (Ψ.equiv b)
  flat γ x := by
    simp only [LinearEquiv.trans_apply]
    rw [Ψ.flat, Φ.flat]

example (B : Type*) [TopologicalSpace B] : FlatIso (d1_constLocalSystem B ℚ)
    (d1_constLocalSystem B ℚ) :=
  (FlatIso.refl _).trans (FlatIso.refl _)

/-- The flat isomorphism read from an equality of local systems (the identity, transported along the
equality). Source: Deligne, LNM 163 (1970), ch. I, §1 (citation not checked against the text);
`FlatIso.refl`. -/
def FlatIso.ofEq {L' L : d1_LocalSystem B} (h : L' = L) : FlatIso L' L :=
  h ▸ FlatIso.refl L'

example (B : Type*) [TopologicalSpace B] : FlatIso (d1_constLocalSystem B ℚ)
    (d1_constLocalSystem B ℚ) :=
  FlatIso.ofEq rfl

/-- The flat isomorphism read from an equality is the identity on every vector, up to the
equality of fibres.
Source: `FlatIso.ofEq` (substitution). -/
theorem FlatIso.ofEq_apply_heq {L' L : d1_LocalSystem B} (h : L' = L) (b : B)
    (x : L'.fiber b) : HEq ((FlatIso.ofEq h).equiv b x) x := by
  subst h
  rfl

example (B : Type*) [TopologicalSpace B] (b : B) (x : (d1_constLocalSystem B ℚ).fiber b) :
    HEq ((FlatIso.ofEq (rfl : d1_constLocalSystem B ℚ = _)).equiv b x) x :=
  FlatIso.ofEq_apply_heq rfl b x

/-- The complexified fibre map `Φ_b ⊗ ℂ : ℂ ⊗ L'_b ≃ ℂ ⊗ L_b` of a flat isomorphism. Source:
Deligne, LNM 163 (1970), ch. I, §2 (the flat bundle `𝓛 ⊗ 𝒪`, citation not checked against the text);
Mathlib `LinearEquiv.baseChange`. -/
def FlatIso.cEquiv {L' L : d1_LocalSystem B} (Φ : FlatIso L' L) (b : B) :
    L'.cFiber b ≃ₗ[ℂ] L.cFiber b :=
  LinearEquiv.baseChange ℚ ℂ _ _ (Φ.equiv b)

example (B : Type*) [TopologicalSpace B] (b : B) :
    (d1_constLocalSystem B ℚ).cFiber b ≃ₗ[ℂ] (d1_constLocalSystem B ℚ).cFiber b :=
  (FlatIso.refl _).cEquiv b

end d1_LocalSystem

namespace d1_PolarizedVHS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]

/-- The Hodge filtration transferred along a flat isomorphism `Φ : L' ≅ V.L`:
`F' p b = (Φ_b ⊗ ℂ)⁻¹ (V.F p b)`.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1 (transport of structure along an isomorphism
of local systems, citation not checked against the text). -/
def transferF (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B} (Φ : L'.FlatIso V.L)
    (p : ℤ) (b : B) : Submodule ℂ (L'.cFiber b) :=
  (V.F p b).comap (Φ.cEquiv b).toLinearMap

example (b : ℂ) : Submodule ℂ ((d1_constVHS ℂ).L.cFiber b) :=
  (d1_constVHS ℂ).transferF (d1_LocalSystem.FlatIso.refl _) 1 b

/-- The polarization transferred along a flat isomorphism `Φ : L' ≅ V.L`:
`Q' b x y = V.Q b (Φ_b x) (Φ_b y)`.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1 (citation not checked against the text); Mathlib
`LinearMap.BilinForm.comp`. -/
def transferQ (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B} (Φ : L'.FlatIso V.L)
    (b : B) : LinearMap.BilinForm ℚ (L'.fiber b) :=
  (V.Q b).comp (Φ.equiv b).toLinearMap (Φ.equiv b).toLinearMap

example (b : ℂ) : LinearMap.BilinForm ℚ ((d1_constVHS ℂ).L.fiber b) :=
  (d1_constVHS ℂ).transferQ (d1_LocalSystem.FlatIso.refl _) b

end d1_PolarizedVHS

end HodgeLean.Foundations.Program

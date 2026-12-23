module

public import HodgeLean.Foundations.Library.LocalSystem.VHSTransferProofs

@[expose] public section

/-!
# Transfer of a polarized VHS along a flat isomorphism (unit L4 of the Leray chain S)

Given `V : d1_PolarizedVHS E B` and a flat isomorphism `Φ : L' ≅ V.L` of rational local systems,
`V.transfer Φ` is the polarized VHS with local system `L'`, filtration
`F' p b = (Φ_b ⊗ ℂ)⁻¹ (V.F p b)` and form `Q' b = (V.Q b).comp Φ_b Φ_b`. Its four field
statements (holomorphic subbundles, Griffiths transversality through holomorphic sections and the
flat connection, flatness of the form, fibrewise polarization) are carried along `Φ`.
`transfer_L` and `transfer_transport` record that the local system is `L'` and that `Φ`
intertwines its transport with that of `V`; `transfer_refl` says transfer along the identity gives
`V` back.

Scope: general transport of structure; no G34 term. The consumer is unit G3 (`slitComparisonGeo`).
Not claimed: any statement about the period map of the transferred VHS beyond what the fields say.
-/

noncomputable section

open CategoryTheory Manifold
open scoped TensorProduct ContDiff

namespace HodgeLean.Foundations.Program

namespace d1_PolarizedVHS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]

/-- The transferred filtration consists of holomorphic subbundles of `L' ⊗ 𝒪_B`: the preimages under
`Φ ⊗ ℂ` of holomorphic frames of `V.F p` are holomorphic frames, since `Φ` commutes with flat
transport and so acts on flat coordinates by a constant linear map. Source: Griffiths, Publ. Math.
IHES 38 (1970), §1 (transport of structure, citation not checked against the text). -/
theorem transfer_holomorphic (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B}
    (Φ : L'.FlatIso V.L) (p : ℤ) :
    L'.IsHolomorphicSubbundle E (V.transferF Φ p) :=
  transfer_holomorphic_aux V Φ p

example (p : ℤ) : (d1_constVHS ℂ).L.IsHolomorphicSubbundle ℂ
    ((d1_constVHS ℂ).transferF (d1_LocalSystem.FlatIso.refl _) p) :=
  transfer_holomorphic _ _ p

/-- Griffiths transversality is carried along `Φ`: `Φ ⊗ ℂ` maps holomorphic sections of `L'` to
holomorphic sections of `V.L` and commutes with the flat connection. Source: Griffiths, Publ. Math.
IHES 38 (1970), §1 (citation not checked against the text); Voisin, *Hodge Theory and Complex
Algebraic Geometry I* (2002), ch. 10, §10.1 (citation not checked against the text). -/
theorem transfer_transversal (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B}
    (Φ : L'.FlatIso V.L) :
    L'.IsTransversal E (V.transferF Φ) :=
  transfer_transversal_aux V Φ

example : (d1_constVHS ℂ).L.IsTransversal ℂ
    ((d1_constVHS ℂ).transferF (d1_LocalSystem.FlatIso.refl _)) :=
  transfer_transversal _ _

/-- The transferred form is flat: `Q'_{b'}(T'_γ x, T'_γ y) = Q_{b'}(T_γ Φ_b x, T_γ Φ_b y) = Q'_b(x, y)`.
Source: Griffiths, Publ. Math. IHES 38 (1970), §1 (citation not checked against the text). -/
theorem transfer_flat (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B}
    (Φ : L'.FlatIso V.L) (b b' : B) (γ : Path.Homotopic.Quotient b b') (x y : L'.fiber b) :
    V.transferQ Φ b' (L'.transport γ x) (L'.transport γ y) = V.transferQ Φ b x y :=
  transfer_flat_aux V Φ b b' γ x y

example (b b' : ℂ) (γ : Path.Homotopic.Quotient b b') (x y : (d1_constVHS ℂ).L.fiber b) :
    (d1_constVHS ℂ).transferQ (d1_LocalSystem.FlatIso.refl _) b'
        ((d1_constVHS ℂ).L.transport γ x) ((d1_constVHS ℂ).L.transport γ y) =
      (d1_constVHS ℂ).transferQ (d1_LocalSystem.FlatIso.refl _) b x y :=
  transfer_flat _ _ b b' γ x y

/-- Each transferred fibre is a polarized Hodge filtration of the same weight: a polarized Hodge
structure pulled back along a rational linear isomorphism is polarized. Source: Griffiths, Amer. J.
Math. 90 (1968), §2 (citation not checked against the text); Cattani--El Zein--Griffiths--Lê, *Hodge
Theory* (2014), Chapter 3, §3.1 (citation not checked against the text). -/
theorem transfer_polarized (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B}
    (Φ : L'.FlatIso V.L) (b : B) :
    d1_IsPolarizedFiltration V.weight (V.transferQ Φ b) (fun p ↦ V.transferF Φ p b) :=
  transfer_polarized_aux V Φ b

example (b : ℂ) : d1_IsPolarizedFiltration (d1_constVHS ℂ).weight
    ((d1_constVHS ℂ).transferQ (d1_LocalSystem.FlatIso.refl _) b)
    (fun p ↦ (d1_constVHS ℂ).transferF (d1_LocalSystem.FlatIso.refl _) p b) :=
  transfer_polarized _ _ b

/-- Transfer along the identity leaves the filtration unchanged.
Source: Mathlib `LinearEquiv.baseChange` and `Submodule.comap_id`. -/
theorem transferF_refl (V : d1_PolarizedVHS E B) :
    V.transferF (d1_LocalSystem.FlatIso.refl V.L) = V.F :=
  transferF_refl_aux V

example : (d1_constVHS ℂ).transferF (d1_LocalSystem.FlatIso.refl _) = (d1_constVHS ℂ).F :=
  transferF_refl _

/-- Transfer along the identity leaves the form unchanged.
Source: Mathlib `LinearMap.BilinForm.comp_id_id`. -/
theorem transferQ_refl (V : d1_PolarizedVHS E B) :
    V.transferQ (d1_LocalSystem.FlatIso.refl V.L) = V.Q :=
  transferQ_refl_aux V

example : (d1_constVHS ℂ).transferQ (d1_LocalSystem.FlatIso.refl _) = (d1_constVHS ℂ).Q :=
  transferQ_refl _

/-- **Transfer of a polarized VHS along a flat isomorphism** `Φ : L' ≅ V.L`: local system `L'`, the
same weight, filtration `(Φ_b ⊗ ℂ)⁻¹ (V.F p b)` and form `(V.Q b).comp Φ_b Φ_b`. Source: Griffiths,
Publ. Math. IHES 38 (1970), §1 (transport of structure, citation not checked against the text). -/
def transfer (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B} (Φ : L'.FlatIso V.L) :
    d1_PolarizedVHS E B where
  L := L'
  weight := V.weight
  F := V.transferF Φ
  Q := V.transferQ Φ
  holomorphic := transfer_holomorphic V Φ
  transversal := transfer_transversal V Φ
  flat := transfer_flat V Φ
  polarized := transfer_polarized V Φ

example : d1_PolarizedVHS ℂ ℂ := (d1_constVHS ℂ).transfer (d1_LocalSystem.FlatIso.refl _)

/-- The local system of the transferred VHS is `L'`. Source: definition of `transfer` (Griffiths,
Publ. Math. IHES 38 (1970), §1, citation not checked against the text). -/
theorem transfer_L (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B} (Φ : L'.FlatIso V.L) :
    (V.transfer Φ).L = L' :=
  rfl

example : ((d1_constVHS ℂ).transfer (d1_LocalSystem.FlatIso.refl _)).L =
    (d1_constVHS ℂ).L :=
  rfl

/-- The weight, filtration and form of the transferred VHS, by definition. Source: definition of
`transfer` (Griffiths, Publ. Math. IHES 38 (1970), §1, citation not checked against the text). -/
theorem transfer_weight (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B}
    (Φ : L'.FlatIso V.L) : (V.transfer Φ).weight = V.weight :=
  rfl

/-- Membership in the transferred filtration: `x ∈ F' p b ↔ (Φ_b ⊗ ℂ) x ∈ V.F p b`.
Source: Mathlib `Submodule.mem_comap`. -/
theorem transfer_mem_F (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B}
    (Φ : L'.FlatIso V.L) (p : ℤ) (b : B) (x : L'.cFiber b) :
    x ∈ (V.transfer Φ).F p b ↔ Φ.cEquiv b x ∈ V.F p b :=
  Iff.rfl

/-- The transferred form: `Q' b x y = V.Q b (Φ_b x) (Φ_b y)`.
Source: Mathlib `LinearMap.BilinForm.comp_apply`. -/
theorem transfer_Q_apply (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B}
    (Φ : L'.FlatIso V.L) (b : B) (x y : L'.fiber b) :
    (V.transfer Φ).Q b x y = V.Q b (Φ.equiv b x) (Φ.equiv b y) :=
  rfl

/-- `Φ` intertwines the transport of the transferred VHS with the transport of `V`. Source: Deligne,
LNM 163 (1970), ch. I, §1 (morphisms of local systems, citation not checked against the text). -/
theorem transfer_transport (V : d1_PolarizedVHS E B) {L' : d1_LocalSystem B}
    (Φ : L'.FlatIso V.L) {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L'.fiber b) :
    V.L.transport γ (Φ.equiv b x) = Φ.equiv b' ((V.transfer Φ).L.transport γ x) :=
  Φ.flat γ x

example {b b' : ℂ} (γ : Path.Homotopic.Quotient b b') (x : (d1_constVHS ℂ).L.fiber b) :
    (d1_constVHS ℂ).L.transport γ x =
      ((d1_constVHS ℂ).transfer (d1_LocalSystem.FlatIso.refl _)).L.transport γ x :=
  transfer_transport (d1_constVHS ℂ) (d1_LocalSystem.FlatIso.refl _) γ x

/-- Transfer along the identity flat isomorphism gives `V` back.
Source: `transferF_refl` and `transferQ_refl` (transport of structure along the identity). -/
theorem transfer_refl (V : d1_PolarizedVHS E B) :
    V.transfer (d1_LocalSystem.FlatIso.refl V.L) = V := by
  have hF := transferF_refl V
  have hQ := transferQ_refl V
  cases V
  simp only [transfer]
  congr

example : (d1_constVHS ℂ).transfer (d1_LocalSystem.FlatIso.refl _) = d1_constVHS ℂ :=
  transfer_refl _

#print axioms transfer_holomorphic
#print axioms transfer_transversal
#print axioms transfer_flat
#print axioms transfer_polarized
#print axioms transferF_refl
#print axioms transferQ_refl
#print axioms transfer
#print axioms transfer_L
#print axioms transfer_transport
#print axioms transfer_refl

end d1_PolarizedVHS

end HodgeLean.Foundations.Program

module

public import HodgeLean.Foundations.Library.Representation.IsotypicVanishingProofs

@[expose] public section

/-!
# Isotypic vanishing of group-ring elements

Four statements about representations of a finite group, in Mathlib's `Representation`
language: Maschke's theorem as a supremum of irreducible subrepresentations (any field in which
the group order is nonzero), the transfer of a vanishing group-ring element along a nonzero
intertwining map out of an irreducible representation, Schur's lemma for a central element of a
finite-dimensional irreducible representation over an algebraically closed field, and, over `ℂ`,
the vanishing of `e * a` in every finite-dimensional representation when `e` kills every
irreducible representation that maps to neither of two given representations and `a` vanishes on
both. The last is the form in which `CurveFactorData.kills_other` (G34 native program) is used.

Not claimed: any statement about a specific group, character tables, rationality of characters, or
geometry.
-/

noncomputable section

namespace HodgeLean.Foundations.Representation.IsotypicVanishing

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Maschke: when the group order is nonzero in `k`, the irreducible subrepresentations span.
Source: Serre, Linear Representations of Finite Groups (GTM 42), §1.4, Theorem 2 (every
representation is a direct sum of irreducible representations), citation not checked against the
text; Mathlib's `Representation.IsSemisimpleRepresentation` instance
(`Mathlib.RepresentationTheory.Maschke`). -/
theorem iSup_irreducible_subrepresentations [Fintype G]
    (hG : (Fintype.card G : k) ≠ 0) (ρ : Representation k G V) :
    ⨆ (W : Subrepresentation ρ) (_ : W.toRepresentation.IsIrreducible), W.toSubmodule = ⊤ :=
  iSup_irreducible_subrepresentations_aux hG ρ

example [Fintype G] [CharZero k] (ρ : Representation k G V) :
    ⨆ (W : Subrepresentation ρ) (_ : W.toRepresentation.IsIrreducible), W.toSubmodule = ⊤ :=
  iSup_irreducible_subrepresentations (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) ρ

/-- A group-ring element that vanishes on `ρ` vanishes on every irreducible `τ` with a nonzero
intertwining map `τ → ρ` (the map is injective). Source: Serre, Linear Representations of Finite
Groups, §2.2, Proposition 4 (Schur's lemma), citation not checked against the text; Curtis–Reiner,
Methods of Representation Theory I (1981), (3.17), checked against source; Mathlib's
`Representation.IsIrreducible.injective_or_eq_zero`. -/
theorem groupRing_eq_zero_of_intertwiningMap [Fintype G] {W : Type} [AddCommGroup W]
    [Module k W] (τ : Representation k G W) (ρ : Representation k G V) [τ.IsIrreducible]
    (f : Representation.IntertwiningMap τ ρ) (hf : f ≠ 0) (a : G → k)
    (ha : ∑ g, a g • ρ g = 0) :
    ∑ g, a g • τ g = 0 :=
  groupRing_eq_zero_of_intertwiningMap_aux τ ρ f hf a ha

example [Fintype G] {W : Type} [AddCommGroup W] [Module k W] (τ : Representation k G W)
    [τ.IsIrreducible] (f : Representation.IntertwiningMap τ τ) (hf : f ≠ 0) :
    ∑ g, (0 : G → k) g • τ g = 0 :=
  groupRing_eq_zero_of_intertwiningMap τ τ f hf 0 (by simp)

/-- Schur: a central element acts on a finite-dimensional irreducible representation over an
algebraically closed field by a scalar. Source: Serre, Linear Representations of Finite Groups,
§2.2, Proposition 4 and §2.5 (the centre acts on an irreducible representation by homotheties),
citation not checked against the text; Curtis–Reiner, (3.17); Mathlib's
`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`. -/
theorem central_scalar_of_irreducible [IsAlgClosed k] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] (c : G) (hc : ∀ g, c * g = g * c) :
    ∃ t : k, ρ c = t • LinearMap.id :=
  central_scalar_of_irreducible_aux ρ c hc

example [IsAlgClosed k] [FiniteDimensional k V] (ρ : Representation k G V) [ρ.IsIrreducible] :
    ∃ t : k, ρ 1 = t • LinearMap.id :=
  central_scalar_of_irreducible ρ 1 (fun g ↦ by rw [one_mul, mul_one])

/-- If `e` kills every finite-dimensional irreducible representation that has no nonzero
intertwining map to `ρ` or to `ρ'`, and `a` vanishes on `ρ` and on `ρ'`, then `e * a` acts by zero
on every finite-dimensional complex representation `σ`: split `σ` into irreducible
subrepresentations (Maschke), each preserved by `a`; on one of them either `e` acts by zero, or it
maps nontrivially to `ρ` or `ρ'` and `a` acts by zero there. Source: Serre, Linear Representations
of Finite Groups, §1.4, Theorem 2 and §2.6 (canonical decomposition into isotypic parts), citation
not checked against the text; `iSup_irreducible_subrepresentations`,
`groupRing_eq_zero_of_intertwiningMap`. -/
theorem groupRing_comp_eq_zero_of_kills_other [Fintype G] {M W W' : Type}
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (σ : Representation ℂ G M) (ρ : Representation ℂ G W) (ρ' : Representation ℂ G W')
    (e a : G → ℂ)
    (he : ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (τ : Representation ℂ G U), τ.IsIrreducible →
        (∀ f : Representation.IntertwiningMap τ ρ, f = 0) →
        (∀ f : Representation.IntertwiningMap τ ρ', f = 0) →
        ∑ g, e g • τ g = 0)
    (ha : ∑ g, a g • ρ g = 0) (ha' : ∑ g, a g • ρ' g = 0) :
    (∑ g, e g • σ g) ∘ₗ (∑ g, a g • σ g) = 0 :=
  groupRing_comp_eq_zero_of_kills_other_aux σ ρ ρ' e a he ha ha'

example [Fintype G] {M W : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G M) (ρ : Representation ℂ G W)
    (e : G → ℂ)
    (he : ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (τ : Representation ℂ G U), τ.IsIrreducible →
        (∀ f : Representation.IntertwiningMap τ ρ, f = 0) →
        (∀ f : Representation.IntertwiningMap τ ρ, f = 0) →
        ∑ g, e g • τ g = 0) :
    (∑ g, e g • σ g) ∘ₗ (∑ g, (0 : G → ℂ) g • σ g) = 0 :=
  groupRing_comp_eq_zero_of_kills_other σ ρ ρ e 0 he (by simp) (by simp)

#print axioms iSup_irreducible_subrepresentations
#print axioms groupRing_eq_zero_of_intertwiningMap
#print axioms central_scalar_of_irreducible
#print axioms groupRing_comp_eq_zero_of_kills_other

end HodgeLean.Foundations.Representation.IsotypicVanishing

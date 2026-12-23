module

public import HodgeLean.Foundations.Library.Representation.OccurringBrauerCoordinates
public import HodgeLean.Foundations.Library.Representation.SupplierStandardCyclicMarking
public import HodgeLean.Foundations.Library.Representation.SupplierPositiveCertificate
public import HodgeLean.Foundations.Library.Representation.SupplierBrauerInduction
public import HodgeLean.Foundations.RepFoundationsCharacters

@[expose] public section

/-! # Positive Brauer terms in every occurring integral and mod-two coordinate -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory HodgeLean.Papers
namespace HodgeLean.Foundations
open Program.G34Native
attribute [local instance] Classical.decEq Fintype.ofFinite
variable {G V : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The positive retained Brauer identity keeps every occurring nonreal pair and every
occurring quaternionic coordinate, with the original signed coefficients and cyclic markings.
Source: G34 v1.5, Theorem 5.1; Serre, Linear Representations of Finite Groups, §10.5,
Theorem 20; `supplier_positive_certificate`. -/
theorem occurringPositiveCertificate
    (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
    (hω : ω.Nondegenerate) (hωG : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
    (s : OccurringCharacterIndex ρ)
    (hs : occurringCharacterConjugate ρ ω hω hωG s ≠ s) :
    ∃ (N : ℕ) (Hs : Fin N → Subgroup G) (lam : (b : Fin N) → Hs b →* ℂˣ)
      (n : Fin N → ℤ) (t : Finset (Fin N)),
      (∀ b ∈ t, 3 ≤ orderOf (lam b) ∧ 0 < papersMult (Hs b) (FDRep.of ρ) (lam b) ∧
        Function.Surjective (supplierStandardCyclicMarking (Hs b) (lam b)) ∧
        (supplierStandardCyclicMarking (Hs b) (lam b)).ker = (lam b).ker ∧
        ∀ h, (lam b h : ℂ) = supplierStdAddChar (Hs b) (lam b)
          (Multiplicative.toAdd (supplierStandardCyclicMarking (Hs b) (lam b) h))) ∧
      (Pi.single (⟨s, hs, Or.inl rfl⟩ : OccurringNonrealIndex ρ ω hω hωG s) 1,
        (0 : OccurringQuaternionicIndex ρ → ZMod 2)) =
        ∑ b ∈ t, n b • papersA (occurringPairRep ρ ω hω hωG s)
          (occurringPairConjugateRep ρ ω hω hωG s) (occurringQuaternionicRep ρ) (Hs b) (lam b) := by
  classical
  let τ := occurringPairRep ρ ω hω hωG s
  let τbar := occurringPairConjugateRep ρ ω hω hωG s
  let η := occurringQuaternionicRep ρ
  have hbar (i : OccurringNonrealIndex ρ ω hω hωG s) (g : G) :
      (τbar i).character g = (τ i).character g⁻¹ := by
    change (simpleCharacterRep G (simpleCharacterConjugate G i.val.val)).character g =
      (simpleCharacterRep G i.val.val).character g⁻¹
    rw [simpleCharacterRep_character]
    change star (i.val.val.val g) = _
    rw [← simpleCharacterRep_character G i.val.val]
    exact rfd_star_character _ g
  obtain ⟨N, Hs, lam, n, _, hb⟩ := supplier_brauer_decomposition_aux
    (simpleCharacterRep G s.val) inferInstance
  letI : ∀ b, Fintype (Hs b) := fun b => Fintype.ofFinite (Hs b)
  obtain ⟨t, ht, hid⟩ := supplier_positive_certificate τ τbar η
    (simpleCharacterRep G s.val) (FDRep.of ρ) hbar
    (occurringQuaternionic_form ρ) Hs lam n hb
    (fun b i => occurringCharacter_subgroup_retraction ρ i.val (Hs b))
    (fun b i => occurringCharacter_subgroup_retraction ρ
      (occurringCharacterConjugate ρ ω hω hωG i.val) (Hs b))
    (fun b i => occurringCharacter_subgroup_retraction ρ i.val (Hs b))
  refine ⟨N, Hs, lam, n, t, ?_, ?_⟩
  · intro b hb
    exact ⟨(ht b hb).1, (ht b hb).2,
      supplierStandardCyclicMarking_surjective _ _, supplierStandardCyclicMarking_kernel _ _,
      supplierStandardCyclicMarking_value _ _⟩
  · rw [← occurringBrauer_sigma_coordinate ρ ω hω hωG s hs]
    exact hid

#print axioms occurringPositiveCertificate
end HodgeLean.Foundations

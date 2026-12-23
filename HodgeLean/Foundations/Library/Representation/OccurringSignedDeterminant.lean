module

public import HodgeLean.Foundations.Library.Representation.OccurringCharacterDeterminant
public import HodgeLean.Foundations.Library.Representation.SignedDeterminantValues

@[expose] public section

/-! # Signed supplier determinants on the entire occurring character lattice -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory HodgeLean.Papers
namespace HodgeLean.Foundations
open Program.G34Native
attribute [local instance] Classical.decEq Fintype.ofFinite
variable {G V B : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The full integral/mod-two certificate computes the product of actual subgroup
 determinants on the numbered signed occurrences, in the original occurring orientation.
Source: G34 v1.5, Proposition 4.6, step 1 and Theorem 5.1;
`occurringCharacter_induced_determinant`, `signedCopies_determinant_value_certificate`. -/
theorem occurring_signed_eigen_determinant_certificate
    (ρ : Representation ℂ G V) (ω : LinearMap.BilinForm ℂ V)
    (hω : ω.Nondegenerate) (hωalt : ω.IsAlt)
    (hωG : ∀ g x y, ω (ρ g x) (ρ g y) = ω x y)
    (s : OccurringCharacterIndex ρ)
    (i₀ : OccurringNonrealIndex ρ ω hω hωG s)
    (Hs : B → Subgroup G) (χ : (b : B) → Hs b →* ℂˣ)
    (t : Finset B) (n : B → ℤ)
    (he : (Pi.single i₀ 1, (0 : OccurringQuaternionicIndex ρ → ZMod 2)) =
      ∑ b ∈ t, n b • papersA (occurringPairRep ρ ω hω hωG s)
        (occurringPairConjugateRep ρ ω hω hωG s) (occurringQuaternionicRep ρ) (Hs b) (χ b))
    (u : Module.End ℂ V) (hu : u ∈ Subalgebra.centralizer ℂ (Set.range ρ))
    (huω : ∀ x y, ω (u x) (u y) = ω x y) :
    rfd_det (occurringPairRep ρ ω hω hωG s i₀) ρ u hu =
      ∏ c : SignedCopies t n, if 0 ≤ n c.1.val then
        LinearMap.det (rfd_eigenAct ρ (Hs c.1.val) (χ c.1.val) u hu) else
        (LinearMap.det (rfd_eigenAct ρ (Hs c.1.val) (χ c.1.val) u hu))⁻¹ := by
  classical
  let τ := occurringPairRep ρ ω hω hωG s
  let τbar := occurringPairConjugateRep ρ ω hω hωG s
  let η := occurringQuaternionicRep ρ
  have hτ (i : OccurringNonrealIndex ρ ω hω hωG s) : rfd_det (τ i) ρ u hu ≠ 0 := by
    apply right_ne_zero_of_mul_eq_one
    apply rfd_det_mul_dual ρ ω hω hωG (τ i) (τbar i)
      (inferInstanceAs (Simple (simpleCharacterRep G i.val.val))) _ u hu huω
    intro g
    change (simpleCharacterRep G (simpleCharacterConjugate G i.val.val)).character g =
      star ((simpleCharacterRep G i.val.val).character g)
    rw [simpleCharacterRep_character, simpleCharacterRep_character]
    rfl
  have hη (i : OccurringQuaternionicIndex ρ) : rfd_det (η i) ρ u hu ^ 2 = 1 := by
    rw [sq]
    apply rfd_det_mul_dual ρ ω hω hωG _ _
      (inferInstanceAs (Simple (simpleCharacterRep G i.val.val))) _ u hu huω
    intro g
    have hh : simpleCharacterConjugate G i.val.val = i.val.val := by
      apply (simpleCharacterConjugate_fixed_iff G i.val.val).mpr
      rw [i.property]
      norm_num
    have hc := congrFun (congrArg Subtype.val hh) g
    change star (i.val.val.val g) = i.val.val.val g at hc
    simpa only [η, occurringQuaternionicRep, simpleCharacterRep_character] using hc.symm
  have hv := signedCopies_determinant_value_certificate τ η ρ u hu hτ hη t n
    (fun b => papersA τ τbar η (Hs b) (χ b)) (Pi.single i₀ 1, 0) he
  have hb : supplierCharacterValue τ η ρ u hu (Pi.single i₀ 1, 0) =
      rfd_det (τ i₀) ρ u hu := by
    simp [supplierCharacterValue, Pi.single_apply, apply_ite]
  rw [hb] at hv
  have hd (b : B) : LinearMap.det (rfd_eigenAct ρ (Hs b) (χ b) u hu) =
      supplierCharacterValue τ η ρ u hu (papersA τ τbar η (Hs b) (χ b)) :=
    occurringCharacter_induced_determinant ρ ω hω hωalt hωG s (Hs b) (χ b) u hu huω
  simp_rw [← hd] at hv
  exact hv

end HodgeLean.Foundations

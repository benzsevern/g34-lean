module

public import HodgeLean.Foundations.RepFoundationsIndicator
public import HodgeLean.Foundations.Library.Representation.SupplierSimpleSubrepresentations
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

@[expose] public section

/-! # Nondegeneracy of invariant forms on simple representations -/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations
variable {G : Type} [Group G] [Fintype G]

/-- A nonzero invariant bilinear form on a simple representation is nondegenerate.
Source: Serre, Linear Representations of Finite Groups, §§2.2, 13.2 (Schur's lemma). -/
theorem simpleInvariantForm_nondegenerate (σ : FDRep ℂ G) [Simple σ]
    (B : LinearMap.BilinForm ℂ σ) (hB : B ∈ rfd_invForms σ) (hB0 : B ≠ 0) :
    B.Nondegenerate := by
  let K : Subrepresentation σ.ρ :=
    ⟨LinearMap.ker B, by
      intro g x hx
      change B x = 0 at hx
      change B (σ.ρ g x) = 0
      apply LinearMap.ext
      intro y
      have ht := hB g x (σ.ρ g⁻¹ y)
      rw [Representation.self_inv_apply] at ht
      exact ht.trans (LinearMap.congr_fun hx _)⟩
  have hK : K.toSubmodule = ⊥ := by
    by_contra hn
    have htop := Program.G34Native.supplier_simple_subrepresentation σ K hn
    apply hB0
    apply LinearMap.ext
    intro x
    have hx : x ∈ K.toSubmodule := by rw [htop]; exact Submodule.mem_top
    exact hx
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  have hm : x ∈ K.toSubmodule := by
    change B x = 0
    exact LinearMap.ext hx
  rw [hK] at hm
  exact (Submodule.mem_bot ℂ).mp hm

/-- Every simple constituent of indicator minus one supplies exactly the nondegenerate
alternating form required by the real-term parity argument.
Source: Serre, Linear Representations of Finite Groups, §13.2, Frobenius–Schur theorem. -/
theorem quaternionicInvariantForm (σ : FDRep ℂ G) (hσ : Simple σ)
    (hind : rfd_indicator σ = -1) :
    ∃ B : LinearMap.BilinForm ℂ σ, B.IsAlt ∧ B.Nondegenerate ∧
      ∀ g x y, B (σ.ρ g x) (σ.ρ g y) = B x y := by
  letI : Simple σ := hσ
  obtain ⟨B, hB, hB0, hAlt⟩ := (rfd_indicator_cases σ hσ).2.2.2.1.mp hind
  exact ⟨B, hAlt, simpleInvariantForm_nondegenerate σ B hB hB0, hB⟩

#print axioms simpleInvariantForm_nondegenerate
#print axioms quaternionicInvariantForm
end HodgeLean.Foundations

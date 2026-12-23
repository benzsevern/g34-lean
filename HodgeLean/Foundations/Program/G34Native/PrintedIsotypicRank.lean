module

public import HodgeLean.Foundations.Program.G34Native.PrintedConjugateRank
public import HodgeLean.Foundations.Program.G34Native.PairedCharacterConvolution
public import HodgeLean.Foundations.Program.HurwitzPrym

@[expose] public section

/-! # The primitive image rank on stable subspaces of arbitrary target representations -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
local instance isotypicPrintedIrreducible : printedRepresentation.IsIrreducible :=
  printedRepresentation_irreducible
/-- The two column spaces for the natural representation and its conjugate.
Source: Serre, Linear Representations of Finite Groups, §6; G34 Lemma 3.3. -/
def printedRepSpace : Fin 2 → Type :=
  ![Fin 6 → ℂ, HurwitzPrymRex_Bar (Fin 6 → ℂ)]

instance (i : Fin 2) : AddCommGroup (printedRepSpace i) :=
  Fin.cases (inferInstanceAs (AddCommGroup (Fin 6 → ℂ)))
    (Fin.cases (inferInstanceAs (AddCommGroup (HurwitzPrymRex_Bar (Fin 6 → ℂ))))
      (fun j ↦ Fin.elim0 j)) i

instance (i : Fin 2) : Module ℂ (printedRepSpace i) :=
  Fin.cases (inferInstanceAs (Module ℂ (Fin 6 → ℂ)))
    (Fin.cases (inferInstanceAs (Module ℂ (HurwitzPrymRex_Bar (Fin 6 → ℂ))))
      (fun j ↦ Fin.elim0 j)) i

instance (i : Fin 2) : FiniteDimensional ℂ (printedRepSpace i) :=
  Fin.cases (inferInstanceAs (FiniteDimensional ℂ (Fin 6 → ℂ)))
    (Fin.cases (inferInstanceAs (FiniteDimensional ℂ (HurwitzPrymRex_Bar (Fin 6 → ℂ))))
      (fun j ↦ Fin.elim0 j)) i

example : Module.finrank ℂ (printedRepSpace 0) = 6 := by change Module.finrank ℂ (Fin 6 → ℂ) = 6; simp

/-- The natural representation and its conjugate as a finite family.
Source: Serre, Linear Representations of Finite Groups, §6; G34 Lemma 3.3. -/
def printedRepPair (i : Fin 2) : Representation ℂ PrintedReflectionGroup (printedRepSpace i) := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun j ↦ Fin.elim0 j)) i
  · exact printedRepresentation
  · exact HurwitzPrymRex_barRep printedRepresentation

instance (i : Fin 2) : (printedRepPair i).IsIrreducible := by
  fin_cases i
  · exact printedRepresentation_irreducible
  · exact HurwitzPrymRex_barRep_isIrreducible printedRepresentation

example : printedRepPair 0 = printedRepresentation := rfl

/-- The isotypic rank formula for the same two printed constituents.
Source: Serre, Linear Representations of Finite Groups, §6. -/
theorem printedRepPair_distinct (i j : Fin 2) (hij : i ≠ j)
    (φ : Representation.IntertwiningMap (printedRepPair i) (printedRepPair j)) : φ = 0 := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact printed_intertwinerBar_zero φ
  · exact printedBar_intertwiner_zero φ
  · exact False.elim (hij rfl)

/-- The isotypic rank formula for the same two printed constituents.
Source: Serre, Linear Representations of Finite Groups, §6. -/
theorem printedPrimitive_image_rank {M : Type} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (σ : Representation ℂ PrintedReflectionGroup M)
    (W : Submodule ℂ M) (hW : ∀ g, W ≤ W.comap (σ g)) :
    Module.finrank ℂ (W.map (∑ g : PrintedReflectionGroup, (printedPrimitiveCoefficient g : ℂ) • σ g)) =
      Module.finrank ℂ (b4_HomG printedRepresentation (fun g ↦ σ g) W) +
        Module.finrank ℂ (b4_HomG (HurwitzPrymRex_barRep printedRepresentation) (fun g ↦ σ g) W) := by
  have hkill : ∀ (V' : Type) [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
      (ρ' : Representation ℂ PrintedReflectionGroup V'), ρ'.IsIrreducible →
      (∀ i, ∀ φ : Representation.IntertwiningMap ρ' (printedRepPair i), φ = 0) →
        (∑ g : PrintedReflectionGroup, (printedPrimitiveCoefficient g : ℂ) • ρ' g) = 0 := by
    intro V' _ _ _ ρ' _ hh
    exact printedPrimitiveCoefficient_kills_other V' ρ' inferInstance (hh 0) (hh 1)
  have h := b4_finrank_map_isotypic σ W hW printedRepPair printedRepPair_distinct
    (fun g ↦ (printedPrimitiveCoefficient g : ℂ)) hkill
  rw [Fin.sum_univ_two] at h
  change Module.finrank ℂ (W.map (∑ g : PrintedReflectionGroup, (printedPrimitiveCoefficient g : ℂ) • σ g)) =
    Module.finrank ℂ (b4_HomG printedRepresentation (fun g ↦ σ g) W) *
      Module.finrank ℂ (LinearMap.range (∑ g : PrintedReflectionGroup, (printedPrimitiveCoefficient g : ℂ) • printedRepresentation g)) +
    Module.finrank ℂ (b4_HomG (HurwitzPrymRex_barRep printedRepresentation) (fun g ↦ σ g) W) *
      Module.finrank ℂ (LinearMap.range (∑ g : PrintedReflectionGroup, (printedPrimitiveCoefficient g : ℂ) •
        HurwitzPrymRex_barRep printedRepresentation g)) at h
  simpa only [printedPrimitiveCoefficient_rank, printedBarPrimitive_rank, mul_one] using h

#print axioms printedRepPair_distinct
#print axioms printedPrimitive_image_rank
end HodgeLean.Foundations.Program.G34Native

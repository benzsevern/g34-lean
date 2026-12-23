module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindow
public import HodgeLean.Foundations.Library.Families.HolomorphicCurveFamilyDefs

@[expose] public section

noncomputable section

open scoped Manifold ContDiff
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily

namespace HodgeLean.Foundations.Program.G34Native.PrintedWindowHolomorphicFamily

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily printedCommonWindow)
open MarkedFullBaseGlobalSheet (centreCover)

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)

local notation "F" => printedCommonWindowFamily hcover hmono

/-- The part of the filled printed total over a set `U` of the punctured base, with the subspace
topology.
Source: `printedCommonWindowFamily` (`MarkedCompactCommonWindow.lean`); Mathlib subspace
topology. -/
abbrev windowTotal (U : Set (boundary_punctured 17)) : Type :=
  {x : (F).Total // (F).projection x ∈ U}

/-- The projection of the window total onto the window.
Source: `TopologicalCoverFamily.projection` of `printedCommonWindowFamily`; `restrictProjection`. -/
def windowProjection (U : Set (boundary_punctured 17)) (x : windowTotal hcover hmono U) : U :=
  restrictProjection (F).projection U x

example (U : Set (boundary_punctured 17)) (x : windowTotal hcover hmono U) :
    (windowProjection hcover hmono U x).val = (F).projection x.val := rfl

/-- The printed fibre homeomorphism `(F).fibre b`, restricted to the window total.
Source: `TopologicalCoverFamily.fibre` of `printedCommonWindowFamily`; `restrictFibre`. -/
def windowFibre (U : Set (boundary_punctured 17)) (b : U) :
    (centreCover b.val).C ≃ₜ
      {x : windowTotal hcover hmono U // windowProjection hcover hmono U x = b} :=
  restrictFibre (F).projection U b ((F).fibre b.val)

example (U : Set (boundary_punctured 17)) (b : U) (z : (centreCover b.val).C) :
    (windowFibre hcover hmono U b z).val.val = ((F).fibre b.val z).val := rfl

/-- **A holomorphic total space over a window.** For every `c` there is an open simply connected
`U ⊆ W c` containing `c` whose window total carries a holomorphic family atlas modelled on
`(Fin 17 → ℂ) × ℂ`, fibred over the base coordinate, in which every printed fibre map `(F).fibre b`,
restricted to the window, is holomorphic on `C_b = centreCover b`
(`= markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)` by `rfl`). Source: Forster, *Lectures
on Riemann Surfaces*, §§2 and 4 (local power coordinates of a branched cover); Kodaira, *Complex
Manifolds and Deformation of Complex Structures*, §2.1; weil-qsqrt3 v1.5, Lemma 8.2 (§8.1, TeX l.
475: the family of curves over the punctured base); Voisin, *Hodge Theory I*, §9.1.1 (the total
space of a family as a complex manifold with a submersion). -/
def HasPrintedWindowHolomorphicFamilies : Prop :=
  ∀ c : boundary_punctured 17, ∃ U : Set (boundary_punctured 17),
    IsOpen U ∧ IsSimplyConnected U ∧ c ∈ U ∧ U ⊆ printedCommonWindow c ∧
      Nonempty (HolomorphicFamilyAtlas (Fin 17 → ℂ) (fun b : U ↦ b.val.val)
        (windowProjection hcover hmono U) (fun b : U ↦ (centreCover b.val).C)
        (windowFibre hcover hmono U))

example (h : HasPrintedWindowHolomorphicFamilies hcover hmono) (c : boundary_punctured 17) :
    ∃ U : Set (boundary_punctured 17), c ∈ U ∧ U ⊆ printedCommonWindow c := by
  obtain ⟨U, _, _, hc, hsub, _⟩ := h c
  exact ⟨U, hc, hsub⟩

end

end HodgeLean.Foundations.Program.G34Native.PrintedWindowHolomorphicFamily

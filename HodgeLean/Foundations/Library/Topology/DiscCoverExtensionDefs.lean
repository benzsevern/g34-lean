module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedMovingDiscFillDefs
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs

open HodgeLean.Foundations.Library.Hurwitz.PowerDisc

/-- The inverse image of the punctured model under the filled projection.
Source: the subtype preimage construction in Mathlib. -/
abbrev NonzeroPreimage {P F : Type*} [TopologicalSpace P] [TopologicalSpace F]
    (Q : C(F, P × Disc)) :=
  {x : F // (Q x).2.val ≠ 0}

example {P F : Type*} [TopologicalSpace P] [TopologicalSpace F]
    (Q : C(F, P × Disc)) (x : F) (hx : (Q x).2.val ≠ 0) :
    ∃ y : NonzeroPreimage Q, y.val = x :=
  ⟨⟨x, hx⟩, rfl⟩

/-- Restrict a filled family projection to its unramified part.
Source: the subtype preimage construction in Mathlib. -/
def restrictProjection {P F : Type*} [TopologicalSpace P] [TopologicalSpace F]
    (Q : C(F, P × Disc)) : C(NonzeroPreimage Q, P × Punctured) :=
  ⟨fun x ↦ ((Q x.val).1, ⟨(Q x.val).2.val, x.property, (Q x.val).2.property⟩),
    let h := Q.continuous.comp continuous_subtype_val
    (continuous_fst.comp h).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp h)).subtype_mk _)⟩

example {P F : Type*} [TopologicalSpace P] [TopologicalSpace F]
    (Q : C(F, P × Disc)) (x : NonzeroPreimage Q) :
    (restrictProjection Q x).2.val = (Q x.val).2.val := rfl

/-- Include the punctured disc in the filled disc, over the same parameter.
Source: the subtype inclusion of the punctured unit ball. -/
def includePunctured (P : Type*) (x : P × Punctured) : P × Disc :=
  (x.1, ⟨x.2.val, x.2.property.2⟩)

example (P : Type*) (x : P × Punctured) :
    (includePunctured P x).2.val = x.2.val := rfl

end HodgeLean.Foundations.Library.Topology.DiscCoverExtensionDefs

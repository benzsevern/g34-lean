module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCoverTransportProofs

/-! Implications from path concatenation and subgroup normality for transported sheet
stabilizers and changes of incoming path. -/

public section

noncomputable section

namespace HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCover

/-- The change-of-basepoint image is the stabilizer of the transported path sheet.
Source: Hatcher, Algebraic Topology, §1.3, and Mathlib’s
`FundamentalGroup.fundamentalGroupMulEquivOfPath`. -/
theorem map_subgroup_iff_sheet_fixed {X : Type*} [TopologicalSpace X] {o y : X}
    (H : Subgroup (FundamentalGroup X o)) (a : Path o y)
    (l : FundamentalGroup X y) :
    let A := Path.Homotopic.Quotient.mk a
    (l ∈ H.map (FundamentalGroup.fundamentalGroupMulEquivOfPath a).toMonoidHom ↔
      sheet H (A.trans l.toPath) = sheet H A) ∧
    (sheet H (A.trans l.toPath) = sheet H A ↔
      FundamentalGroup.fromPath ((A.trans l.toPath).trans A.symm) ∈ H) :=
  map_subgroup_iff_sheet_fixed_aux H a l

example {X : Type*} [TopologicalSpace X] {o y : X}
    (H : Subgroup (FundamentalGroup X o)) (a : Path o y)
    (l : FundamentalGroup X y) :
    let A := Path.Homotopic.Quotient.mk a
    (l ∈ H.map (FundamentalGroup.fundamentalGroupMulEquivOfPath a).toMonoidHom ↔
      sheet H (A.trans l.toPath) = sheet H A) ∧
    (sheet H (A.trans l.toPath) = sheet H A ↔
      FundamentalGroup.fromPath ((A.trans l.toPath).trans A.symm) ∈ H) :=
  map_subgroup_iff_sheet_fixed H a l

/-- Changing incoming paths for a normal subgroup acts by a deck homeomorphism.
The prescribed action sends the sheet of a to the sheet of b by cancellation.
Source: Hatcher, Algebraic Topology, Proposition 1.39 and the path construction in §1.3. -/
theorem change_path_deck_homeomorph {X : Type*} [TopologicalSpace X] {o y : X}
    (H : Subgroup (FundamentalGroup X o)) [H.Normal]
    (a b : Path.Homotopic.Quotient o y) :
    ∃ e : Total H ≃ₜ Total H,
      (∀ s, projection H (e s) = projection H s) ∧
      ∀ (z : X) (q : Path.Homotopic.Quotient o z),
        e (sheet H q) = sheet H ((b.trans a.symm).trans q) :=
  change_path_deck_homeomorph_aux H a b

example {X : Type*} [TopologicalSpace X] {o y : X}
    (H : Subgroup (FundamentalGroup X o)) [H.Normal]
    (a b : Path.Homotopic.Quotient o y) :
    ∃ e : Total H ≃ₜ Total H,
      (∀ s, projection H (e s) = projection H s) ∧
      ∀ (z : X) (q : Path.Homotopic.Quotient o z),
        e (sheet H q) = sheet H ((b.trans a.symm).trans q) :=
  change_path_deck_homeomorph H a b

end HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCover

module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiCycleInputs
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactCommonWindow
import HodgeLean.Foundations.Program.G34Native.MarkedPhiSlitTransport

/-! The printed common windows give chart pieces for paths on the full punctured
base. Their classes generate the path morphisms used in the crossing and slit
comparisons. -/

@[expose] public section

noncomputable section

open CategoryTheory HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedPhiFullBasePieces

/-- The open parameter windows of the printed full-base atlas.
Source: `MarkedCompactTotal.printed_common_window_atlas`; its chart over the window
at `c` uses `MarkedFullBaseGlobalSheet.centreCover c`. -/
def chartWindow
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : MarkedCompactTotal.PrintedFibreMonodromyAgreement)
    (c : boundary_punctured 17) : TopologicalSpace.Opens (boundary_punctured 17) :=
  ⟨MarkedCompactTotal.printedCommonWindow c,
    (MarkedCompactTotal.printed_common_window_atlas hcover hmono c).1⟩

/-- A path class is a piece if it has a representative in a printed common window.
Source: `MarkedCompactTotal.printedCommonWindow` and the `piece` binder of
`path_comparison_of_chart_pieces`. -/
def piece : MorphismProperty (FundamentalGroupoid (boundary_punctured 17)) :=
  fun {b d} q ↦ ∃ (p : Path b.as d.as) (c : boundary_punctured 17),
    Path.Homotopic.Quotient.mk p = q ∧ ∀ t, p t ∈ MarkedCompactTotal.printedCommonWindow c

/-- Every path class on the full punctured base lies in the multiplicative closure
of the printed chart pieces.
Source: `path_mem_multiplicativeClosure_of_open_cover` and
`MarkedCompactTotal.printed_common_window_atlas`. -/
theorem hpieces
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : MarkedCompactTotal.PrintedFibreMonodromyAgreement)
    {b d : boundary_punctured 17} (p : Path.Homotopic.Quotient b d) :
    piece.multiplicativeClosure
      (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p) := by
  apply path_mem_multiplicativeClosure_of_open_cover (chartWindow hcover hmono) _ piece _ p
  · intro c
    exact ⟨c, MarkedCompactTotal.MarkedCompactFibreSeam.canonicalPatchParameter c, Joined.refl _, rfl⟩
  · intro b d q
    rintro ⟨c, hc⟩
    exact ⟨q, c, rfl, hc⟩

-- The explicit subdivision of a representative uses the same windows as the piece property.
example (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : MarkedCompactTotal.PrintedFibreMonodromyAgreement)
    {b d : boundary_punctured 17} (p : Path b d) :
    ∃ t : ℕ → unitInterval, t 0 = 0 ∧ Monotone t ∧
      (∃ N : ℕ, ∀ k ≥ N, t k = 1) ∧
      ∀ k : ℕ, ∃ c : boundary_punctured 17, ∀ u,
        p.subpath (t k) (t (k + 1)) u ∈ MarkedCompactTotal.printedCommonWindow c :=
  exists_chart_subpaths p (chartWindow hcover hmono)
    (fun u ↦ ⟨p u, MarkedCompactTotal.MarkedCompactFibreSeam.canonicalPatchParameter (p u), Joined.refl _, rfl⟩)

-- The crossing comparison receives the printed piece property and its closure witness.
example {C : Type*} [Category C]
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : MarkedCompactTotal.PrintedFibreMonodromyAgreement)
    (L M : FundamentalGroupoid (boundary_punctured 17) ⥤ C)
    (F : ∀ b, M.obj (FundamentalGroupoid.mk b) ⟶ L.obj (FundamentalGroupoid.mk b))
    (Cycle : boundary_punctured 17 → C)
    (cycles : ∀ b, Cycle b ⟶ M.obj (FundamentalGroupoid.mk b))
    (hspan : ∀ b, Epi (cycles b))
    (hpiece : ∀ (b d : boundary_punctured 17) (p : Path.Homotopic.Quotient b d),
      piece (show FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d from p) →
      let a : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d := p
      cycles b ≫ (F b ≫ L.map a) = cycles b ≫ (M.map a ≫ F d))
    {b d : boundary_punctured 17} (p : Path.Homotopic.Quotient b d) :
    let a : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk d := p
    F b ≫ L.map a = M.map a ≫ F d :=
  path_comparison_of_chart_pieces L M piece F Cycle cycles hspan hpiece p (hpieces hcover hmono p)

#print axioms chartWindow
#print axioms piece
#print axioms hpieces

end HodgeLean.Foundations.Program.G34Native.MarkedPhiFullBasePieces

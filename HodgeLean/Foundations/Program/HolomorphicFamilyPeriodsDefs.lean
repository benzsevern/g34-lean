module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.CompactChartTransportDefs

@[expose] public section

/-! The fibre move of one compact product chart between two of its fibres, read on the curves
`C b` through the fibre identifications `e`: the one-step case of `walkMove`
(`AtlasPeriodTransportDefs.lean`), with no Galois structure on the fibres. -/

noncomputable section

open HodgeLean.Foundations.Library.Families

namespace HodgeLean.Foundations.Program.HolomorphicFamilyPeriods

/-- The fibre move of a compact product chart `Ψ` of `π` over `V` from the fibre over `b` to the
fibre over `c`, both in `V`: through `e b`, the chart's fibre coordinate at `b`, the inverse fibre
coordinate at `c`, and `e c` back. For the Ehresmann chart of a smooth proper family this is the
flat (Gauss–Manin) move of the fibres inside the chart. Source:
`CompactFamilyChart.fibreCoordinate`; Hatcher, *Algebraic Topology*, §4.2 (local trivializations);
Voisin, *Hodge Theory I*, §9.1.1 (Ehresmann's theorem, section level; citation not checked against
the text). -/
def chartMove {B X M : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace M]
    [CompactSpace M] {π : X → B} {C : B → Type} [∀ b, TopologicalSpace (C b)]
    (e : ∀ b, C b ≃ₜ {x // π x = b}) {V : Set B} (Ψ : CompactFamilyChart π V M) (b c : V) :
    C b ≃ₜ C c :=
  ((e b).trans ((Ψ.fibreCoordinate b).trans (Ψ.fibreCoordinate c).symm)).trans (e c).symm

/-- The move from a fibre to itself is the identity. -/
example {B X M : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace M]
    [CompactSpace M] {π : X → B} {C : B → Type} [∀ b, TopologicalSpace (C b)]
    (e : ∀ b, C b ≃ₜ {x // π x = b}) {V : Set B} (Ψ : CompactFamilyChart π V M) (b : V)
    (y : C b) : chartMove e Ψ b b y = y := by
  simp [chartMove]

end HodgeLean.Foundations.Program.HolomorphicFamilyPeriods

module

public import HodgeLean.Foundations.Program.G34Native.SupplierCyclicPowerAction
public import HodgeLean.Papers.PapersSupply
public import HodgeLean.Foundations.Program.SupplierChartDefs

@[expose] public section

noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program

/-- Double-coset exponents of the retained tuple and character.
Source: G34 v1.5, §4.1, paragraph preceding Lemma 4.2. -/
def supplier_chart_exponents {G : Type} [Group G] [Finite G]
    (S : SupplierChartData G) : List ℕ :=
  papersExpsList S.H S.χ S.classList

end HodgeLean.Foundations.Program

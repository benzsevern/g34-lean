module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB1Split
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcB1ChartChecks

/-! # B1 from the three chart steps

Implication from B1.a, B1.b and B1.c, through the chart comparison
`transported_pairings_agree_at_chart_points`, to the B1 statement `FlatTransportedChernPairing`. The
B1 body `transportedChernPairing_isLocallyConstant_aux` applies this assembly. -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular CategoryTheory
open GoodReductionJacobian TopologicalSpace
open HodgeLean.Adapters HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.LefschetzOneOne HodgeLean.Foundations.LefschetzOneOne.StageTwo

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.B1AssemblyProofs

open BoundaryPeriodTorus B1B4

local notation "F" => boundary_g34_universalFamily
local notation "B" => wtr_Domain 4
local notation "Λ" => weil_period_Lattice (Fin 4 ⊕ Fin 4)
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

/-- A path in the parameter space of a jointly continuous family of maps gives a homotopy
between the two end maps. -/
private noncomputable def homotopyOfPath {W T Y : Type} [TopologicalSpace W]
    [TopologicalSpace T] [TopologicalSpace Y] (f : W → C(T, Y))
    (hf : Continuous fun p : W × T ↦ f p.1 p.2) {w w' : W} (γ : Path w w') :
    ContinuousMap.Homotopy (f w) (f w') where
  toFun p := f (γ p.1) p.2
  continuous_toFun := hf.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
  map_zero_left t := by
    show f (γ 0) t = f w t
    rw [γ.source]
  map_one_left t := by
    show f (γ 1) t = f w' t
    rw [γ.target]

-- The graph-fibre marking reaches the default recursion limit during conversion.
set_option maxRecDepth 4096 in
/-- The marked tori of one affine chart vary continuously with the chart point. -/
private theorem continuous_chartMarkedTorus {n : ℕ} {hn : 3 ≤ n} {C : Cover hn}
    (P : MarkedProduct C) (hT : GraphTransport C P) {U : Opens B} (D : AffineFamily C U)
    (l v : Λ) :
    Continuous (fun p : U × UnitAddTorus (Fin 2) ↦ chartMarkedTorus D p.1 l v p.2) := by
  let X₀ := ((F).univ origin).X
  let marking₀ := weilPeriodIntegralMarking 3 1 (by norm_num) (F).univ
    boundary_g34_universalFamily_fibres origin
  refine ((B1Split.continuous_chartMarkedProduct P D).comp (continuous_fst.prodMk
    ((bh8_periodTorus X₀ (marking₀ l) (marking₀ v) 0).continuous.comp continuous_snd))).congr
    fun p ↦ ?_
  exact congrArg (Point.map (chartGraphFibre D p.1))
    (B1Split.fibreIso_markedPeriodTorus P hT p.1.val l v p.2)

/-- B1 assembly: the chart class (B1.a), the transported period torus (B1.b) and the chart
continuity (B1.c) give the local constancy of the transported Chern pairing. Points of one path
component of a chart are compared by the chart comparison along a homotopy of marked tori.
Source: G34 v1.5, §6, proof of `lem:locus`, TeX line 359, and proof of `thm:transfer`,
TeX lines 369–371 (checked against source); Hatcher, *Algebraic Topology* (2002),
Theorem 2.10 (citation not checked against the text). -/
theorem transportedChernPairing_of_chartSteps : FlatTransportedChernPairing := by
  intro n hn C P hcover hT
  haveI : LocallyPathConnectedSpace B := (wtr_Domain 4).isOpen.locallyPathConnectedSpace
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun m ↦ ?_
  obtain ⟨U, hmU, ⟨D⟩⟩ := hcover m
  obtain ⟨c, hc⟩ := B1Split.exists_chartChernClass D
  filter_upwards [pathComponentIn_mem_nhds (U.isOpen.mem_nhds hmU)] with m' hm'
  by_cases hne : m' = m
  · rw [hne]
  have hj : JoinedIn (U : Set B) m m' := hm'
  have hm'U : m' ∈ U := hj.target_mem
  obtain ⟨γ⟩ := hj.joined_subtype
  exact (B1ChartChecks.transported_pairings_agree_at_chart_points D ⟨m, hmU⟩ ⟨m', hm'U⟩
    (fun h ↦ hne (congrArg Subtype.val h).symm) c
    (fun l v ↦ homotopyOfPath (fun w : U ↦ chartMarkedTorus D w l v)
      (continuous_chartMarkedTorus P hT D l v) γ)
    (hc _) (hc _)).symm

#print axioms transportedChernPairing_of_chartSteps

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.B1AssemblyProofs

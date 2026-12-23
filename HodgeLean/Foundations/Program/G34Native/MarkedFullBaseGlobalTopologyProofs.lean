module
-- shake: keep-all

public import Mathlib.Topology.Covering.Basic
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Geometry.Manifold.HasGroupoid
import HodgeLean.Foundations.Library.Hurwitz.OpenConfigurationTopology
import HodgeLean.Foundations.Library.Hurwitz.PathSubgroupCover
import HodgeLean.Foundations.Program.HurwitzPrymCovSphere

public section

open Set HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet

open MarkedFullBaseDescent (Configuration)

theorem global_projection_isCoveringMap_aux : IsCoveringMap projection := by
  have hbranch (j : Fin 20) :
      Continuous (fun b : boundary_punctured 17 ↦ (MarkedFullBaseChart.position b j : OnePoint ℂ)) := by
    have hpower : Continuous (fun b : boundary_punctured 17 ↦ fun k : Fin 17 ↦
        ((markedRootPlumbingRadius : ℂ) * b.val k) ^ markedRootPlumbingExponent k) :=
      continuous_pi fun k ↦
        (continuous_const.mul ((continuous_apply k).comp continuous_subtype_val)).pow _
    exact OnePoint.continuous_coe.comp
      ((MarkedPlumbingAtlasDefs.plumbingPosition_continuous
        j.val (MarkedPlumbingAtlasDefs.plumbingChain j)).comp hpower)
  have hopen := isOpen_movingGraphComplement _ hbranch
  letI : ChartedSpace (Fin 17 → ℂ) (boundary_punctured 17) :=
    inferInstance
  letI : ChartedSpace ℂ (OnePoint ℂ) := b4cov_sphChartedSpace
  letI : LocallyPathConnectedSpace (boundary_punctured 17) :=
    (boundary_punctured 17).isOpen.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (OnePoint ℂ) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (OnePoint ℂ)
  letI : LocallyPathConnectedSpace Configuration := hopen.locallyPathConnectedSpace
  letI : ChartedSpace ((Fin 17 → ℂ) × ℂ) (boundary_punctured 17 × OnePoint ℂ) :=
    prodChartedSpace (Fin 17 → ℂ) (boundary_punctured 17) ℂ (OnePoint ℂ)
  exact PathSubgroupCover.projection_isCoveringMap sheetSubgroup
    (openSubset_loopNullNeighborhood (E := (Fin 17 → ℂ) × ℂ) hopen)

#print axioms global_projection_isCoveringMap_aux

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet

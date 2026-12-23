module

public import HodgeLean.Foundations.Program.HurwitzPrymDefs
public import HodgeLean.Foundations.Program.PrymSelectedRealizationProjectorInterfaces

@[expose] public section


noncomputable section
open Manifold HodgeLean.Papers
open scoped ContDiff
namespace HodgeLean.Foundations.Program

section
variable {E C : Type} {G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]
  [Group G] [MulAction G C]

theorem g32y_subgroup_cplxAct (H : Subgroup G) (h : H) :
    b4_cplxAct E (C := C) h = b4_cplxAct E (C := C) (h : G) := rfl

end
end HodgeLean.Foundations.Program

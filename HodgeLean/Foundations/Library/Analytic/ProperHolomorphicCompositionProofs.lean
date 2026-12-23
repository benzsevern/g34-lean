module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Analytic.ComplexAnalyticSpaceRemmertProper

@[expose] public section

namespace HodgeLean.Foundations.Analytic

theorem an_isProperHom_comp_aux
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (S : an_ReducedSpace X) (T : an_ReducedSpace Y) (R : an_ReducedSpace Z)
    {f : X → Y} {g : Y → Z}
    (hf : an_IsProperHom S T f) (hg : an_IsProperHom T R g) :
    an_IsProperHom S R (g ∘ f) := by
  exact ⟨hg.1.comp hf.1, anrem_isHom_comp S T R hf.2 hg.2⟩

#print axioms an_isProperHom_comp_aux

end HodgeLean.Foundations.Analytic

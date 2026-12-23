module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Analytic.ProperHolomorphicCompositionProofs

/-! # Proper holomorphic composition

Implication from two composable proper holomorphic maps to proper
holomorphicity of the composite.
-/

@[expose] public section

namespace HodgeLean.Foundations.Analytic

/-- Compose proper maps of reduced complex analytic spaces.
Source: `IsProperMap.comp` and `anrem_isHom_comp`. -/
theorem an_isProperHom_comp
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (S : an_ReducedSpace X) (T : an_ReducedSpace Y) (R : an_ReducedSpace Z)
    {f : X → Y} {g : Y → Z}
    (hf : an_IsProperHom S T f) (hg : an_IsProperHom T R g) :
    an_IsProperHom S R (g ∘ f) :=
  an_isProperHom_comp_aux S T R hf hg

example {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (S : an_ReducedSpace X) (T : an_ReducedSpace Y) (R : an_ReducedSpace Z)
    {f : X → Y} {g : Y → Z}
    (hf : an_IsProperHom S T f) (hg : an_IsProperHom T R g) :
    an_IsProperHom S R (g ∘ f) :=
  an_isProperHom_comp S T R hf hg

end HodgeLean.Foundations.Analytic

module

public import HodgeLean.Foundations.Program.G34Native.PrintedReflectionGroup

@[expose] public section

/-!
# The rational σ-module of the printed group (unit C17, data)

PAPER: weil-qsqrt3-v1.5.tex §4, l.185 (`σ` an irreducible representation of `G` with character
field `K`, realized on `V_σ = K^d`) and §8.1, lem:gm l.468 (the σ-multiplicity
`Hom_{K[G]}(V_σ, R¹a_*K)`).
Paper silent on the rational form; standard source: Serre, Linear Representations of
Finite Groups, GTM 42 (1977), §12.1 (the simple `ℚ[G]`-module attached to a Galois orbit of
irreducible characters), citation not checked against the text.

`RationalSigmaModule V`: `V` is a simple `ℚ[G]`-module, `G = PrintedReflectionGroup`, with a
nonzero `G`-equivariant additive map into `ℂ⁶`, where `G` acts on `ℂ⁶` by its printed matrices
(`printedMatrix`, the representation `σ` of the paper). Since `σ` is irreducible over `ℂ`, such a
map spans `ℂ⁶` over `ℂ`, so `V ⊗ ℂ` contains `σ`; a simple `ℚ[G]`-module is determined up to
isomorphism by one irreducible constituent of its complexification, so `V` is the rational form
`Res_{K/ℚ} V_σ` of `σ` up to isomorphism. Over `ℚ`, `Hom_{ℚ[G]}(V, –)` is the σ-multiplicity of the
paper read with `ℚ`-coefficients (`End_{ℚ[G]}(V) = K`).
-/

noncomputable section

namespace HodgeLean.Foundations.Library.SheafLocalSystem

open HodgeLean.Foundations.Program.G34Native

/-- `V` is the rational σ-module of the printed group: a simple `ℚ[G]`-module, `G` the printed
reflection group, with a nonzero additive map `ι : V → ℂ⁶` intertwining the action of `g` on `V`
with the printed matrix of `g` on `ℂ⁶`. Source: Serre, *Linear Representations of Finite Groups*,
GTM 42 (1977), §12.1 (simple `ℚ[G]`-modules and Galois orbits of irreducible characters; citation
not checked against the text); G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §4, l.185 (the representation `σ`
on `V_σ`; checked against source). PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.468
(`Hom_{K[G]}(V_σ, –)`). -/
structure RationalSigmaModule (V : Type) [AddCommGroup V]
    [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V] : Prop where
  /-- `V` is a simple `ℚ[G]`-module. -/
  isSimple : IsSimpleModule (MonoidAlgebra ℚ PrintedReflectionGroup) V
  /-- A nonzero equivariant map into the printed representation. -/
  exists_map : ∃ ι : V →+ (Fin 6 → ℂ), ι ≠ 0 ∧ ∀ (g : PrintedReflectionGroup) (v : V),
    ι (MonoidAlgebra.of ℚ PrintedReflectionGroup g • v) = (printedMatrix g).mulVec (ι v)

end HodgeLean.Foundations.Library.SheafLocalSystem

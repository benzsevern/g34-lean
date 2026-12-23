module

public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIDefs
public import HodgeLean.Foundations.Library.BaseChange.ProjectivePullback

@[expose] public section

/-! # Track B1: projectivity is stable under base change

For `f : X ⟶ S` with a closed immersion `i : X ⟶ ℙ^d_S` over `S` and any `g : T ⟶ S`, the
base change `X ×_S T ⟶ T` has the closed immersion `X ×_S T ⟶ ℙ^d_T` over `T` induced by `i`.
Here `ℙ^d_T ⟶ ℙ^d_S` is the base change of `g` (pasting of pullback squares over the terminal
scheme), and the square `X ×_S T, X, ℙ^d_T, ℙ^d_S` is a pullback, so closed immersions pass
along.
-/


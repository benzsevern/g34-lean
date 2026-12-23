module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4aReductionDefs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4aReductionSteps
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4aModelsHighLevel
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4aModelsSteps

/-! # The forget-frame covering at level at least three -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W

/-- At level at least three the forget-frame morphism of theta-type fine moduli is finite étale.
Source: FLT at `6e837e75`, `FramedPolarisedAbelianScheme.exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq`,
the level bound and frame action (checked against source). -/
theorem forgetFrame_finiteEtale_of_three_le {g N n : ℕ} (hn : 3 ≤ n) (δ : Fin g → ℕ)
    [∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i))) :
    forgetFrame_finiteEtale_target (n := n) δ e := by
  intro H πH ptH hH Hθ ι hιc _ _ hsep hιθ M πM pt hM _ _ _ κ hκ
  have hcomp : IsSeparated (κ.left ≫ πM) := by
    rw [show κ.left ≫ πM = ι ≫ πH from Over.w κ]
    exact hsep
  have : IsSeparated κ.left := IsSeparated.of_comp κ.left πM
  exact G34PaperModuliU4aModels.finiteEtale_of_affineModels κ.left
    (G34PaperModuliU4aModelsHighLevel.forgetFrame_affineFiniteEtaleModels_for_flt e hn hH ι hιc hιθ hM κ hκ)

/-- At level at least three the forget-frame map on complex points is a surjective covering
along which continuous lifts of holomorphic maps are holomorphic.
Source: SGA 1 (1971), Exposé XII, Proposition 3.1 and §5, citation not checked against the text;
`forgetFrame_analyticCovering_of_finiteEtale`. -/
theorem forgetFrame_analyticCovering_of_three_le {g N n : ℕ} (hn : 3 ≤ n) (δ : Fin g → ℕ)
    [∀ i, NeZero (δ i)] (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i))) :
    forgetFrame_analyticCovering_target (n := n) δ e :=
  forgetFrame_analyticCovering_of_finiteEtale (forgetFrame_finiteEtale_of_three_le hn δ e)

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W

end

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.forgetFrame_finiteEtale_of_three_le
#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliA2W.forgetFrame_analyticCovering_of_three_le

module

public import HodgeLean.Foundations.Program.G34Native.SingularRelativeCochainLift

@[expose] public section

/-! # Descending supported ambient cochains to the relative-chain quotient -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeLean.Foundations.Program.G34Native

/-- A cochain vanishing on the subspace chains descends to an actual cochain
on the repository's relative singular chain complex, in every degree.
Source: Hatcher, Algebraic Topology, §3.1, relative singular cochains. -/
theorem singular_relative_cochain_of_vanishing
    (R : Type) [CommRing R] (P : TopPair) (n : ℕ)
    (φ : Simplicial.Cochain R (TopCat.toSSet.obj P.fst) n)
    (hA : φ.comp (((chainPairFunctor R).obj P).hom.f n).hom = 0) :
    ∃ ψ : RelativeCochain R P n, relativeCochainToAbsolute R P n ψ = φ := by
  have hz : ((chainPairFunctor R).obj P).hom.f n ≫ ModuleCat.ofHom φ = 0 := by
    apply ModuleCat.hom_ext
    exact hA
  let S := CokernelCofork.ofπ (ModuleCat.ofHom φ) hz
  let d := (relativeChainProjectionComponentIsCokernelForCap R P n).desc S
  refine ⟨d.hom, ?_⟩
  exact congrArg ModuleCat.Hom.hom
    ((Cofork.IsColimit.π_desc
      (relativeChainProjectionComponentIsCokernelForCap R P n) (t := S)).trans
      (CokernelCofork.π_ofπ _ _ _))

end HodgeLean.Foundations.Program.G34Native

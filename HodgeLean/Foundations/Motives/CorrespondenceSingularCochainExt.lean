module

public import HodgeLean.Foundations.Library.Singular.Cup

@[expose] public section

/-! # Extensionality of actual singular cochains on simplex chains
-/
noncomputable section
open CategoryTheory AlgebraicTopology.Simplicial
open scoped Simplicial
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Values on simplex chains determine an actual singular cochain. -/
theorem singularCochain_ext_simplex (R : Type) [CommRing R] (Y : TopCat.{0}) (n : ℕ)
    (a b : Cochain R (TopCat.toSSet.obj Y) n)
    (h : ∀ σ : (TopCat.toSSet.obj Y) _⦋n⦌, a (chainOfSimplex R σ) = b (chainOfSimplex R σ)) : a = b := by
  have hc : ModuleCat.ofHom a = ModuleCat.ofHom b := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    have hi : ((TopCat.toSSet.obj Y).ιChainComplex (R := ModuleCat.of R R) σ).hom r =
        r • chainOfSimplex R σ := by
      rw [chainOfSimplex, ← map_smul]
      simp
    change a (((TopCat.toSSet.obj Y).ιChainComplex (R := ModuleCat.of R R) σ).hom r) =
      b (((TopCat.toSSet.obj Y).ιChainComplex (R := ModuleCat.of R R) σ).hom r)
    rw [hi, map_smul, map_smul, h]
  exact congrArg ModuleCat.Hom.hom hc

end HodgeLean.Foundations.Motives

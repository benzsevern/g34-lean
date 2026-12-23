module

public import HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberProofs

/-! Acyclic models and the Alexander–Whitney comparison for the diagonal of
the external tensor of cosimplicial field modules. -/

public section

open AlgebraicTopology.AlternatingCofaceMapComplex (obj)
open CategoryTheory HomologicalComplex
open scoped MonoidalCategory Simplicial

namespace HodgeLean.Foundations.Library.Cosimplicial

universe u

/-- Assemble the natural null homotopy from the compatible diagonal simplex fillers.
Source: Weibel, *An Introduction to Homological Algebra* (1994), §8.5.1
(checked against source; standard simplex model formulation). -/
theorem simplexModel_diagonal_nullHomotopic (k : Type u) [Field k] :
    DiagonalNullHomotopies k :=
  simplexModel_diagonal_nullHomotopic_aux k

/-- Construct compatible fillers on the standard bidegree generators and
extend them to a natural null homotopy on the total tensor chains.
Source: Weibel, *An Introduction to Homological Algebra* (1994), §8.5.1
(checked against source; standard simplex model formulation). -/
theorem simplexModel_tensor_nullHomotopic (k : Type u) [Field k] :
    TensorNullHomotopies k :=
  simplexModel_tensor_nullHomotopic_aux k

/-- Evaluate simplex-model chain maps and homotopies on two cosimplicial
modules. The specified Alexander–Whitney components determine the forward map.
Source: Weibel, *An Introduction to Homological Algebra* (1994), §8.5.1
and §8.5.4 (checked against source; cosimplicial external tensor version). -/
theorem cosimplicial_alexanderWhitney_homotopyEquiv {k : Type u} [Field k]
    (F G : CosimplicialObject (ModuleCat.{u} k))
    (hDiagonal : DiagonalNullHomotopies k) (hTensor : TensorNullHomotopies k) :
    ∃ e : HomotopyEquiv (tensorObj (obj F) (obj G)) (obj (F ⊗ G)),
      ∀ a b : ℕ, ιTensorObj (obj F) (obj G) a b (a + b) rfl ≫ e.hom.f (a + b) =
        F.map (frontSimplexMap a b) ⊗ₘ G.map (backSimplexMap a b) :=
  cosimplicial_alexanderWhitney_homotopyEquiv_aux F G hDiagonal hTensor

#print axioms simplexModel_diagonal_nullHomotopic
#print axioms simplexModel_tensor_nullHomotopic
#print axioms cosimplicial_alexanderWhitney_homotopyEquiv

end HodgeLean.Foundations.Library.Cosimplicial

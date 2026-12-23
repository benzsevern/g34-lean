module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafEulerChar
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafOfModules
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Invertible.Invertible
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorPowers
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.KrullDimension

import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_eulerChar_ofModules_eq_of_iso
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_exists_polynomial_forall_eulerChar_tensor_tensorPow_eq_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_isCoherent_ofModules_of_locallyTrivial
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_isQuasicoherent_ofModules_of_locallyTrivial

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeLean.Foundations.Library.Hilbert.AmpleFibreEulerProofs

/-- One polynomial in the original exponent gives the Euler values of all the tensor powers.
Source: Fermat's Last Theorem Lean project (2026), commit 6e837e75,
theorem `OModulePresheaf.exists_polynomial_forall_eulerChar_tensor_tensorPow_eq_monoidalV2`
(checked against the port). -/
theorem ampleFibreEulerPolynomial_aux {k : Type} [Field k] {Z : Scheme.{0}}
    (p : Z ⟶ Spec (.of k)) [IsProper p] (K : Z.OrderedAffineCover)
    (L : Z.Modules) (hL : L.IsInvertible)
    (d : ℕ) (hd : topologicalKrullDim Z ≤ d) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ d ∧
      ∀ m : ℕ, ((OModulePresheaf.ofModules p (L.tensorPow m)).eulerChar K : ℚ) =
        P.eval (m : ℚ) := by
  let A := 𝟙_ Z.Modules
  let Y : TopologicalSpace.Closeds Z := ⊤
  have hA := (Scheme.Modules.isInvertible_unit Z).exists_trivialization
  have hc := OModulePresheaf.isCoherent_ofModules_of_locallyTrivial p A hA
  have hq := OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial p A hA
  have hY : (OModulePresheaf.ofModules p A).SupportedIn Y := by
    intro U hU
    have he : (U.1 : Set Z) = ∅ := by
      simpa only [Y, TopologicalSpace.Closeds.coe_top, Set.inter_univ] using hU
    have hb : U.1 = ⊥ := SetLike.coe_injective he
    letI : Subsingleton Γ(Z, U.1) := by rw [hb]; infer_instance
    refine ⟨fun x y => ?_⟩
    have hzero : (1 : Γ(Z, U.1)) = 0 := Subsingleton.elim _ _
    rw [← one_smul Γ(Z, U.1) x, ← one_smul Γ(Z, U.1) y, hzero, zero_smul, zero_smul]
  have hdY : topologicalKrullDim Y ≤ d :=
    (Topology.IsInducing.topologicalKrullDim_le
      (Topology.IsEmbedding.subtypeVal.isInducing)).trans hd
  obtain ⟨P, hdeg, hP⟩ :=
    OModulePresheaf.exists_polynomial_forall_eulerChar_tensor_tensorPow_eq_monoidalV2
      p K A hc hq Y hY d hdY L hL.exists_trivialization
  refine ⟨P, hdeg, fun m => ?_⟩
  have he := OModulePresheaf.eulerChar_ofModules_eq_of_iso p
    (A ⊗ L.tensorPow m) (L.tensorPow m) (λ_ (L.tensorPow m)) K
  rw [← he]
  exact hP m

#print axioms ampleFibreEulerPolynomial_aux

end HodgeLean.Foundations.Library.Hilbert.AmpleFibreEulerProofs

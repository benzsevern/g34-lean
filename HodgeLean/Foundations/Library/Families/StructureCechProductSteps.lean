module

public import HodgeLean.Foundations.Library.Families.StructureCechProductStepsProofs

/-! # External products and degree-one generation on affine Čech covers

The steps give the external cup formulas, projection generation on a rectangular
cover, and transfer of generation across affine covers. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace HodgeLean.Foundations.Library.Families.StructureCechProduct

/-- For two maps over an affine base, refined pullback and multiplication by a pulled-back
global section define the two degree-one external products.
Source: Stacks Project (2026), Lemma 36.23.1 (Tag 0FLQ). -/
theorem structureCechProduct_externalCups {S X Y P : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (g : Y ⟶ S) (p : P ⟶ X) (q : P ⟶ Y) (hbase : p ≫ f = q ≫ g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (M : P.OrderedAffineCover)
    (left : M.ι → K.ι) (right : M.ι → L.ι)
    (hleft : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (left a))
    (hright : ∀ a, M.U a ≤ q ⁻¹ᵁ L.U (right a)) :
    StructureCechExternalCups f g p q K L M left right hleft hright :=
  structureCechProduct_externalCups_aux f g p q hbase K L M left right hleft hright

/-- On the rectangular affine cover of a fiber product, universal degree zero on the
factors gives generation by the sum of the two projections.
Source: Stacks Project (2026), Lemmas 36.23.1 and 36.32.6 (Tags 0FLQ and 0E0L). -/
theorem structureCechProduct_rectangular_decomposition {S X Y P : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (g : Y ⟶ S) [Flat f] [Flat g] [IsSeparated f] [IsSeparated g]
    (p : P ⟶ X) (q : P ⟶ Y) (sq : IsPullback p q f g)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (N : P.OrderedAffineCover)
    (index : N.ι ≃ K.ι × L.ι)
    (hchart : ∀ a, N.U a = p ⁻¹ᵁ K.U (index a).1 ⊓ q ⁻¹ᵁ L.U (index a).2)
    (hf : ∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd f t).appTop)
    (hg : ∀ {T : Scheme.{u}} (t : T ⟶ S), Function.Bijective (pullback.snd g t).appTop) :
    StructureCechProjectionGeneration p q K L N (fun a => (index a).1) (fun a => (index a).2)
      (fun a => (hchart a).le.trans inf_le_left) (fun a => (hchart a).le.trans inf_le_right) :=
  structureCechProduct_rectangular_decomposition_aux f g p q sq K L N index hchart hf hg

/-- When two affine covers refine both preimage covers, generation by projection
cocycles on one cover implies generation on the other.
Source: Stacks Project (2026), Lemmas 20.11.2 and 20.24.1 (Tags 01EQ and 02FU). -/
theorem structureCechProjectionGeneration_transfer {X Y P : Scheme.{u}} (p : P ⟶ X) (q : P ⟶ Y)
    (K : X.OrderedAffineCover) (L : Y.OrderedAffineCover) (N M : P.OrderedAffineCover)
    (leftN : N.ι → K.ι) (rightN : N.ι → L.ι)
    (hleftN : ∀ a, N.U a ≤ p ⁻¹ᵁ K.U (leftN a))
    (hrightN : ∀ a, N.U a ≤ q ⁻¹ᵁ L.U (rightN a))
    (leftM : M.ι → K.ι) (rightM : M.ι → L.ι)
    (hleftM : ∀ a, M.U a ≤ p ⁻¹ᵁ K.U (leftM a))
    (hrightM : ∀ a, M.U a ≤ q ⁻¹ᵁ L.U (rightM a))
    (comparison : StructureCechAffineH1Comparison.{u})
    (generation : StructureCechProjectionGeneration p q K L N leftN rightN hleftN hrightN) :
    StructureCechProjectionGeneration p q K L M leftM rightM hleftM hrightM :=
  structureCechProjectionGeneration_transfer_aux p q K L N M leftN rightN hleftN hrightN leftM rightM hleftM hrightM
    comparison generation

#print axioms structureCechProduct_externalCups
#print axioms structureCechProduct_rectangular_decomposition
#print axioms structureCechProjectionGeneration_transfer

end HodgeLean.Foundations.Library.Families.StructureCechProduct

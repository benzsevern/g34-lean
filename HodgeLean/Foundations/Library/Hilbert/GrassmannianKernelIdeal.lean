module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianKernelIdealProofs

/-! # The evaluated ideal over the degree Grassmannian

Implication from evaluation of the tautological degree kernel over the complex
projective-space product to naturality of its coefficient ideal. Flatness and
the fixed-polynomial stratum are subsequent inputs.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Curves.Picard.Families (productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- Pulling back the evaluated ideal is evaluation at the composite parameter map.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §5, proof of Theorem 5.2, property (F). -/
theorem grassmannianKernelIdeal_pullback
    {n d k : ℕ} {H T : Over (Spec ↧ℂ)}
    [IsLocallyNoetherian H.left] [IsLocallyNoetherian T.left]
    (hd : 0 < d)
    (i : H ⟶ projectiveDegreeGrassmannian n d k) (f : T ⟶ H) :
    (grassmannianLocusDegreeIdeal i).comap (productMap (degreeProjectiveSpace n) f) =
      grassmannianLocusDegreeIdeal (f ≫ i) :=
  GrassmannianKernelIdealProofs.grassmannianKernelIdeal_pullback_aux hd i f

example {n d k : ℕ} {H : Over (Spec ↧ℂ)} [IsLocallyNoetherian H.left]
    (hd : 0 < d) (i : H ⟶ projectiveDegreeGrassmannian n d k) :
    (grassmannianLocusDegreeIdeal i).comap (productMap (degreeProjectiveSpace n) (𝟙 H)) =
      grassmannianLocusDegreeIdeal i := by
  simpa only [Category.id_comp] using grassmannianKernelIdeal_pullback hd i (𝟙 H)

#print axioms grassmannianKernelIdeal_pullback

end HodgeLean.Foundations.Library.Hilbert

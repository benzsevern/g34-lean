module

public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianScheme
public import HodgeLean.Ported.FLT.Definitions.Def_CerednikDrinfeld_QMModuli
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawTranslate
public import HodgeLean.Ported.FLT.Definitions.Def_GoodReductionJacobian_RelativeGroupLawKernel
import HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerFibresProofs

/-! # Geometric torsion of a closed polarization stabilizer

The fibrewise degree and the inherited group law imply annihilation on the universal
point of every geometric fibre.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open GoodReductionJacobian NeronModelInfra CerednikDrinfeld.QM

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerFibres

/-- The geometric stabilizer maps into the multiplication kernel. The factorization
takes place on the whole fibre scheme, including its infinitesimal points.
Source: Mumford, *Abelian Varieties* (1970), §23, Riemann–Roch theorem, for the degree.
Source: Tate and Oort, *Group schemes of prime order* (1970), §1, pp. 4–5, for rank annihilation. -/
public theorem geometric_stabilizer_factors_through_d_sq_torsion
    {g d n : ℕ} {B : Type}
    [CommRing B] [IsNoetherianRing B] (X : PolarisedAbelianScheme g d n B)
    {K : Scheme.{0}} (i : K ⟶ X.A) (hi : IsClosedImmersion i)
    (hrep : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of B))
      (x : SchemeHomOver t X.f),
      (∃ j : T ⟶ K, j ≫ i = x.1) ↔ X.L.IsInStabilizer X.pol t x)
    {k : Type} [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of B)) :
    ∃ j : pullback (i ≫ X.f) s ⟶ X.L.schemeKer (d ^ 2),
      j ≫ pullback.fst (X.L.schemeNsmul (d ^ 2)) (X.L.one (𝟙 (Spec (CommRingCat.of B)))).1 =
        pullback.fst (i ≫ X.f) s ≫ i :=
  geometric_stabilizer_factors_through_d_sq_torsion_aux X i hi hrep s

#print axioms geometric_stabilizer_factors_through_d_sq_torsion

end HodgeLean.Foundations.Library.Families.RelativeAbelianStabilizerFibres

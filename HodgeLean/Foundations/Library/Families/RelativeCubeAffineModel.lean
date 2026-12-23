module

public import HodgeLean.Foundations.Library.Families.RelativeCubeTrivializationDefs
public import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIDefs
import HodgeLean.Foundations.Library.Families.RelativeCubeAffineModelProofs

/-! # Finite-stage descent and pullback comparisons for the relative cube

Implications from finite-presentation descent over a Noetherian coefficient
ring, base change of the group law, and cartesian comparisons on each
projection of the triple product. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeCubeAffineModel

set_option maxHeartbeats 400000 in
/-- An abelian scheme and an invertible line over `Spec R` come from a common
finite-type stage over the Noetherian coefficient ring. The stage projection
induces a monoid homomorphism on points over every test scheme.
Source: Lan (2021), §1.3, Remark 1.3.1.2 and Theorem 1.3.1.3 (checked against source). -/
public theorem exists_fg_abelian_line_model {K R : Type u} [CommRing K] [IsNoetherianRing K]
    [CommRing R] [Algebra K R] (A : RelativeAbelianScheme (Spec (CommRingCat.of R)))
    {L : A.total.left.Modules} (hL : L.IsInvertible) :
    ∃ (R₀ : Subalgebra K R) (_ : R₀.FG),
      let δ := Spec.map (CommRingCat.ofHom R₀.val.toRingHom)
      ∃ (A₀ : RelativeAbelianScheme (Spec (CommRingCat.of ↥R₀)))
        (L₀ : A₀.total.left.Modules) (_ : L₀.IsInvertible) (q : A.total.left ⟶ A₀.total.left),
        IsPullback q A.total.hom A₀.total.hom δ ∧
        Nonempty ((Scheme.Modules.pullback q).obj L₀ ≅ L) ∧
        ∃ push : ∀ Y : Over (Spec (CommRingCat.of R)),
            (Y ⟶ A.total) →* ((Over.map δ).obj Y ⟶ A₀.total),
          ∀ (Y : Over (Spec (CommRingCat.of R))) (b : Y ⟶ A.total),
            (push Y b).left = b.left ≫ q :=
  exists_fg_abelian_line_model_aux (K := K) A hL

#print axioms exists_fg_abelian_line_model

set_option maxHeartbeats 400000 in
/-- Restriction along a map of test schemes over `g` lifts points to the
base-changed abelian scheme. The lift preserves multiplication and the identity,
and the first pullback projection recovers the restricted point.
Source: Mathlib v4.36.0, `CategoryTheory.Over.mapPullbackAdj` and
`CategoryTheory.Functor.map_mul` (checked against source). -/
public theorem exists_baseChange_pointMonoidHom {S T : Scheme.{u}} (g : T ⟶ S)
    (A : RelativeAbelianScheme S) {U : Over S} {W : Over T} (i : W.left ⟶ U.left)
    (hi : i ≫ U.hom = W.hom ≫ g) :
    ∃ point : (U ⟶ A.total) →* (W ⟶ (b1_baseChange A g).total),
      ∀ a : U ⟶ A.total, (point a).left ≫ pullback.fst A.total.hom g = i ≫ a.left :=
  exists_baseChange_pointMonoidHom_aux g A i hi

#print axioms exists_baseChange_pointMonoidHom

set_option maxHeartbeats 400000 in
/-- Two cartesian comparisons of a common family induce a cartesian comparison
on the triple products when all three coordinates agree.
Source: Mathlib v4.36.0, `CategoryTheory.IsPullback.lift` and
`CategoryTheory.Over.isPullback_of_binaryFan_isLimit` (checked against source). -/
public theorem isPullback_triple_of_cartesian_projections {S T S₀ : Scheme.{u}}
    {g : T ⟶ S} {δ : T ⟶ S₀} {A : Over S} {B W : Over T} {A₀ : Over S₀}
    {q : B.left ⟶ A.left} {q₀ : B.left ⟶ A₀.left}
    (hq : IsPullback q B.hom A.hom g) (hq₀ : IsPullback q₀ B.hom A₀.hom δ)
    {i : W.left ⟶ ((A ⨯ A) ⨯ A).left}
    (hi : IsPullback i W.hom ((A ⨯ A) ⨯ A).hom g)
    (p : (Over.map δ).obj W ⟶ (A₀ ⨯ A₀) ⨯ A₀)
    (b₁ b₂ b₃ : W ⟶ B)
    (h₁ : b₁.left ≫ q = i ≫ (prod.fst ≫ prod.fst : (A ⨯ A) ⨯ A ⟶ A).left)
    (h₂ : b₂.left ≫ q = i ≫ (prod.fst ≫ prod.snd : (A ⨯ A) ⨯ A ⟶ A).left)
    (h₃ : b₃.left ≫ q = i ≫ (prod.snd : (A ⨯ A) ⨯ A ⟶ A).left)
    (h₀₁ : b₁.left ≫ q₀ = (p ≫ (prod.fst ≫ prod.fst)).left)
    (h₀₂ : b₂.left ≫ q₀ = (p ≫ (prod.fst ≫ prod.snd)).left)
    (h₀₃ : b₃.left ≫ q₀ = (p ≫ prod.snd).left) :
    IsPullback p.left W.hom ((A₀ ⨯ A₀) ⨯ A₀).hom δ :=
  isPullback_triple_of_cartesian_projections_aux hq hq₀ hi p b₁ b₂ b₃ h₁ h₂ h₃ h₀₁ h₀₂ h₀₃

#print axioms isPullback_triple_of_cartesian_projections

end HodgeLean.Foundations.Library.Families.RelativeCubeAffineModel

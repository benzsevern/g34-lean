module

public import HodgeLean.Foundations.Library.Hilbert.RelativeGrassmannianQuotientProofs
import HodgeLean.Foundations.Algebraic.GrassmannianSheafUniv

/-! # Universal free-sheaf quotient over a base

Implication from base change of the absolute Grassmannian to classification of
locally free quotients on schemes over the base. The fixed-polynomial locus and
its universal flat subscheme remain further geometric inputs.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Library.Hilbert

/-- The base-changed Grassmannian classifies relative rank-`k` quotients of
the free sheaf of rank `n`, via the canonical pullback of the absolute quotient.
Source: EGA I, §9.7.4–5; `f5_grassmannian_universalQuotient` and the
universal property of the scheme pullback. -/
theorem relativeGrassmannianUniversalQuotient
    (k n : ℕ) (S : Scheme.{0}) (s : S ⟶ Spec (CommRingCat.of ℤ)) :
    IsUniversalQuotientOver (G := f5_grassmannianOver k n S s) k n
      ((Scheme.Modules.pullback
        (Limits.pullback.snd s (f5_grassmannian k n).hom)).obj
        (f5sheaf_univQ k n))
      (f5sheaf_pb (Limits.pullback.snd s (f5_grassmannian k n).hom)
        (f5sheaf_univπ k n)) :=
  relativeGrassmannianUniversalQuotient_aux k n S s

example (k n : ℕ) (S : Scheme.{0}) (s : S ⟶ Spec (CommRingCat.of ℤ))
    (T : Over S) (F : T.left.Modules)
    (q : SheafOfModules.free (Fin n) ⟶ F)
    (hq : Epi q) (hF : f5_IsLocallyFreeOfRank k F) :
    ∃! g : T ⟶ f5_grassmannianOver k n S s,
      f5sheaf_QuotIso
        (f5sheaf_pb (g.left ≫ Limits.pullback.snd s (f5_grassmannian k n).hom)
          (f5sheaf_univπ k n)) q := by
  let p := Limits.pullback.snd s (f5_grassmannian k n).hom
  obtain ⟨g, hg, hunique⟩ :=
    (relativeGrassmannianUniversalQuotient k n S s).2.2 T F q hq hF
  refine ⟨g, (f5sheaf_pb_comp g.left p (f5sheaf_univπ k n)).trans hg, ?_⟩
  intro g' hg'
  exact hunique g' ((f5sheaf_pb_comp g'.left p (f5sheaf_univπ k n)).symm.trans hg')

end HodgeLean.Foundations.Library.Hilbert

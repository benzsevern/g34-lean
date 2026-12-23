module

public import HodgeLean.Foundations.Algebraic.GrassmannianDefs

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Foundations.Algebraic

namespace HodgeLean.Foundations.Library.Hilbert

/-- The relative classification property for a quotient of a free sheaf on an
(S)-scheme. The isomorphism must identify the quotient arrows.
Source: EGA I, §9.7.4–5; `f5_IsUniversalQuotient` in the slice over `S`. -/
def IsUniversalQuotientOver (k n : ℕ) {S : Scheme.{0}} {G : Over S}
    (Q : G.left.Modules) (π : SheafOfModules.free (Fin n) ⟶ Q) : Prop :=
  Epi π ∧ f5_IsLocallyFreeOfRank k Q ∧
    ∀ (T : Over S) (F : T.left.Modules)
      (q : SheafOfModules.free (Fin n) ⟶ F), Epi q → f5_IsLocallyFreeOfRank k F →
      ∃! g : T ⟶ G, ∃ e : (Scheme.Modules.pullback g.left).obj Q ≅ F,
        (f5_pullbackFreeIso g.left (Fin n)).inv ≫
          (Scheme.Modules.pullback g.left).map π ≫ e.hom = q

example (k n : ℕ) {S : Scheme.{0}} {G : Over S}
    (Q : G.left.Modules) (π : SheafOfModules.free (Fin n) ⟶ Q)
    (h : IsUniversalQuotientOver k n Q π) : Epi π :=
  h.1

end HodgeLean.Foundations.Library.Hilbert

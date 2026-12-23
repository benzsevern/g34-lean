module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductHolomorphic
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4aHomotopyCentre

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint

def a3b5_analyticProductHomeomorph {X Y : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (q : Y ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType p] [LocallyOfFiniteType q] :
    a3b4_an (pullback.fst p q ≫ p) ≃ₜ a3b4_an p × a3b4_an q :=
  (a3b4a_isHomeomorph_pair' (IsPullback.of_hasPullback p q) rfl pullback.condition.symm).homeomorph

set_option backward.isDefEq.respectTransparency false in

theorem a3b5_schemeProductChart_isHolChart {X Y : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (q : Y ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    {r s c d : ℕ}
    (e : OpenPartialHomeomorph (a3b4_an p) ((Fin r → ℂ) × (Fin c → ℂ)))
    (f : OpenPartialHomeomorph (a3b4_an q) ((Fin s → ℂ) × (Fin d → ℂ)))
    (he : a3b4_IsHolChart p e) (hf : a3b4_IsHolChart q f) :
    a3b4_IsHolChart (pullback.fst p q ≫ p)
      ((a3b5_analyticProductHomeomorph p q).toOpenPartialHomeomorph.trans (a3b5_productChart e f)) := by
  haveI : LocallyOfFiniteType (Over.mk p).hom := inferInstanceAs (LocallyOfFiniteType p)
  haveI : QuasiCompact (Over.mk p).hom := inferInstanceAs (QuasiCompact p)
  haveI : IsSeparated (Over.mk p).hom := inferInstanceAs (IsSeparated p)
  haveI : LocallyOfFiniteType (Over.mk q).hom := inferInstanceAs (LocallyOfFiniteType q)
  haveI : QuasiCompact (Over.mk q).hom := inferInstanceAs (QuasiCompact q)
  haveI : IsSeparated (Over.mk q).hom := inferInstanceAs (IsSeparated q)
  haveI : LocallyOfFiniteType (Over.mk (pullback.fst p q ≫ p)).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst p q ≫ p))
  haveI : QuasiCompact (Over.mk (pullback.fst p q ≫ p)).hom :=
    inferInstanceAs (QuasiCompact (pullback.fst p q ≫ p))
  haveI : IsSeparated (Over.mk (pullback.fst p q ≫ p)).hom :=
    inferInstanceAs (IsSeparated (pullback.fst p q ≫ p))
  exact a3b5_productChart_isHolChart (Over.mk p) (Over.mk q)
    (Over.mk (pullback.fst p q ≫ p)) (Over.homMk (pullback.fst p q) rfl)
    (Over.homMk (pullback.snd p q) pullback.condition.symm)
    (a3b5_analyticProductHomeomorph p q) (fun _ => rfl) e f he hf

#print axioms a3b5_schemeProductChart_isHolChart
#print axioms a3b5_analyticProductHomeomorph
end HodgeLean.Adapters

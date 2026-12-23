module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34RetainedCubicOrderedLevelProofs

/-! # G34 C1.3(b), B3 — relative ordered level

Implication from a pointed chart's good-locus data, the compared law and the ordered ambient
incidences to level sections on the finite étale kernel and their comparisons.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Foundations.Library.Families.PolarisedAbelianSchemeOfGrpObj (IsLevelBasis)

namespace HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

local notation "spec(" α ")" => Spec.map (CommRingCat.ofHom α)
local notation "test(" q ")" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom q))

set_option maxHeartbeats 400000 in
/-- The compared law on the retained chart has ordered level sections, with
their kernel, ambient and fibre equations.
Source: G34 v1.5, §2.1 (subsec:moduli), TeX line 150 (checked against source). -/
theorem retainedCubic_orderedLevel
    {S W : Type} [CommRing S] [Algebra ℂ S]
    {Y A : Scheme} (f : Y ⟶ Spec ↧S) (L : RelativeGroupLaw S f)
    (hc : L.IsCommutative) (hf : AbelianSchemePropertyBundle S f)
    (ι : Y ⟶ A) [IsClosedImmersion ι] (p : A ⟶ Spec ↧S) [IsSeparated p]
    (hι : ι ≫ p = f) (q : W → S →ₐ[ℂ] ℂ)
    (hdetect : ∀ r : S, (∀ w, q w r = 0) → r = 0)
    {d n : ℕ} (hn : 3 ≤ n) (F : W → PolarisedAbelianScheme 8 d n ℂ)
    (e : ∀ w, (F w).A ≅ pullback f (test(q w)))
    (e_over : ∀ w, (e w).hom ≫ pullback.snd f (test(q w)) = (F w).f)
    (hL : ∀ w, L.baseChange (test(q w)) = transportFibreLaw (F w).L (e w) (e_over w))
    (η : Fin 17 → SchemeHomOver (𝟙 (Spec ↧S)) p)
    (hη : ∀ w (l : Fin 16),
      ((F w).P l).1 ≫ (e w).hom ≫ pullback.fst f (test(q w)) ≫ ι = test(q w) ≫ (η l.succ).1) :
    IsFinite (L.schemeKerStr n) ∧ Etale (L.schemeKerStr n) ∧
      ∃ (Pker : Fin 16 → SchemeHomOver (𝟙 (Spec ↧S)) (L.schemeKerStr n))
        (P : Fin 16 → SchemeHomOver (𝟙 (Spec ↧S)) f),
        IsLevelBasis L 8 n P ∧
          ∀ l, (Pker l).1 ≫ pullback.fst (L.schemeNsmul n) (L.one (𝟙 _)).1 = (P l).1 ∧
            (P l).1 ≫ ι = (η l.succ).1 ∧
            ∀ w, ((F w).P l).1 ≫ (e w).hom ≫ pullback.fst f (test(q w)) =
              test(q w) ≫ (P l).1 :=
  G34RetainedCubicOrderedLevelProofs.retainedCubic_orderedLevel_aux f L hc hf ι p hι q hdetect hn F e e_over hL η hη

example (l : Fin 16) : l.succ ≠ (0 : Fin 17) := Fin.succ_ne_zero l

#print axioms retainedCubic_orderedLevel

end HodgeLean.Foundations.Program.G34Native.G34RetainedCubic

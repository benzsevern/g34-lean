module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcContinuityDefs
import HodgeLean.Foundations.Library.Families.RelativeTorusProduct
import HodgeLean.Foundations.Analytic.AnalytificationChowProjective
import Mathlib.Analysis.Convex.Contractible

/-! # Normalized product proof for the G34 cover

The marking is an implication from smoothness of the cover base, continuity of the lift,
and multiplicativity of the origin comparison.
-/

public section

open AlgebraicGeometry CategoryTheory
open HodgeLean.Papers (wtr_Domain wtr_domain_coe wtr_periodSet_convex wtr_zero_mem)
open HodgeLean.Foundations.Library.Families (relTorus_exists_normalizedIntegralProductMarking)
open HodgeLean.Foundations.Program (b1_complexFiber boundary_g34_universalFamily)
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.ProductProofs

local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : wtr_Domain 4)

theorem exists_normalizedMarkedProduct_of_originMonHom_aux
    {n : ℕ} {hn : 3 ≤ n} (C : Cover hn) [Smooth C.base.hom]
    (hq : Continuous C.lift)
    [IsMonHom (C.fibreIso origin).hom] :
    Nonempty (MarkedProduct C) := by
  have hconv : Convex ℝ (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)) := by
    rw [wtr_domain_coe]
    exact wtr_periodSet_convex 4
  letI : ContractibleSpace (wtr_Domain 4) := hconv.contractibleSpace ⟨0, wtr_zero_mem 4⟩
  have hP (m : wtr_Domain 4) : IsProjective (b1_complexFiber C.family (C.lift m)).total.hom := by
    let β := C.fibreIso m
    let e := (Over.forget (Spec (CommRingCat.of ℂ))).mapIso β
    have := e.isIso_hom
    have hpr := Analytic.AnalytificationChow_isProjective_comp_of_isClosedImmersion
      e.hom (boundary_g34_universalFamily.univ m).X.hom
    change IsProjective (β.hom.left ≫ (boundary_g34_universalFamily.univ m).X.hom) at hpr
    rwa [Over.w β.hom] at hpr
  obtain ⟨P, h₀, hmul⟩ := relTorus_exists_normalizedIntegralProductMarking
    C.base C.family C.lift hq origin hP _ (C.fibreIso origin)
  exact ⟨⟨hP, P, h₀, hmul⟩⟩

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwcContinuity.ProductProofs

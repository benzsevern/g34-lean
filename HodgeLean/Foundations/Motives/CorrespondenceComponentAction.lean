module

public import HodgeLean.Foundations.Motives.CorrespondenceActionLinear
public import HodgeLean.Foundations.Motives.CorrespondenceCycleRange

@[expose] public section

/-! # Component reduction for cohomological actions
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Cup with a fixed source input followed by integration is linear in the product class. -/
def componentActionLinear (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q c : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hd : p + c = q + nX) (a : HQ X (2 * p)) :
    HQ (gagam_product X Y) (2 * c) →ₗ[ℚ] HQ Y (2 * q) :=
  (integrationLinear (X := gagam_product X Y) (Y := Y)
    (CartesianMonoidalCategory.snd X Y) (nX + nY) nY (p + c) q hY hq
    (by omega)).comp
      ((cupProductOf (gagam_product X Y)).cup (by omega)
        (homPullback (X := X) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.fst X Y) (2 * p) a))

/-- The action depends on the correspondence through its realized product class. -/
theorem cohomAction_eq_componentAction (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q c : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hd : p + c = q + nX)
    (Γ : a3i_ChowTotal (gagam_product X Y).left) (a : HQ X (2 * p)) :
    cohomAction X Y nX nY p q c hq hd Γ a =
      componentActionLinear X Y nX nY p q c hY hq hd a
        (realize (gagam_product X Y) c Γ) := rfl

/-- Membership of every component action in a subspace implies membership for every correspondence. -/
theorem cohomAction_mem_of_componentAction_mem (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q c : ℕ) (hY : TopologicalSpace.dim Y.left = nY)
    (hq : q ≤ nY) (hd : p + c = q + nX) (a : HQ X (2 * p))
    (W : Submodule ℚ (HQ Y (2 * q)))
    (hW : ∀ (z : (gagam_product X Y).left) (hz : Order.coheight z = c),
      componentActionLinear X Y nX nY p q c hY hq hd a
        (cycleComponentSheafClass (gagam_product X Y) z hz) ∈ W)
    (Γ : a3i_ChowTotal (gagam_product X Y).left) :
    cohomAction X Y nX nY p q c hq hd Γ a ∈ W := by
  rw [cohomAction_eq_componentAction X Y nX nY p q c hY hq hd Γ a]
  have hle : algebraicCycleClassSpan (gagam_product X Y) c ≤
      W.comap (componentActionLinear X Y nX nY p q c hY hq hd a) := by
    unfold algebraicCycleClassSpan
    apply sSup_le
    rintro S ⟨z, hz, rfl⟩
    apply Submodule.span_le.mpr
    intro v hv
    obtain rfl := Set.mem_singleton_iff.mp hv
    exact hW z hz
  exact hle (realize_mem_span (gagam_product X Y) c Γ)

end HodgeLean.Foundations.Motives

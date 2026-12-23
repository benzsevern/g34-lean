module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionProductChart
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductHolomorphic

@[expose] public section

/-! # Original holomorphic product charts adapted to projection-normal slices -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint HodgeLean.Adapters
open HodgeLean.Foundations.Analytic
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Original holomorphic factor coordinates give the original holomorphic
product chart with target tangential and concatenated normal coordinates.
Source: Griffiths--Harris, Principles of Algebraic Geometry, §0.4. -/
theorem projectionProductChart_isHolChart (X Y Z : Over (Spec ↧ℂ))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (a : Z ⟶ X) (b : Z ⟶ Y)
    (H : ComplexPoint Z ≃ₜ ComplexPoint X × ComplexPoint Y)
    (hH : ∀ z, H z = (Point.map a z, Point.map b z))
    (n r c : ℕ) (l : OpenPartialHomeomorph (ComplexPoint X) (Fin n → ℂ))
    (hl : ∀ j, (f4_analytification X).IsHolFun (fun z : l.source => l z.1 j))
    (e : OpenPartialHomeomorph (ComplexPoint Y) ((Fin r → ℂ) × (Fin c → ℂ)))
    (he : a3b4_IsHolChart Y.hom e) :
    a3b4_IsHolChart Z.hom (H.toOpenPartialHomeomorph.trans (projectionProductChart n r c l e)) := by
  let E := H.toOpenPartialHomeomorph.trans (projectionProductChart n r c l e)
  have hX : E.source ⊆ Point.map a ⁻¹' l.source := by
    intro z hz
    have h : (H z).1 ∈ l.source := hz.2.1.1
    simpa only [hH, Set.mem_preimage] using h
  have hY : E.source ⊆ Point.map b ⁻¹' e.source := by
    intro z hz
    have h : (H z).2 ∈ e.source := hz.2.1.2
    simpa only [hH, Set.mem_preimage] using h
  constructor
  · intro j
    change (f4_analytification Z).IsHolFun (fun z : E.source => (e (H z).2).1 j)
    simp only [hH]
    exact anb_isHolFun_restrict _ hY
      ((f4_map_isHom b).2 e.source e.open_source (fun z => (e z.1).1 j) (he.1 j))
  · intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · change (f4_analytification Z).IsHolFun
        (fun z : E.source => Fin.append (l (H z).1) (e (H z).2).2 (Fin.castAdd c j))
      simp only [Fin.append_left, hH]
      exact anb_isHolFun_restrict _ hX
        ((f4_map_isHom a).2 l.source l.open_source (fun z => l z.1 j) (hl j))
    · change (f4_analytification Z).IsHolFun
        (fun z : E.source => Fin.append (l (H z).1) (e (H z).2).2 (Fin.natAdd n j))
      simp only [Fin.append_right, hH]
      exact anb_isHolFun_restrict _ hY
        ((f4_map_isHom b).2 e.source e.open_source (fun z => (e z.1).2 j) (he.2 j))

end HodgeLean.Foundations.Motives

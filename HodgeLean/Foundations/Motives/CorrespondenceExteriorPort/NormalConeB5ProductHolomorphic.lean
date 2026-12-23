module

public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5ProductCharts
public import HodgeLean.Foundations.Motives.CorrespondenceExteriorPort.NormalConeB5Charts

@[expose] public section

/-! # Exterior product normalization helpers
-/


noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations.Analytic

theorem a3b5_productChart_isHolChart (X Y Z : Over (Spec ↧ℂ))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (a : Z ⟶ X) (b : Z ⟶ Y)
    (H : ComplexPoint Z ≃ₜ ComplexPoint X × ComplexPoint Y)
    (hH : ∀ z, H z = (Point.map a z, Point.map b z))
    {r s c d : ℕ}
    (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin r → ℂ) × (Fin c → ℂ)))
    (f : OpenPartialHomeomorph (ComplexPoint Y) ((Fin s → ℂ) × (Fin d → ℂ)))
    (he : a3b4_IsHolChart X.hom e) (hf : a3b4_IsHolChart Y.hom f) :
    a3b4_IsHolChart Z.hom (H.toOpenPartialHomeomorph.trans (a3b5_productChart e f)) := by
  let E := H.toOpenPartialHomeomorph.trans (a3b5_productChart e f)
  have hX : E.source ⊆ Point.map a ⁻¹' e.source := by
    intro z hz
    have h : (H z).1 ∈ e.source := hz.2.1.1
    simpa only [hH, Set.mem_preimage] using h
  have hY : E.source ⊆ Point.map b ⁻¹' f.source := by
    intro z hz
    have h : (H z).2 ∈ f.source := hz.2.1.2
    simpa only [hH, Set.mem_preimage] using h
  constructor
  · intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · change (f4_analytification Z).IsHolFun
        (fun z : E.source => Fin.append (e (H z).1).1 (f (H z).2).1 (Fin.castAdd s j))
      simp only [Fin.append_left, hH]
      exact anb_isHolFun_restrict _ hX
        ((f4_map_isHom a).2 e.source e.open_source (fun z => (e z.1).1 j) (he.1 j))
    · change (f4_analytification Z).IsHolFun
        (fun z : E.source => Fin.append (e (H z).1).1 (f (H z).2).1 (Fin.natAdd r j))
      simp only [Fin.append_right, hH]
      exact anb_isHolFun_restrict _ hY
        ((f4_map_isHom b).2 f.source f.open_source (fun z => (f z.1).1 j) (hf.1 j))
  · intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · change (f4_analytification Z).IsHolFun
        (fun z : E.source => Fin.append (e (H z).1).2 (f (H z).2).2 (Fin.castAdd d j))
      simp only [Fin.append_left, hH]
      exact anb_isHolFun_restrict _ hX
        ((f4_map_isHom a).2 e.source e.open_source (fun z => (e z.1).2 j) (he.2 j))
    · change (f4_analytification Z).IsHolFun
        (fun z : E.source => Fin.append (e (H z).1).2 (f (H z).2).2 (Fin.natAdd c j))
      simp only [Fin.append_right, hH]
      exact anb_isHolFun_restrict _ hY
        ((f4_map_isHom b).2 f.source f.open_source (fun z => (f z.1).2 j) (hf.2 j))

#print axioms a3b5_productChart_isHolChart
end HodgeLean.Adapters

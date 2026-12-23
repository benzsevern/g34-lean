module

public import HodgeLean.Foundations.Motives.CorrespondenceComponentSupportFibreEquiv
public import HodgeLean.Foundations.Motives.CorrespondenceOpenRestrictionFibreEquiv

@[expose] public section

/-! # Actual open component-cover fibres in the original ambient support -/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original two open restrictions of a component morphism retain an
actual equivalence with the original ambient supported fibre.
Source: Fulton, Intersection Theory, §1.4; Hartshorne, Algebraic Geometry, II.3. -/
def componentOpenSupportComplexFibreEquiv
    {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (w : X.left)
    (h : a2r_component X w ⟶ a2r_component Y (f.left w))
    (hcomm : h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left)
    (V : (a2r_component Y (f.left w)).left.Opens) (U : V.toScheme.Opens)
    (g : openScheme (openScheme (a2r_component X w) (h.left ⁻¹ᵁ V))
          ((h.left ∣_ V) ⁻¹ᵁ U) ⟶ openScheme (openScheme (a2r_component Y (f.left w)) V) U)
    (hg : g.left = ((h.left ∣_ V) ∣_ U))
    (y : ComplexPoint (openScheme (openScheme (a2r_component Y (f.left w)) V) U)) :
    (Point.map g) ⁻¹' ({y} : Set (ComplexPoint (openScheme (openScheme (a2r_component Y (f.left w)) V) U))) ≃
      {z : ComplexPoint X | z ∈ cycleComponentSupport X w ∧ Point.map f z =
        cycleComponentMap Y (f.left w)
          (Point.map (openInclusion (a2r_component Y (f.left w)) V)
            (Point.map (openInclusion (openScheme (a2r_component Y (f.left w)) V) U) y))} := by
  let A := a2r_component X w
  let D := a2r_component Y (f.left w)
  let AV := openScheme A (h.left ⁻¹ᵁ V)
  let DV := openScheme D V
  let hV : AV ⟶ DV := Over.homMk (h.left ∣_ V) (by
    change (h.left ∣_ V) ≫ (V.ι ≫ D.hom) = (h.left ⁻¹ᵁ V).ι ≫ A.hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w h])
  have hVcomm : hV ≫ openInclusion D V = openInclusion A (h.left ⁻¹ᵁ V) ≫ h := by
    apply Over.OverMorphism.ext
    exact morphismRestrict_ι h.left V
  have hgcomm : g ≫ openInclusion DV U = openInclusion AV (hV.left ⁻¹ᵁ U) ≫ hV := by
    apply Over.OverMorphism.ext
    change g.left ≫ U.ι = (hV.left ⁻¹ᵁ U).ι ≫ hV.left
    rw [hg]
    exact morphismRestrict_ι (h.left ∣_ V) U
  exact (openRestrictionComplexFibreEquiv hV U g hgcomm y).trans
    ((openRestrictionComplexFibreEquiv h V hV hVcomm (Point.map (openInclusion DV U) y)).trans
      (componentSupportComplexFibreEquiv f w h hcomm
        (Point.map (openInclusion D V) (Point.map (openInclusion DV U) y))))

end HodgeLean.Foundations.Motives

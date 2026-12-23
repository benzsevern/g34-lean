module

public import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionOverlap
import HodgeLean.Adapters.KleimanSubmersionLocal
import HodgeLean.Foundations.Library.Families.PointDerivationLift

/-! # Gluing holomorphic section maps into a line completion -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open Opposite TopologicalSpace
open scoped Manifold ContDiff
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne

namespace HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  {L : Line X.left} [(splitModule L).IsQuasicoherent]

set_option maxHeartbeats 400000 in
/-- With the algebraic finite charts and their overlap formula, the local maps defined by an
analytic section agree and give a holomorphic map into the completion over the base.
Source: Serre, GAGA (1956), §2, nos. 7 and 9, and §3, no. 20, Proposition 16. -/
theorem holomorphicSectionOfFiniteCharts
    [IsIntegral (completion X L).left] [Smooth (completion X L).hom]
    (s : ((analytifyModules X).obj L.module).val.obj (op ⊤))
    (hfinite : ∀ U : X.left.affineOpens, finiteOpen L ⊓ ((projection X L).left ⁻¹ᵁ
      (U : X.left.Opens)) = finiteChartOpen L U)
    (hbij : ∀ i : AffineFrame L, Function.Bijective (chartPolynomialMap i))
    (hoverlap : ∀ i j : AffineFrame L,
      let V : X.left.Opens := (i.base : X.left.Opens) ⊓ j.base
      let W := finiteChartOpen L i.base ⊓ finiteChartOpen L j.base
      ∃ hW : W ≤ (projection X L).left ⁻¹ᵁ V,
        ((completion X L).left.presheaf.map (homOfLE inf_le_right).op)
          (fibreCoordinate j) =
        ((projection X L).left.appLE V W hW)
          (L.frameCover.cocycle.value i.center j.center V
            (inf_le_left.trans i.subordinate) (inf_le_right.trans j.subordinate)) *
        ((completion X L).left.presheaf.map (homOfLE inf_le_left).op)
          (fibreCoordinate i)) :
    ∃ F : ComplexPoint X → ComplexPoint (completion X L),
      ContMDiff 𝓘(ℂ, Fin (dim X.left) → ℂ) 𝓘(ℂ, Fin (dim (completion X L).left) → ℂ) ω F ∧
      (∀ x, Point.map (projection X L) (F x) = x) ∧
      (∀ (i : AffineFrame L) (x : analyticOpen X i.base),
        (F x.val).underlying ∈ finiteChartOpen L i.base ∧
        Point.evaluate (finiteChartOpen L i.base) (fibreCoordinate i) (F x.val) =
          analyticCoefficient i s x) := by
  have hagree (i j : AffineFrame L) (x : analyticOpen X ((i.base : X.left.Opens) ⊓ j.base)) :
      let xi : analyticOpen X i.base := ⟨x.val, x.property.1⟩
      let xj : analyticOpen X j.base := ⟨x.val, x.property.2⟩
      finiteChartPoint i (hbij i) xi (analyticCoefficient i s xi) =
        finiteChartPoint j (hbij j) xj (analyticCoefficient j s xj) := by
    let xi : analyticOpen X i.base := ⟨x.val, x.property.1⟩
    let xj : analyticOpen X j.base := ⟨x.val, x.property.2⟩
    let z := finiteChartPoint i (hbij i) xi (analyticCoefficient i s xi)
    let V : X.left.Opens := (i.base : X.left.Opens) ⊓ j.base
    let W := finiteChartOpen L i.base ⊓ finiteChartOpen L j.base
    let g := L.frameCover.cocycle.value i.center j.center V
      (inf_le_left.trans i.subordinate) (inf_le_right.trans j.subordinate)
    have hz := finiteChartPoint_spec i (hbij i) xi (analyticCoefficient i s xi)
    have hzbase : (projection X L).left z.underlying = x.val.underlying :=
      (Point.underlying_map _ _).symm.trans (congrArg Point.underlying hz.1)
    have hzj : z.underlying ∈ finiteChartOpen L j.base := by
      rw [← hfinite j.base]
      refine ⟨le_iSup (fun U : X.left.affineOpens ↦ finiteChartOpen L U) i.base hz.2.1, ?_⟩
      change (projection X L).left z.underlying ∈ (j.base : X.left.Opens)
      rw [hzbase]
      exact x.property.2
    have hzW : z ∈ Point.overOpen W := ⟨hz.2.1, hzj⟩
    obtain ⟨hW, hchange⟩ := hoverlap i j
    refine eq_finiteChartPoint j (hbij j) xj (analyticCoefficient j s xj) z hzj hz.1 ?_
    calc
      Point.evaluate (finiteChartOpen L j.base) (fibreCoordinate j) z =
          Point.evaluate W (((completion X L).left.presheaf.map (homOfLE inf_le_right).op)
            (fibreCoordinate j)) z := Point.evaluate_res inf_le_right _ z hzW
      _ = Point.evaluate W (((projection X L).left.appLE V W hW) g *
            ((completion X L).left.presheaf.map (homOfLE inf_le_left).op) (fibreCoordinate i)) z :=
        congrArg (fun a : Γ((completion X L).left, W) ↦ Point.evaluate W a z) hchange
      _ = Point.evaluate V g x.val * analyticCoefficient i s xi := by
        rw [HodgeLean.Foundations.Library.Families.PointDerivationLift.evaluate_mul hzW,
          HodgeLean.Adapters.hc9k_evaluate_appLE (projection X L) V W hW g z hzW, hz.1,
          ← Point.evaluate_res inf_le_left (fibreCoordinate i) z hzW, hz.2.2]
      _ = analyticCoefficient j s xj := (analyticCoefficient_overlap i j s x).symm
  have hcover : ∀ x : ComplexPoint X, ∃ i : AffineFrame L, x ∈ analyticOpen X i.base := by
    intro x
    obtain ⟨c, hc⟩ := L.frameCover.covers x.underlying
    obtain ⟨U, hU, hx, hUc⟩ := (Opens.isBasis_iff_nbhd.mp X.left.isBasis_affineOpens) hc
    exact ⟨⟨c, ⟨U, hU⟩, hUc⟩, hx⟩
  choose i hi using hcover
  let F (x : ComplexPoint X) :=
    finiteChartPoint (i x) (hbij (i x)) ⟨x, hi x⟩ (analyticCoefficient (i x) s ⟨x, hi x⟩)
  have hlocal (j : AffineFrame L) (x : analyticOpen X j.base) :
      F x.val = finiteChartPoint j (hbij j) x (analyticCoefficient j s x) :=
    hagree (i x.val) j ⟨x.val, hi x.val, x.property⟩
  refine ⟨F, ?_, fun x ↦ (finiteChartPoint_spec (i x) (hbij (i x)) ⟨x, hi x⟩ _).1, ?_⟩
  · intro x
    exact (finiteChartPoint_contMDiffOn (i x) (hbij (i x)) s F (hlocal (i x)) x
      (hi x)).contMDiffAt ((analyticOpen X (i x).base).isOpen.mem_nhds (hi x))
  · intro j x
    rw [hlocal j x]
    exact (finiteChartPoint_spec j (hbij j) x (analyticCoefficient j s x)).2

end HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.holomorphicSectionOfFiniteCharts

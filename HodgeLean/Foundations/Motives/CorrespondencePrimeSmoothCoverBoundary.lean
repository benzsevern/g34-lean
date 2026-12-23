module

public import HodgeLean.Foundations.Motives.CorrespondencePrimeEtaleBoundary
public import HodgeLean.Foundations.Motives.CorrespondenceEtaleFibreRank
public import HodgeLean.Foundations.Program.SchoenCycleC1EtaleFibreHelpers

@[expose] public section

/-! # Smooth finite etale component covers with their ambient boundary
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every positive-degree proper prime has an actual analytic covering on
smooth component neighbourhoods, with fibre cardinality the original generic degree.
Source: Fulton, Intersection Theory, second edition, §1.4; finite etale
analytification and `s2e_c1_finite_etale_analytic_cover`. -/
theorem positive_degree_component_smooth_cover_off_boundary {X Y : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (w : X.left) (hdeg : 0 < a1p_degree f.left w) :
    ∃ h : a2r_component X w ⟶ a2r_component Y (f.left w),
      h.left ≫ cycleComponentι Y.left (f.left w) = cycleComponentι X.left w ≫ f.left ∧
      ∃ (V : (a2r_component Y (f.left w)).left.Opens) (U : V.toScheme.Opens),
        genericPoint (a2r_component Y (f.left w)).left ∈ V ∧
        (U : Set V.toScheme).Nonempty ∧
        ∃ g : openScheme (openScheme (a2r_component X w) (h.left ⁻¹ᵁ V))
              ((h.left ∣_ V) ⁻¹ᵁ U) ⟶
            openScheme (openScheme (a2r_component Y (f.left w)) V) U,
          g.left = ((h.left ∣_ V) ∣_ U) ∧ IsFinite g.left ∧ Etale g.left ∧
          Smooth (openScheme (openScheme (a2r_component X w) (h.left ⁻¹ᵁ V))
            ((h.left ∣_ V) ⁻¹ᵁ U)).hom ∧
          Smooth (openScheme (openScheme (a2r_component Y (f.left w)) V) U).hom ∧
          IsCoveringMap (Point.map g) ∧
          (∀ y, Nat.card ((Point.map g) ⁻¹' {y}) = a1p_degree f.left w) ∧
          ∃ B : Closeds Y.left, (B : Set Y.left) ⊆ closure ({f.left w} : Set Y.left) ∧
            f.left w ∉ B ∧
            ∀ y : cycleComponent Y.left (f.left w),
              cycleComponentι Y.left (f.left w) y ∉ B ↔ y ∈ V.ι ''ᵁ U := by
  obtain ⟨h, hcomm, V, U, hy, hV, hfin, hflat, hsmY, hsmX, hUne, hU, hfinU, hEtU, hrank, B₀, hB₀, hwB₀, heB₀⟩ :=
    positive_degree_component_finite_etale_off_boundary f w hdeg
  let XV := openScheme (a2r_component X w) (h.left ⁻¹ᵁ V)
  let YV := openScheme (a2r_component Y (f.left w)) V
  let gV : XV ⟶ YV := Over.homMk (h.left ∣_ V) (by
    change (h.left ∣_ V) ≫ (V.ι ≫ (a2r_component Y (f.left w)).hom) =
      (h.left ⁻¹ᵁ V).ι ≫ (a2r_component X w).hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w h])
  let A := openScheme XV (gV.left ⁻¹ᵁ U)
  let B := openScheme YV U
  let g : A ⟶ B := Over.homMk (gV.left ∣_ U) (by
    change (gV.left ∣_ U) ≫ (U.ι ≫ YV.hom) = (gV.left ⁻¹ᵁ U).ι ≫ XV.hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w gV])
  letI : Nonempty V := ⟨⟨_, hy⟩⟩
  letI : Nonempty YV.left := ⟨⟨_, hy⟩⟩
  letI : Nonempty U := hUne.to_subtype
  letI : Nonempty B.left := hUne.to_subtype
  letI : IsIntegral YV.left := isIntegral_of_isOpenImmersion V.ι
  letI : IsIntegral B.left := isIntegral_of_isOpenImmersion U.ι
  letI : Smooth YV.hom := hsmY
  letI : Smooth B.hom := by
    change Smooth (U.ι ≫ YV.hom)
    infer_instance
  letI : Smooth XV.hom := hsmX
  letI : Smooth A.hom := by
    change Smooth ((gV.left ⁻¹ᵁ U).ι ≫ XV.hom)
    infer_instance
  letI : IsAffine B.left := hU
  letI : IsFinite g.left := hfinU
  letI : Etale g.left := hEtU
  letI : IsAffine A.left := isAffine_of_isAffineHom g.left
  have hcover := (HodgeLean.Foundations.Program.s2e_c1_finite_etale_analytic_cover A B g).1
  refine ⟨h, hcomm, V, U, hy, hUne, g, rfl, hfinU, hEtU,
    inferInstanceAs (Smooth A.hom), inferInstanceAs (Smooth B.hom), hcover, ?_,
    B₀, hB₀, hwB₀, heB₀⟩
  intro y
  have hc := finite_etale_rank_eq_complex_fibre_card A B g y
  exact hc.symm.trans (hrank y.underlying)

end HodgeLean.Foundations.Motives

module

public import HodgeLean.Foundations.Program.G34Native.WeilPairingSimilarity
public import HodgeLean.Foundations.Program.G34Native.FactorIntersectionTransportProofs
public import HodgeLean.Foundations.Program.G34Native.SmoothCapIntersectionProofs

@[expose] public section

/-! # Polarized comparison for the fixed reflection factor of a retained cover

This comparison uses the actual factor and its inherited polarization. The
attachment hypotheses refer to characteristic maps on that same surface.
-/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations HodgeLean.Foundations.WeilHermitian
open HodgeLean.Foundations.Symplectic
namespace HodgeLean.Foundations.Program.G34Native

/-- Polarized singular-to-cellular comparison for the fixed reflection projector.
Source: G34 v1.5, Proposition 7.1 and Lemma 7.2; Looijenga,
Uniformization by Lauricella functions, §§1–2; Shimura,
Introduction to the Arithmetic Theory of Automorphic Functions, Ch. 8.
The rational scale includes the comparison of the complex orientation with
that of the supplied triangles; the two alternatives retain conjugation. -/
theorem reflection_factor_cellular_polarization_split
    (D : GaloisCurveCover PrintedReflectionGroup 20)
    (hN : g34h_Nielsen (fun j => printedMatrix (D.root j)))
    (F : hg8_DeltaMap D.root D.C) (hv : Function.Injective F.vert)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri)
    (hdeck : ∀ (h : PrintedReflectionGroup) ε,
      (⟨fun c : D.C => h • c, (D.holomorphic_action h).continuous⟩ : C(D.C, D.C)).comp
        (F.edge ε) = F.edge (hg2_actEdge h ε)) :
    let B := printedCurveFactor D
    let P := B.fiber D
    let hT := torusCohomology_cupProductOf P.X
    letI := hT.finite
    let E := polarizationForm hT (B.nondegenerate D)
    let J := ⟨P.W.J, P.W.J_sq⟩
    let H := weilHermitian E J
      (by simpa [E, polarizationForm] using
        (isRosatiSkew_iff_dualForm (B.nondegenerate D) P.W.J).1 (B.rosati D))
    ∃ c : ℚ, c ≠ 0 ∧
      ((∃ e : WithJ (HQ P.X 1) J ≃ₗ[ParabolicK]
          hg_eqH1 printedParabolicRepresentation D.root,
        ∀ x y, H x y = (c : ParabolicK) * ((QuadraticAlgebra.omega : ParabolicK) *
          hg4_cupH1 printedParabolicRepresentation D.root 1 (e x) (e y))) ∨
       (∃ e : WithJ (HQ P.X 1) J ≃ₗ⋆[ParabolicK]
          hg_eqH1 printedParabolicRepresentation D.root,
        ∀ x y, H x y = (c : ParabolicK) * star ((QuadraticAlgebra.omega : ParabolicK) *
          hg4_cupH1 printedParabolicRepresentation D.root 1 (e x) (e y)))) := by
  let B := printedCurveFactor D
  let P := B.fiber D
  let hT := torusCohomology_cupProductOf P.X
  letI := hT.finite
  let E := polarizationForm hT (B.nondegenerate D)
  let J : {j : Module.End ℚ (HQ P.X 1) // j ∘ₗ j = (-3 : ℚ) • LinearMap.id} :=
    ⟨P.W.J, P.W.J_sq⟩
  let H := weilHermitian E J
    (by simpa [E, polarizationForm] using
      (isRosatiSkew_iff_dualForm (B.nondegenerate D) P.W.J).1 (B.rosati D))
  let e : WithJ (HQ P.X 1) J ≃ₗ[ParabolicK]
      hg_eqH1 printedParabolicRepresentation D.root :=
    printedFactorCellularEquiv D hN F hv he ht hdeck
  suffices hform : ∃ c : ℚ, c ≠ 0 ∧
      ∀ x y, H x y = (c : ParabolicK) * ((QuadraticAlgebra.omega : ParabolicK) *
        hg4_cupH1 printedParabolicRepresentation D.root 1 (e x) (e y)) by
    obtain ⟨c, hc, hform⟩ := hform
    exact ⟨c, hc, Or.inl ⟨e, hform⟩⟩
  suffices hreal : ∃ c : ℚ, c ≠ 0 ∧
      ∀ x y : WithJ (HQ P.X 1) J,
        E (WithJ.equiv J x) (WithJ.equiv J y) =
          c * (hg4_cupH1 printedParabolicRepresentation D.root 1 (e x) (e y)).re by
    obtain ⟨c, hc, hreal⟩ := hreal
    refine ⟨c, hc, fun x y ↦ ?_⟩
    exact weilHermitian_similarity_of_re J E _
      (hg4_cupH1 printedParabolicRepresentation D.root 1) e.toLinearMap c hreal x y
  obtain ⟨hp, hg⟩ := printedMatrix_nielsen hN
  obtain ⟨c, hc, h⟩ := factor_intersection_transport_aux D (by decide) hp hg
    F hv he ht hdeck (fun P hP Q hQ w hw φ hφ z ↦
      smooth_cap_intersection_aux P hP Q hQ w hw φ hφ z)
  refine ⟨c, hc, fun x y ↦ ?_⟩
  have hh := h (e x) (e y)
  change E (WithJ.equiv J ((printedFactorCellularEquiv D hN F hv he ht hdeck).symm (e x)))
    (WithJ.equiv J ((printedFactorCellularEquiv D hN F hv he ht hdeck).symm (e y))) = _ at hh
  simpa only [show printedFactorCellularEquiv D hN F hv he ht hdeck = e from rfl,
    LinearEquiv.symm_apply_apply] using hh

#print axioms reflection_factor_cellular_polarization_split
end HodgeLean.Foundations.Program.G34Native

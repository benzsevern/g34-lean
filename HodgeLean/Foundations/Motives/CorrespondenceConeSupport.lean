module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4

@[expose] public section

/-! # Support detection for the diagonal cone coefficient cycle
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
universe u

/-- A section over an embedded base makes full inverse images of point closures distinguish base points. -/
theorem full_preimage_closure_injective_of_section {Y N P : Scheme.{u}}
    (π : N ⟶ P) (δ : Y ⟶ P) [IsClosedImmersion δ]
    (σ : Y ⟶ N) (hσ : σ ≫ π = δ) (y y' : Y)
    (h : π ⁻¹' closure {δ y} = π ⁻¹' closure {δ y'}) : y = y' := by
  have hpoint (z : Y) : π (σ z) = δ z := congrArg (fun f : Y ⟶ P => f z) hσ
  have hreflect (a b : Y)
      (hab : π ⁻¹' closure {δ a} = π ⁻¹' closure {δ b}) : a ⤳ b := by
    have hb : σ b ∈ π ⁻¹' closure {δ b} := by
      change π (σ b) ∈ closure {δ b}
      rw [hpoint]
      exact subset_closure rfl
    rw [← hab] at hb
    have hδ : δ a ⤳ δ b := specializes_iff_mem_closure.mpr (by
      simpa only [Set.mem_preimage, hpoint] using hb)
    exact δ.isClosedEmbedding.isInducing.specializes_iff.mp hδ
  exact ((hreflect y y' h).antisymm (hreflect y' y h.symm)).eq

/-- Full-preimage coefficients cannot create support outside the supplied base components. -/
theorem full_preimage_coefficient_support {Y N P : Scheme.{u}} {I : Type*}
    (π : N ⟶ P) (δ : Y ⟶ P) [IsClosedImmersion δ]
    (σ : Y ⟶ N) (hσ : σ ≫ π = δ) (ζ : I → Y)
    (C : AlgebraicCycle N ℚ) (γ : AlgebraicCycle Y ℚ)
    (hC : ∀ η, C η ≠ 0 → ∃ w : I, closure {η} = π ⁻¹' closure {δ (ζ w)})
    (hγ : ∀ y, γ y = a3b3_fullPreimageCoeff π C (δ y)) :
    ∀ y, γ y ≠ 0 → ∃ w : I, ζ w = y := by
  classical
  intro y hy
  rw [hγ] at hy
  unfold a3b3_fullPreimageCoeff at hy
  split_ifs at hy with hex
  · obtain ⟨w, hw⟩ := hC hex.choose hy
    have heq := full_preimage_closure_injective_of_section π δ σ hσ y (ζ w)
      (hex.choose_spec.symm.trans hw)
    exact ⟨w, heq.symm⟩
  · exact (hy rfl).elim

/-- The actual diagonal cone coefficient cycle is supported on intersection components. -/
theorem diagonal_cone_coefficient_support
    {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} [IsIntegral Y]
    [IsNoetherian Y] [Smooth p] [IsSeparated p]
    (D : A3b2Deformation k (pullback p p : Scheme.{u}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    (u v : Y) (hpr : a3i_MeetProperly Y u v)
    (DV : A3b2Deformation k (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (f : DV.M ⟶ D.M) (hf : IsClosedImmersion f)
    (hX : f ≫ D.toX = DV.toX ≫ (a3b3_productIdeal p u v).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine)
    (e : a3b2_zeroFibre D ⟶
      a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
        (a3b3_normalDiagram_coequifibered
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)))
    (he : ∀ U : (pullback p p : Scheme.{u}).affineOpens,
      ∃ g : ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ⟶
          Spec (CommRingCat.of (a3cc3_normalConeRing ((a3b3_diagonalIdeal p).ideal U))),
        g ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient ((a3b3_diagonalIdeal p).ideal U))) =
          a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom ∧
        ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).ι ≫ e =
          g ≫ Spec.map (CommRingCat.ofHom
              (a3b3_conormalToCone ((a3b3_diagonalIdeal p).ideal U))) ≫
            a3b3_normalChart (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
              (a3b3_normalDiagram_coequifibered
          (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)) U)
    (γ : AlgebraicCycle Y ℚ)
    (hγ : ∀ y : Y, γ y =
      a3b3_fullPreimageCoeff
        (a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
          (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)))
        (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
          (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{u})
            (a3b3_diagonalIdeal p) _))
        (pullback.diagonal p y)) :
    ∀ y : Y, γ y ≠ 0 → ∃ w : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme,
      closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
        irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme ∧
      (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w = y  := by
  classical
  obtain ⟨eT, heT, -⟩ := a3b3_tangentBundle_normalBundle p
  let π := a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)
    (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p))
  let σ := a3b4b_tangentZero p (a3b3_tangentDiagram_coequifibered p) ≫ eT.hom
  have hσ : σ ≫ π = pullback.diagonal p := by
    dsimp only [σ, π]
    rw [Category.assoc, heT, ← Category.assoc, a3b4b_tangentZero_proj, Category.id_comp]
  let I := {w : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme //
    closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme}
  let C := a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
    (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) _)
  let ζ : I → Y := fun w => (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w.1
  have hC : ∀ η, C η ≠ 0 → ∃ w : I, closure {η} = π ⁻¹' closure {pullback.diagonal p (ζ w)} := by
    intro η hη
    obtain ⟨w, hwc, hw⟩ := a3b3_coneCycle_support D u v hpr DV f hf hX hL e he η hη
    exact ⟨⟨w, hwc⟩, hw⟩
  have hsupp := full_preimage_coefficient_support π (pullback.diagonal p) σ hσ
    ζ C γ hC hγ
  intro y hy
  obtain ⟨w, hw⟩ := hsupp y hy
  exact ⟨w.1, w.2, hw⟩

end HodgeLean.Foundations.Motives

module

public import HodgeLean.Foundations.Motives.CorrespondenceIntersectionCycleIdentity

@[expose] public section

/-! # Diagonal specialization to the literal Serre intersection cycle
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Restricting a normalized product cycle class along the diagonal normalizes
the literal Serre intersection cycle, including every component coefficient. -/
theorem diagonal_intersection_cycle_normalized
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of ℂ)} [IsIntegral Y] [IsNoetherian Y] [Smooth p]
    [IsSeparated p] (u v : Y) (hpr : a3i_MeetProperly Y u v) (cV cW : ℕ)
    (hcV : Order.coheight u = cV) (hcW : Order.coheight v = cW)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an (pullback.fst p p ≫ p))
      (a3b4_cycleSupport (pullback.fst p p ≫ p)
        (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance))ᶜ) (2 * (cV + cW)))
    (hβ : a3b4_IsCycleClass (pullback.fst p p ≫ p)
      (a3b3_imageCycle (a3b3_productIdeal p u v).subschemeι inferInstance) (cV + cW) β) :
    ∃ h, a3b4_IsCycleClass p (a3i_intersectPrime Y u v) (cV + cW)
        (relativeCohomologyMap ℚ (2 * (cV + cW))
          (a3b4_supportPairMap
            (a3b4_anMap (q' := pullback.fst p p ≫ p) (pullback.diagonal p) (by simp))
            (a3b4_cycleSupport p (a3i_intersectPrime Y u v)) _ h) β) := by
  obtain ⟨D⟩ := a3b2_exists ℂ (pullback p p : Scheme.{0}) (pullback.fst p p ≫ p)
    (a3b3_diagonalIdeal p)
  obtain ⟨DV⟩ := a3b2_exists ℂ (a3b3_productIdeal p u v).subscheme
    ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
    ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι)
  obtain ⟨f, hf, hX, hL⟩ := a3b2_subvariety D (a3b3_productIdeal p u v) DV
  obtain ⟨e, -, -, he⟩ := a3b3_coneEmbedding D
  obtain ⟨eT, heT, -⟩ := a3b3_tangentBundle_normalBundle p
  obtain ⟨s, hs⟩ := a3b4_zeroSection eT heT
  have := (a3b4_total_smooth D).2.2
  have := (a3b4_normalBundle_finiteType (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p)
    (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p))).2
  obtain ⟨β₀, hβ₀⟩ := a3b4a_cycleClass_exists (a3b3_normalBundleProj (pullback p p : Scheme.{0})
      (a3b3_diagonalIdeal p) (a3b3_normalDiagram_coequifibered (pullback p p : Scheme.{0})
        (a3b3_diagonalIdeal p)) ≫ pullback.fst p p ≫ p)
    (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e)
      (a3b3_normalBundle_isNoetherian (pullback p p : Scheme.{0}) (a3b3_diagonalIdeal p) _))
    (cV + cW)
    (fun η hη => a3b4b_cone_coheight D u v hpr cV cW hcV hcW DV f hf hX hL e he η hη)
  obtain ⟨q, γ, d, -, hγ, -⟩ := a3b3_coneCycle_zeroSectionGysin D u v hpr DV f hf hX hL e he
  obtain ⟨h₀, hcl⟩ := a3b4_thom eT heT s hs _ γ (fun η hη => by
    obtain ⟨w, -, hw⟩ := a3b3_coneCycle_support D u v hpr DV f hf hX hL e he η hη
    exact ⟨_, hw⟩) hγ (cV + cW) β₀ hβ₀
  obtain ⟨h₁, h₂, heq⟩ := a3b4_specialization_eq D u v hpr cV cW hcV hcW DV f hf hX hL e he
    eT heT s hs γ hγ β hβ β₀ hβ₀
  have hcoeff : (∀ w : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme,
        closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
          irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme →
        γ ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) =
          a3i_serreMult Y ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) u v) := by
    intro w hw
    rw [hγ, (a3b3_fullPreimageCoeff_eq_diagonalEuler D u v hpr DV f hf hX hL e he w hw _ rfl).2
      _ le_rfl]
    unfold a3s_chi a3i_serreMult
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [a3b3_diagonalTor_length p u v _ j]
  have hsupp := diagonal_cone_coefficient_support D u v hpr DV f hf hX hL e he γ hγ
  have hident := intersection_cycle_eq_of_component_coefficients Y u v γ hcoeff hsupp
  subst γ
  refine ⟨h₁, ?_⟩
  rw [heq]
  exact hcl

end HodgeLean.Foundations.Motives

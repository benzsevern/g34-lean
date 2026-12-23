module

public import HodgeLean.Foundations.Motives.CorrespondenceHypersurfaceNormalization
public import HodgeLean.Adapters.NormalConeB4aGysinClass
public import HodgeLean.Adapters.NormalConeB4aDefs
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4aHomotopy
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4aHomotopyCentre
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4aChart
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4aThom
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4aTransport

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular

theorem a3b4a_cycleClass_exists
    {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of ℂ)) [Smooth q] [QuasiCompact q]
    [IsSeparated q] (γ : AlgebraicCycle Z ℚ) (c : ℕ)
    (hc : ∀ ξ ∈ γ.support, (c : ℕ∞) ≤ Order.coheight ξ) :
    ∃ β, a3b4_IsCycleClass q γ c β := by
  exact a3b4a_cycleClass_exists_of_codimension q γ c hc

theorem a3b4a_cycleClass_unique
    {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of ℂ)) [Smooth q] [QuasiCompact q]
    [IsSeparated q] (γ : AlgebraicCycle Z ℚ) (c : ℕ)
    (hc : ∀ ξ ∈ γ.support, (c : ℕ∞) ≤ Order.coheight ξ)
    (β β' : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q) (a3b4_cycleSupport q γ)ᶜ)
      (2 * c))
    (hβ : a3b4_IsCycleClass q γ c β) (hβ' : a3b4_IsCycleClass q γ c β') :
    β = β' := by
  exact a3b4a_cycleClass_unique_of_regularBoundary q γ c hc
    (a3b4a_classRegularBoundary q γ c) (a3b4a_classRegularBoundary_le q γ c)
    (a3b4a_classRegularBoundary_coheight q γ c hc)
    (a3b4a_classRegularBoundary_charts q γ c hc) β β' hβ hβ'

theorem a3b4a_hypersurfaceGysin
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} [IsNoetherian Z]
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q)
    (i : K ⟶ Z) (hi : IsClosedImmersion i) (hK : K ⟶ a3b2_line ℂ) (hiK : i ≫ h = hK)
    (hflat : Flat hK) (c : ℕ)
    (hc : ∀ ξ ∈ (a3b3_imageCycle i inferInstance).support, (c : ℕ∞) ≤ Order.coheight ξ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q)
      (a3b4_cycleSupport q (a3b3_imageCycle i inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q (a3b3_imageCycle i inferInstance) c β) (s : ℂ) :
    ∃ hS, a3b4_IsCycleClass (pullback.fst h (a3b2_point ℂ s) ≫ q)
      (a3b3_imageCycle (a3b4a_fibreMap i h hK hiK s) (a3b4a_fibre_isNoetherian h s)) c
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap (a3b4_anMap (q' := q) (pullback.fst h (a3b2_point ℂ s)) rfl)
          _ _ hS) β) := by
  exact ⟨_, HodgeLean.Foundations.Motives.hypersurface_fibre_cycle_normalized
    h hq i hi hK hiK hflat c hc β hβ s⟩

theorem a3b4a_homotopy_invariance
    {X Y : TopPair.{0}} {f g : X ⟶ Y} (H : TopPair.Homotopy f g) (n : ℕ) :
    relativeCohomologyMap ℚ n f = relativeCohomologyMap ℚ n g :=
  a3b4a_relativeCohomologyMap_congr_homotopy H n

theorem a3b4a_centreFamily_product
    {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of ℂ)} [LocallyOfFiniteType p]
    (I : X.IdealSheafData)
    (DI : A3b2Deformation ℂ I.subscheme (I.subschemeι ≫ p) (I.comap I.subschemeι)) :
    IsHomeomorph (fun z : a3b4_an (DI.toX ≫ I.subschemeι ≫ p) =>
      (a3b4_anMap (q' := I.subschemeι ≫ p) DI.toX rfl z,
        a3b4a_lineCoord (a3b4_anMap (q' := a3b2_lineToBase ℂ) DI.toLine DI.w.symm z))) :=
  a3b4a_centreFamily_isHomeomorph I DI

theorem a3b4a_flatteningChart
    {E S : Scheme.{0}} (pS : S ⟶ Spec (CommRingCat.of ℂ)) (π : E ⟶ S)
    [LocallyOfFiniteType pS] [QuasiCompact pS] [IsSeparated pS]
    [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π]
    (r : ℕ) (hπ : a3b3_IsVectorBundle π r) {a c : ℕ}
    (e : OpenPartialHomeomorph (ComplexPoint (Over.mk pS)) ((Fin a → ℂ) × (Fin c → ℂ)))
    (he : a3b4_IsHolChart pS e) (x : ComplexPoint (Over.mk pS)) (hx : x ∈ e.source) :
    ∃ (W : Set (ComplexPoint (Over.mk pS)))
      (E' : OpenPartialHomeomorph (ComplexPoint (Over.mk (π ≫ pS)))
        ((Fin (a + r) → ℂ) × (Fin c → ℂ))),
      IsOpen W ∧ x ∈ W ∧ W ⊆ e.source ∧ a3b4_IsHolChart (π ≫ pS) E' ∧
        ∀ z : ComplexPoint (Over.mk (π ≫ pS)), a3b4_anMap (q' := pS) π rfl z ∈ W →
          z ∈ E'.source ∧ (E' z).2 = (e (a3b4_anMap (q' := pS) π rfl z)).2 :=
  a3b4a_flatteningChart_of_isVectorBundle pS π r hπ e he x hx

theorem a3b4a_thomNaturality
    {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {r r' c : ℕ}
    (e : OpenPartialHomeomorph M ((Fin r → ℂ) × (Fin c → ℂ)))
    (e' : OpenPartialHomeomorph M' ((Fin r' → ℂ) × (Fin c → ℂ)))
    (S : Set M) (S' : Set M') (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (hS' : ∀ y ∈ e'.source, y ∈ S' ↔ (e' y).2 = 0) (F : C(M, M'))
    (W : Set M) (W' : Set M') (hW : W ⊆ e.source) (hW' : W' ⊆ e'.source)
    (hFW : ∀ y ∈ W, F y ∈ W') (hF : ∀ y ∈ W, (e' (F y)).2 = (e y).2) :
    ∃ h, relativeCohomologyMap ℚ (2 * c) (a3b4a_restrictPairMap F W S W' S' hFW h)
        (chartNormalProjectionCoclass (Fin r' → ℂ) c e' S' hS' W' hW') =
      chartNormalProjectionCoclass (Fin r → ℂ) c e S hS W hW :=
  a3b4a_thomNaturality_of e e' S S' hS hS' F W W' hW hW' hFW hF

theorem a3b4a_transport
    {Z Z' K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} {q' : Z' ⟶ Spec (CommRingCat.of ℂ)}
    [IsNoetherian Z] [IsNoetherian Z'] [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    [LocallyOfFiniteType q'] [QuasiCompact q'] [IsSeparated q']
    (φ : Z ≅ Z') (hφ : φ.hom ≫ q' = q) (j : K ⟶ Z) (c : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q')
      (a3b4_cycleSupport q' (a3b3_imageCycle (j ≫ φ.hom) inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q' (a3b3_imageCycle (j ≫ φ.hom) inferInstance) c β) :
    ∃ h, a3b4_IsCycleClass q (a3b3_imageCycle j inferInstance) c
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap (a3b4_anMap (q' := q') φ.hom hφ) _ _ h) β) :=
  a3b4a_transport_of φ hφ j c β hβ

end HodgeLean.Adapters

module

public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4aTransportCycle
public import HodgeLean.Foundations.Motives.CorrespondenceNormalConePort.NormalConeB4aThom

@[expose] public section

/-! # Normal-cone specialization helpers
-/

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry AlgebraicTopology.Singular
open HodgeLean.Foundations.Analytic

theorem a3b4a_isHolFun_congr_set {X : Type} [TopologicalSpace X] (S : an_ReducedSpace X)
    {U V : Set X} (hUV : U = V) (g : U → ℂ) (hg : S.IsHolFun g) :
    S.IsHolFun (fun x : V => g ⟨x.1, hUV ▸ x.2⟩) := by
  subst hUV
  exact hg

theorem a3b4a_isHolChart_transport {Z Z' : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    {q' : Z' ⟶ Spec (CommRingCat.of ℂ)} [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    [LocallyOfFiniteType q'] [QuasiCompact q'] [IsSeparated q'] (φ : Z ≅ Z')
    (hφ : φ.hom ≫ q' = q) {r c : ℕ}
    (e : OpenPartialHomeomorph (ComplexPoint (Over.mk q)) ((Fin r → ℂ) × (Fin c → ℂ)))
    (he : a3b4_IsHolChart q e) :
    a3b4_IsHolChart q' ((a3b4a_anHomeomorph φ hφ).symm.transOpenPartialHomeomorph e) := by
  have : LocallyOfFiniteType (Over.mk q).hom := ‹LocallyOfFiniteType q›
  have : QuasiCompact (Over.mk q).hom := ‹QuasiCompact q›
  have : IsSeparated (Over.mk q).hom := ‹IsSeparated q›
  have : LocallyOfFiniteType (Over.mk q').hom := ‹LocallyOfFiniteType q'›
  have : QuasiCompact (Over.mk q').hom := ‹QuasiCompact q'›
  have : IsSeparated (Over.mk q').hom := ‹IsSeparated q'›
  have hmap := (f4_map_isHom (Over.homMk φ.inv (a3b4a_iso_inv_comp φ hφ) :
    Over.mk q' ⟶ Over.mk q)).2 e.source e.open_source
  exact ⟨fun j => hmap _ (he.1 j), fun j => hmap _ (he.2 j)⟩

theorem a3b4a_transport_of
    {Z Z' K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)} {q' : Z' ⟶ Spec (CommRingCat.of ℂ)}
    [IsNoetherian Z] [IsNoetherian Z'] [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    [LocallyOfFiniteType q'] [QuasiCompact q'] [IsSeparated q']
    (φ : Z ≅ Z') (hφ : φ.hom ≫ q' = q) (j : K ⟶ Z) (c : ℕ)
    (β : RelativeCohomology ℚ (TopPair.ofSubset (X := a3b4_an q')
      (a3b4_cycleSupport q' (a3b3_imageCycle (j ≫ φ.hom) inferInstance))ᶜ) (2 * c))
    (hβ : a3b4_IsCycleClass q' (a3b3_imageCycle (j ≫ φ.hom) inferInstance) c β) :
    ∃ h, a3b4_IsCycleClass q (a3b3_imageCycle j inferInstance) c
      (relativeCohomologyMap ℚ (2 * c)
        (a3b4_supportPairMap (a3b4_anMap (q' := q') φ.hom hφ) _ _ h) β) := by
  set γ := a3b3_imageCycle j inferInstance
  set γ' := a3b3_imageCycle (j ≫ φ.hom) inferInstance
  have hγ : ∀ w, γ' (φ.hom w) = γ w := a3b4a_imageCycle_iso_apply φ j
  set Φ := a3b4a_anHomeomorph φ hφ
  have hsupp := a3b4a_anHomeomorph_mem_cycleSupport φ hφ γ γ' hγ
  refine ⟨fun x hx => (hsupp x).1 hx, ?_⟩
  intro r e hS x hxe hxS hhol
  set e' := Φ.symm.transOpenPartialHomeomorph e
  have hS' : ∀ y ∈ e'.source, y ∈ a3b4_cycleSupport q' γ' ↔ (e' y).2 = 0 := by
    intro y hy
    have hy' : Φ (Φ.symm y) = y := Φ.apply_symm_apply y
    rw [← hy', hsupp, hy']
    exact hS _ hy
  have hxe' : Φ x ∈ e'.source := by
    change Φ.symm (Φ x) ∈ e.source
    rwa [Φ.symm_apply_apply]
  obtain ⟨W', hW', hW'o, hxW', heq⟩ := hβ r e' hS' (Φ x) hxe' ((hsupp x).2 hxS)
    (a3b4a_isHolChart_transport φ hφ e hhol)
  have hW : Φ ⁻¹' W' ⊆ e.source := fun y hy => by
    have := hW' hy
    change Φ.symm (Φ y) ∈ e.source at this
    rwa [Φ.symm_apply_apply] at this
  have hF : ∀ y ∈ Φ ⁻¹' W', (e' ((a3b4_anMap φ.hom hφ).hom y)).2 = (e y).2 := fun y _ => by
    change (e (Φ.symm (Φ y))).2 = (e y).2
    rw [Φ.symm_apply_apply]
  obtain ⟨h', hthom⟩ := a3b4a_thomNaturality_of e e' (a3b4_cycleSupport q γ)
    (a3b4_cycleSupport q' γ') hS hS' (a3b4_anMap φ.hom hφ).hom (Φ ⁻¹' W') W' hW hW'
    (fun y hy => hy) hF
  refine ⟨Φ ⁻¹' W', hW, hW'o.preimage Φ.continuous, hxW', ?_⟩
  have hcomp : a3b4_neighborhoodPairMap (Φ ⁻¹' W') (a3b4_cycleSupport q γ) ≫
      a3b4_supportPairMap (a3b4_anMap (q' := q') φ.hom hφ) _ _ (fun x hx => (hsupp x).1 hx) =
      a3b4a_restrictPairMap (a3b4_anMap φ.hom hφ).hom (Φ ⁻¹' W') (a3b4_cycleSupport q γ) W'
        (a3b4_cycleSupport q' γ') (fun y hy => hy) h' ≫
        a3b4_neighborhoodPairMap W' (a3b4_cycleSupport q' γ') := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext y
      rfl
    · ext y
      rfl
  rw [← LinearMap.comp_apply, ← relativeCohomologyMap_comp, hcomp, relativeCohomologyMap_comp,
    LinearMap.comp_apply, heq, map_smul, hthom,
    a3b4a_anHomeomorph_multiplicity φ hφ γ γ' hγ x]

end HodgeLean.Adapters

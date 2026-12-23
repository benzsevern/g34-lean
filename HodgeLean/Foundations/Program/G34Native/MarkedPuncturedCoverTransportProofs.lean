module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPuncturedCoverTransportDefs
public import Mathlib.Topology.Homotopy.Lifting

/-! Proofs for endpoint maps over the given configuration chart. -/
@[expose] public section

noncomputable section
open HodgeLean.Foundations.Library.Hurwitz unitInterval

namespace HodgeLean.Foundations.Program.G34Native

theorem punctured_cover_maps_of_total_covering_aux
    {B G : Type} [TopologicalSpace B] [Group G] {r : ℕ}
    {D : B → GaloisCurveCover G r} {b₀ b : B}
    (F : TopologicalCoverFamily D) (hF : IsCoveringMap (puncturedConfigurationMap F))
    (T : CoverConfigurationTrivialization D b₀) (p : Path b₀ b) :
    ∃ Φ : C((D b₀).puncturedSurface, (D b).puncturedSurface),
      (∀ (g : G) z, Φ (g • z) = g • Φ z) ∧
      ∀ z, (D b).puncturedMap (Φ z) = T.move b ((D b₀).puncturedMap z) := by
  let E := {z : F.Total // F.sphere z ∈ (D (F.projection z)).puncturedBase}
  have fibre_mem (c : B) (z : (D c).puncturedSurface) :
      F.sphere (F.fibre c z).val ∈ (D (F.projection (F.fibre c z).val)).puncturedBase := by
    rw [(F.fibre c z).property, F.sphere_fibre]
    exact z.property
  let includeFibre (c : B) : C((D c).puncturedSurface, E) :=
    ⟨fun z ↦ ⟨(F.fibre c z).val, fibre_mem c z⟩,
      (continuous_subtype_val.comp ((F.fibre c).continuous.comp
        continuous_subtype_val)).subtype_mk (fibre_mem c)⟩
  have include_config (c : B) (z : (D c).puncturedSurface) :
      puncturedConfigurationMap F (includeFibre c z) =
        puncturedCoverConfigurationFibre D c ((D c).puncturedMap z) := by
    apply Subtype.ext
    exact Prod.ext (F.fibre c z).property (F.sphere_fibre c z)
  have map_continuous : Continuous (D b₀).puncturedMap := by
    have hs := F.continuous_sphere.comp
      (continuous_subtype_val.comp (includeFibre b₀).continuous)
    have hm : Continuous (fun z : (D b₀).puncturedSurface ↦ (D b₀).map z.val) :=
      hs.congr (fun z ↦ F.sphere_fibre b₀ z.val)
    exact hm.subtype_mk (fun z ↦ z.property)
  let A : C(I × (D b₀).puncturedSurface, PuncturedCoverConfiguration D) :=
    ⟨fun q ↦ T.chart (p q.1, (D b₀).puncturedMap q.2),
      T.chart.continuous.comp ((p.continuous.comp continuous_fst).prodMk
        (map_continuous.comp continuous_snd))⟩
  have initial (z : (D b₀).puncturedSurface) :
      A (0, z) = puncturedConfigurationMap F (includeFibre b₀ z) := by
    change T.chart (p 0, (D b₀).puncturedMap z) = _
    rw [p.source, T.chart_fibre, T.move_reference, include_config]
  let L := hF.liftHomotopy A (includeFibre b₀) initial
  have lifts (t : I) (z : (D b₀).puncturedSurface) :
      puncturedConfigurationMap F (L (t, z)) = T.chart (p t, (D b₀).puncturedMap z) :=
    congrFun (hF.liftHomotopy_lifts A (includeFibre b₀) initial) (t, z)
  have lift_zero (z : (D b₀).puncturedSurface) : L (0, z) = includeFibre b₀ z :=
    hF.liftHomotopy_zero A (includeFibre b₀) initial z
  have endpoint (z : (D b₀).puncturedSurface) :
      puncturedConfigurationMap F (L (1, z)) =
        puncturedCoverConfigurationFibre D b (T.move b ((D b₀).puncturedMap z)) := by
    rw [lifts, p.target, T.chart_fibre]
  have deck_coordinates (g : G) (x : F.Total) :
      F.projection (F.deck g x) = F.projection x ∧ F.sphere (F.deck g x) = F.sphere x := by
    let c := F.projection x
    obtain ⟨y, hy⟩ := (F.fibre c).surjective (⟨x, rfl⟩ : {w // F.projection w = c})
    have hy' : (F.fibre c y).val = x := congrArg Subtype.val hy
    rw [← hy', F.deck_fibre]
    exact ⟨(F.fibre c (g • y)).property.trans (F.fibre c y).property.symm,
      (F.sphere_fibre c (g • y)).trans
        (((D c).galois.1 g y).trans (F.sphere_fibre c y).symm)⟩
  have deck_mem (g : G) (x : E) :
      F.sphere (F.deck g x.val) ∈ (D (F.projection (F.deck g x.val))).puncturedBase := by
    rw [(deck_coordinates g x.val).1, (deck_coordinates g x.val).2]
    exact x.property
  let deckE (g : G) : C(E, E) :=
    ⟨fun x ↦ ⟨F.deck g x.val, deck_mem g x⟩,
      ((F.deck g).continuous.comp continuous_subtype_val).subtype_mk (deck_mem g)⟩
  have deck_config (g : G) (x : E) :
      puncturedConfigurationMap F (deckE g x) = puncturedConfigurationMap F x := by
    apply Subtype.ext
    exact Prod.ext (deck_coordinates g x.val).1 (deck_coordinates g x.val).2
  have lift_equivariant (g : G) (z : (D b₀).puncturedSurface) :
      L (1, g • z) = deckE g (L (1, z)) := by
    have hproj : (D b₀).puncturedMap (g • z) = (D b₀).puncturedMap z :=
      Subtype.ext ((D b₀).galois.1 g z.val)
    have heq := hF.eq_of_comp_eq
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      ((deckE g).continuous.comp (L.continuous.comp (continuous_id.prodMk continuous_const)))
      (g₁ := fun t : I ↦ L (t, g • z)) (g₂ := fun t : I ↦ deckE g (L (t, z)))
      (by
        funext t
        change puncturedConfigurationMap F (L (t, g • z)) =
          puncturedConfigurationMap F (deckE g (L (t, z)))
        rw [deck_config, lifts, lifts, hproj])
      0 (by
        rw [lift_zero, lift_zero]
        exact Subtype.ext (F.deck_fibre g b₀ z.val).symm)
    exact congrFun heq 1
  have endpoint_parameter (z : (D b₀).puncturedSurface) :
      F.projection (L (1, z)).val = b :=
    congrArg (fun q : PuncturedCoverConfiguration D ↦ q.val.1) (endpoint z)
  let endFibre : C((D b₀).puncturedSurface, {x // F.projection x = b}) :=
    ⟨fun z ↦ ⟨(L (1, z)).val, endpoint_parameter z⟩,
      (continuous_subtype_val.comp (L.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk endpoint_parameter⟩
  let endPoint (z : (D b₀).puncturedSurface) := (F.fibre b).symm (endFibre z)
  have fibre_endpoint (z : (D b₀).puncturedSurface) :
      (F.fibre b (endPoint z)).val = (L (1, z)).val :=
    congrArg Subtype.val ((F.fibre b).apply_symm_apply (endFibre z))
  have endpoint_map (z : (D b₀).puncturedSurface) :
      (D b).map (endPoint z) = (T.move b ((D b₀).puncturedMap z)).val := by
    rw [← F.sphere_fibre, fibre_endpoint]
    exact congrArg (fun q : PuncturedCoverConfiguration D ↦ q.val.2) (endpoint z)
  have endpoint_mem (z : (D b₀).puncturedSurface) :
      (D b).map (endPoint z) ∈ (D b).puncturedBase := by
    rw [endpoint_map]
    exact (T.move b ((D b₀).puncturedMap z)).property
  let Φ : C((D b₀).puncturedSurface, (D b).puncturedSurface) :=
    ⟨fun z ↦ ⟨endPoint z, endpoint_mem z⟩,
      ((F.fibre b).symm.continuous.comp endFibre.continuous).subtype_mk endpoint_mem⟩
  refine ⟨Φ, ?_, fun z ↦ Subtype.ext (endpoint_map z)⟩
  intro g z
  apply Subtype.ext
  change endPoint (g • z) = g • endPoint z
  apply (F.fibre b).injective
  apply Subtype.ext
  rw [fibre_endpoint, ← F.deck_fibre, fibre_endpoint]
  exact congrArg Subtype.val (lift_equivariant g z)

#print axioms punctured_cover_maps_of_total_covering_aux

end HodgeLean.Foundations.Program.G34Native

module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2PieceGeneration
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2GermLifts

@[expose] public section

/-! # Reformulated bridge of A3-B4a: coordinates through a point of a smooth piece

Let `P` be smooth of relative dimension `n` over `ℂ`, mapped to a closed subscheme `K` of `Z` by
an immersion that is an open embedding on underlying spaces. At every complex point `x` of `P`
there are sections `g` of `𝒪_Z` on an affine open neighbourhood, vanishing at the image of `x`,
whose germs generate the maximal ideal of `𝒪_{K,x}` modulo the nilradical; and `dim 𝒪_{K,x} = n`.
They are lifts of the coordinates of a holomorphic chart of `P(ℂ)` given by regular functions.
Source: Serre, *Géométrie algébrique et géométrie analytique*, §2; Hartshorne, *Algebraic
Geometry*, §II.3 and Theorem II.8.17. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory AlgebraicGeometry IsLocalRing Point Topology Filter

/-- Coordinates through a point of a smooth piece. -/
theorem a3b4g_piece_point_coordinates
    {Z K : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    (i : K ⟶ Z) [IsClosedImmersion i] {Q : K ⟶ Spec (CommRingCat.of ℂ)} (hQ : i ≫ q = Q)
    (P : Over (Spec (CommRingCat.of ℂ))) {n : ℕ}
    [SmoothOfRelativeDimension n P.hom] [LocallyOfFiniteType P.hom]
    (ψ : P ⟶ Over.mk Q) [IsImmersion ψ.left] (hψ : IsOpenEmbedding ψ.left.base)
    (x : ComplexPoint P) :
    ∃ (U : Z.Opens) (_ : IsAffineOpen U) (hw : i.base (Point.map ψ x).underlying ∈ U)
      (g : Fin n → Γ(Z, U)),
      (∀ k, Point.evaluate (X := Over.mk q) U (g k)
        (Point.map (Over.homMk i hQ : Over.mk Q ⟶ Over.mk q) (Point.map ψ x)) = 0) ∧
      ringKrullDim (K.presheaf.stalk (Point.map ψ x).underlying) = n ∧
      a3b4g_sliceIdeal q i U g 0 (Point.map ψ x).underlying hw ⊔
          nilradical (K.presheaf.stalk (Point.map ψ x).underlying) =
        maximalIdeal (K.presheaf.stalk (Point.map ψ x).underlying) := by
  classical
  let φ : Over.mk Q ⟶ Over.mk q := Over.homMk i hQ
  let f : P ⟶ Over.mk q := ψ ≫ φ
  set w := Point.map ψ x with hw_def
  let χ := chartAt (Fin n → ℂ) x
  let D := ComplexPoint.localEtaleCoordinates P n x
  let WP : P.left.Opens := D.ambientCoordinateOpen
  let σ : Fin n → Γ(P.left, WP) := fun k => D.ambientCoordinateSection k
  have hxχ : x ∈ χ.source := mem_chart_source (Fin n → ℂ) x
  have hWP : ∀ p ∈ χ.source, p.underlying ∈ WP := by
    intro p hp
    have h := ComplexPoint.mem_coordinateNeighborhood_of_mem_localChart_source P n x p hp
    have hWeq : WP = D.neighborhood := Scheme.Opens.ι_image_top _
    rw [hWeq]
    exact h
  have hxW : x.underlying ∈ WP := hWP x hxχ
  have hχσ : ∀ p ∈ χ.source, ∀ k, χ p k = evaluate WP (σ k) p := fun p hp k =>
    ComplexPoint.localChart_apply_component_eq_evaluate P n x p hp k
  let γ : Fin n → P.left.presheaf.stalk x.underlying := fun k =>
    P.left.presheaf.germ WP x.underlying hxW (σ k)
  choose τ hτ using fun k => ψ.left.stalkMap_surjective x.underlying (γ k)
  obtain ⟨U, hU, hwU, gt, hgt⟩ := a3b4g_closed_immersion_affine_germ_lifts_core i w.underlying n τ
  let cval : Fin n → ℂ := fun k => χ x k
  let g : Fin n → Γ(Z, U) := fun k => gt k - a3b4a_gysin_sectionConst q U (cval k)
  have hxV : x.underlying ∈ f.left ⁻¹ᵁ U := hwU
  -- germs of the pulled back lifts are the chart coordinate germs
  have hgermf : ∀ k, P.left.presheaf.germ (f.left ⁻¹ᵁ U) x.underlying hxV (f.left.app U (gt k)) =
      γ k := by
    intro k
    rw [← hτ k, ← hgt k, Scheme.Hom.germ_stalkMap_apply]
    exact (Scheme.Hom.germ_stalkMap_apply ψ.left (i ⁻¹ᵁ U) x.underlying hwU _).symm
  -- evaluations of the lifts along the chart
  have hev : ∀ k, (fun b => evaluate (f.left ⁻¹ᵁ U) (f.left.app U (gt k)) (χ.symm b)) =ᶠ[𝓝 (χ x)]
      (fun b => b k) := by
    intro k
    have h1 := a3b4g_evaluate_eventuallyEq_of_germ_eq P x x hxχ (f.left.app U (gt k)) (σ k)
      hxV hxW (hgermf k)
    filter_upwards [h1, χ.open_target.mem_nhds (χ.map_source hxχ)] with b hb hbt
    rw [hb, ← hχσ _ (χ.map_target hbt) k, χ.right_inv hbt]
  have hval : ∀ k, evaluate (f.left ⁻¹ᵁ U) (f.left.app U (gt k)) x = cval k := by
    intro k
    have h := (hev k).eq_of_nhds
    simp only [χ.left_inv hxχ] at h
    exact h
  have hfx : Point.map f x = Point.map φ w := rfl
  have hφwU : (Point.map φ w).underlying ∈ U := hwU
  have hg0 : ∀ k, evaluate (X := Over.mk q) U (g k) (Point.map φ w) = 0 := by
    intro k
    rw [a3b4g_evaluate_sub, a3b4a_gysin_evaluate_sectionConst q U _ hφwU, ← hfx,
      Point.evaluate_map, hval k, sub_self]
  -- the pulled back shifted sections and their Jacobian
  let V' : P.left.Opens := f.left ⁻¹ᵁ U
  let s : Fin n → Γ(P.left, V') := fun k =>
    f.left.app U (g k - a3b4a_gysin_sectionConst q U ((0 : Fin n → ℂ) k))
  have hs_eval : ∀ p : ComplexPoint P, p.underlying ∈ V' → ∀ k,
      evaluate V' (s k) p = evaluate V' (f.left.app U (gt k)) p - cval k := by
    intro p hp k
    have hpU : (Point.map f p).underlying ∈ U := hp
    rw [← Point.evaluate_map (X := P) f U, ← Point.evaluate_map (X := P) f U, a3b4g_evaluate_sub,
      a3b4g_evaluate_sub, a3b4a_gysin_evaluate_sectionConst q U _ hpU,
      a3b4a_gysin_evaluate_sectionConst q U _ hpU, Pi.zero_apply, sub_zero]
  have hf0 : ∀ k, evaluate V' (s k) x = 0 := fun k => by rw [hs_eval x hxV k, hval k, sub_self]
  have hnear : ∀ᶠ b in 𝓝 (χ x), (χ.symm b).underlying ∈ V' := by
    have hcont : ContinuousAt χ.symm (χ x) := χ.continuousAt_symm (χ.map_source hxχ)
    have hmem : χ.symm (χ x) ∈ overOpen (X := P) V' := by rw [χ.left_inv hxχ]; exact hxV
    exact hcont.preimage_mem_nhds ((isOpen_overOpen V').mem_nhds hmem)
  have hunit : IsUnit (fderiv ℂ (fun b k => evaluate V' (s k) (χ.symm b)) (χ x)) := by
    have heq : (fun b k => evaluate V' (s k) (χ.symm b)) =ᶠ[𝓝 (χ x)] (fun b => b - cval) := by
      have hall : ∀ᶠ b in 𝓝 (χ x), ∀ k,
          evaluate (f.left ⁻¹ᵁ U) (f.left.app U (gt k)) (χ.symm b) = b k :=
        Filter.eventually_all.mpr hev
      filter_upwards [hall, hnear] with b hb hbV
      funext k
      rw [hs_eval _ hbV k, hb k]
      rfl
    rw [heq.fderiv_eq, fderiv_sub_const, fderiv_fun_id]
    exact isUnit_one
  have hspan := a3b4g_span_germ_eq_maximalIdeal_of_isUnit_fderiv P x x hxχ V' hxV s hf0 hunit
  let φs : K.presheaf.stalk w.underlying →+* P.left.presheaf.stalk x.underlying :=
    (ψ.left.stalkMap x.underlying).hom
  haveI : IsLocalHom φs := inferInstanceAs (IsLocalHom (ψ.left.stalkMap x.underlying).hom)
  have hsurj : Function.Surjective φs := ψ.left.stalkMap_surjective x.underlying
  have hgerm : ∀ k, φs (K.presheaf.germ (i ⁻¹ᵁ U) w.underlying hwU
      (i.app U (g k - a3b4a_gysin_sectionConst q U ((0 : Fin n → ℂ) k)))) =
        P.left.presheaf.germ V' x.underlying hxV (s k) := by
    intro k
    exact Scheme.Hom.germ_stalkMap_apply ψ.left (i ⁻¹ᵁ U) x.underlying hwU _
  have hmap : Ideal.map φs (a3b4g_sliceIdeal q i U g 0 w.underlying hwU) =
      maximalIdeal (P.left.presheaf.stalk x.underlying) := by
    rw [a3b4g_sliceIdeal, Ideal.map_ofList, ← hspan]
    show Ideal.span {r | r ∈ _} = _
    congr 1
    ext r
    simp only [a3b4a_gysin_sliceSequence, List.map_ofFn, Set.mem_setOf_eq, List.mem_ofFn,
      Set.mem_range, Function.comp_apply, hgerm]
  have hker : RingHom.ker φs ≤ nilradical (K.presheaf.stalk w.underlying) := fun r hr =>
    a3b4g_isNilpotent_of_stalkMap_eq_zero ψ.left hψ x.underlying r hr
  have hmax : maximalIdeal (K.presheaf.stalk w.underlying) =
      a3b4g_sliceIdeal q i U g 0 w.underlying hwU ⊔ RingHom.ker φs := by
    rw [← IsLocalRing.maximalIdeal_comap φs, ← hmap,
      Ideal.comap_map_of_surjective _ hsurj, RingHom.ker_eq_comap_bot]
  refine ⟨U, hU, hwU, g, hg0, ?_, ?_⟩
  · rw [← a3b4g_ringKrullDim_quotient_of_le_nilradical (RingHom.ker φs) hker,
      ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)]
    exact a3b4g_ringKrullDim_stalk_of_smooth P x.underlying (a3b4g_isClosed_underlying P x)
  · apply le_antisymm
    · refine sup_le ?_ (nilradical_le_prime _)
      rw [hmax]
      exact le_sup_left
    · rw [hmax]
      exact sup_le_sup_left hker _

end HodgeLean.Adapters

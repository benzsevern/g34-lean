module

public import HodgeLean.Adapters.NormalConeB3ProductChart
public import HodgeLean.Adapters.NormalConeB3BundleHeight
public import HodgeLean.Adapters.NormalConeB3VectorBundle
public import HodgeLean.Adapters.NormalConeB3ZeroFibre
public import HodgeLean.Adapters.NormalConeB2Cycle
public import HodgeLean.Adapters.NormalConeB2Spec
public import HodgeLean.Adapters.IntersectionProductMovingDimension

@[expose] public section

/-! # Diagonal cone coefficient: the support of the cone cycle

Under proper intersection every component of the cone `C_{V∩W}(V ×ₖ W)` in the normal bundle of the
diagonal is the restriction `N|_Z` of the bundle to a component `Z` of `V ∩ W`: the component has
dimension at least `dim V + dim W` (the components of a normal cone have the dimension of a
component of the ambient scheme, and the components of `V ×ₖ W` have dimension `dim V + dim W`),
it lies in `N|_Z` for some component `Z`, and `N|_Z` has dimension at most
`dim Z + dim Y = dim V + dim W`.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry Order

universe u

/-- A point of an affine chart whose closure is an irreducible component corresponds to a minimal
prime.
Source: Mathlib, `PrimeSpectrum.le_iff_specializes` and the maximality of irreducible components. -/
theorem a3b3_minimalPrime_of_component {Z : Scheme.{u}} {R : CommRingCat.{u}} (φ : Spec R ⟶ Z)
    [IsOpenImmersion φ] (Q : Spec R)
    (hQ : closure ({φ.base Q} : Set Z) ∈ irreducibleComponents Z) :
    Q.asIdeal ∈ minimalPrimes R := by
  refine ⟨⟨Q.isPrime, bot_le⟩, fun q ⟨hq, _⟩ hle => ?_⟩
  let Q' : Spec R := ⟨q, hq⟩
  have h1 : Q' ⤳ Q := (PrimeSpectrum.le_iff_specializes (R := R) Q' Q).1 hle
  have h2 : φ.base Q' ⤳ φ.base Q := h1.map φ.base.hom.continuous
  have hsub : closure ({φ.base Q} : Set Z) ⊆ closure {φ.base Q'} :=
    closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 h2))
      isClosed_closure
  have heq := hQ.2 isIrreducible_singleton.closure hsub
  have h3 : φ.base Q ⤳ φ.base Q' := specializes_iff_mem_closure.2 (heq (subset_closure rfl))
  have h4 : Q' = Q := φ.isOpenEmbedding.injective (h2.antisymm h3).eq
  rw [← h4]

section cone
variable {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))

/-- A generic point of a component of the zero fibre of a family of `closure {u} ×ₖ closure {v}`
along the diagonal, lying over a diagonal point `δ y` with `y` in both closures, has height at
least `height u + height v`.
Source: Fulton, *Intersection Theory*, second edition, Appendix B.6.6; theorems
`a3b3_cone_minimalPrime_dim` and `a3b3_productChart_dim`. -/
theorem a3b3_cone_height_ge [IsIntegral Y] [Smooth p] (u v : Y)
    (DV : A3b2Deformation k (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (ζ : a3b2_zeroFibre DV)
    (hζ : closure ({ζ} : Set (a3b2_zeroFibre DV)) ∈ irreducibleComponents (a3b2_zeroFibre DV))
    (y : Y) (hy : (a3b3_productIdeal p u v).subschemeι.base
      (DV.toX.base ((pullback.fst DV.toLine (a3b2_point k 0)).base ζ)) =
        (pullback.diagonal p).base y)
    (huy : u ⤳ y) (hvy : v ⤳ y) :
    (height u : WithBot ℕ∞) + height v ≤ height ζ := by
  obtain ⟨V, hV, hyV, n, g, hgC, hg⟩ := a3b3_exists_etale_chart p y
  have hu : u ∈ V := huy.mem_open V.isOpen hyV
  have hv : v ∈ V := hvy.mem_open V.isOpen hyV
  have hU : IsAffineOpen ((a3b3_productIdeal p u v).subschemeι ⁻¹ᵁ
      (a3b3_prodOpen p ⟨V, hV⟩).1) :=
    (a3b3_prodOpen p ⟨V, hV⟩).2.preimage _
  let U : (a3b3_productIdeal p u v).subscheme.affineOpens :=
    ⟨(a3b3_productIdeal p u v).subschemeι ⁻¹ᵁ (a3b3_prodOpen p ⟨V, hV⟩).1, hU⟩
  have hζU : ζ ∈ a3b3_zeroOpen DV U := by
    change (a3b3_productIdeal p u v).subschemeι.base
      (DV.toX.base ((pullback.fst DV.toLine (a3b2_point k 0)).base ζ)) ∈
        (a3b3_prodOpen p ⟨V, hV⟩).1
    rw [hy]
    change y ∈ pullback.diagonal p ⁻¹ᵁ (a3b3_prodOpen p ⟨V, hV⟩).1
    rw [a3b3_prodOpen_preimage]
    exact hyV
  set c := a3b3_coneChart DV U
  let φ := c.inv ≫ (a3b3_zeroOpen DV U).ι
  set Q := c.hom.base ⟨ζ, hζU⟩
  have hφQ : φ.base Q = ζ := by
    change (c.hom ≫ c.inv ≫ (a3b3_zeroOpen DV U).ι).base ⟨ζ, hζU⟩ = ζ
    rw [Iso.hom_inv_id_assoc]
    rfl
  have hQmin := a3b3_minimalPrime_of_component φ Q (by rw [hφQ]; exact hζ)
  obtain ⟨inst, hft⟩ := a3b3_productChart_finiteType p u v V hV hu hv g hgC hg
  obtain ⟨P, hP, hdim⟩ := a3b3_cone_minimalPrime_dim (k := k) _ Q.asIdeal hQmin
  have hdim2 := a3b3_productChart_dim p u v V hV hu hv g hgC hg P hP
  have hle := a3b3_ringKrullDim_le_height φ Q
  rw [hφQ] at hle
  calc (height u : WithBot ℕ∞) + height v
      = ringKrullDim (a3cc3_normalConeRing
          (((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι).ideal U) ⧸
            Q.asIdeal) := by rw [hdim, hdim2]
    _ ≤ height ζ := hle

end cone

section support
variable {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}

/-- Points of `closure {u} ×ₖ closure {v}` project into the two closures.
Source: Mathlib, `Scheme.IdealSheafData.range_subschemeι`, `support_sup` and `support_comap`. -/
theorem a3b3_productIdeal_fst_snd (u v : Y) (x : (a3b3_productIdeal p u v).subscheme) :
    (pullback.fst p p).base ((a3b3_productIdeal p u v).subschemeι.base x) ∈ closure {u} ∧
      (pullback.snd p p).base ((a3b3_productIdeal p u v).subschemeι.base x) ∈ closure {v} := by
  have h : (a3b3_productIdeal p u v).subschemeι.base x ∈
      ((a3b3_productIdeal p u v).support : Set (pullback p p : Scheme.{u})) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x, rfl⟩
  change _ ∈ ((((ccm3_primeIdeal Y u).comap (pullback.fst p p)) ⊔
    ((ccm3_primeIdeal Y v).comap (pullback.snd p p))).support : Set (pullback p p : Scheme.{u})) at h
  rw [Scheme.IdealSheafData.support_sup, TopologicalSpace.Closeds.coe_inf,
    Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap] at h
  obtain ⟨h1, h2⟩ := h
  have hu := a3m_support_sup_primeIdeal u u
  have hv := a3m_support_sup_primeIdeal v v
  rw [sup_idem, Set.inter_self] at hu hv
  refine ⟨?_, ?_⟩
  · have : (pullback.fst p p).base ((a3b3_productIdeal p u v).subschemeι.base x) ∈
        ((ccm3_primeIdeal Y u).support : Set Y) := h1
    rwa [hu] at this
  · have : (pullback.snd p p).base ((a3b3_productIdeal p u v).subschemeι.base x) ∈
        ((ccm3_primeIdeal Y v).support : Set Y) := h2
    rwa [hv] at this

end support

section main
variable {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}

/-- Under proper intersection, every point where the cone cycle of `closure {u} ×ₖ closure {v}` in
the normal bundle of the diagonal is nonzero is the generic point of the restriction of the bundle
to a component of `closure {u} ∩ closure {v}`, of height `height u + height v`; the component has
height `height u + height v - dim Y`.
Source: Fulton, *Intersection Theory*, second edition, §6.1, Proposition 7.1 and its proof,
Appendix B.6.6. -/
theorem a3b3_coneCycle_point [IsIntegral Y] [IsNoetherian Y] [Smooth p] [IsSeparated p]
    (HN : (a3b3_normalDiagramMap (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)).Coequifibered)
    (hN : IsNoetherian (a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN))
    (D : A3b2Deformation k (pullback p p : Scheme.{u}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    (u v : Y) (hpr : a3i_MeetProperly Y u v)
    (DV : A3b2Deformation k (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (f : DV.M ⟶ D.M) (hf : IsClosedImmersion f)
    (hX : f ≫ D.toX = DV.toX ≫ (a3b3_productIdeal p u v).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine)
    (e : a3b2_zeroFibre D ⟶ a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN)
    (he : ∀ U : (pullback p p : Scheme.{u}).affineOpens,
      ∃ g : ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ⟶
          Spec (CommRingCat.of (a3cc3_normalConeRing ((a3b3_diagonalIdeal p).ideal U))),
        g ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient ((a3b3_diagonalIdeal p).ideal U))) =
          a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom ∧
        ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).ι ≫ e =
          g ≫ Spec.map (CommRingCat.ofHom
              (a3b3_conormalToCone ((a3b3_diagonalIdeal p).ideal U))) ≫
            a3b3_normalChart (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN U) :
    ∀ η : a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN,
      a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e) hN η ≠ 0 →
      ∃ w : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme,
        closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
          irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme ∧
        closure ({η} : Set _) =
          (a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN) ⁻¹'
            closure {(pullback.diagonal p
              ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w))} ∧
        height η = height u + height v ∧
        height ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) +
          (height (genericPoint Y)).toNat = height u + height v := by
  intro η hη
  set g := a3b2_zeroFibreMap DV f hL ≫ e
  -- `g` is a closed immersion lying over `X`
  have he' : e = a3b3_coneEmbed D HN := a3b3_eq_coneEmbed D HN e he
  have hfst : IsClosedImmersion (a3b2_zeroFibreMap DV f hL) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (a3b2_isPullback_zeroFibre D DV f hL).flip hf
  have : IsClosedImmersion e := he' ▸ a3b3_coneEmbed_isClosedImmersion D HN
  have hg : IsClosedImmersion g := inferInstance
  have hgπ : g ≫ a3b3_normalBundleProj _ _ HN = pullback.fst DV.toLine (a3b2_point k 0) ≫
      DV.toX ≫ (a3b3_productIdeal p u v).subschemeι := by
    have h1 : e ≫ a3b3_normalBundleProj _ _ HN = pullback.fst D.toLine (a3b2_point k 0) ≫ D.toX := by
      rw [he']
      exact a3b3_coneEmbed_proj D HN
    calc g ≫ a3b3_normalBundleProj _ _ HN
        = a3b2_zeroFibreMap DV f hL ≫ (e ≫ a3b3_normalBundleProj _ _ HN) := Category.assoc _ _ _
      _ = a3b2_zeroFibreMap DV f hL ≫ (pullback.fst D.toLine (a3b2_point k 0) ≫ D.toX) := by
          rw [h1]
      _ = (a3b2_zeroFibreMap DV f hL ≫ pullback.fst D.toLine (a3b2_point k 0)) ≫ D.toX :=
          (Category.assoc _ _ _).symm
      _ = (pullback.fst DV.toLine (a3b2_point k 0) ≫ f) ≫ D.toX := by
          rw [(a3b2_isPullback_zeroFibre D DV f hL).w]
      _ = pullback.fst DV.toLine (a3b2_point k 0) ≫ (f ≫ D.toX) := Category.assoc _ _ _
      _ = _ := by rw [hX]
  -- the point `η` comes from a generic point `ζ` of the zero fibre
  obtain ⟨ζ, rfl, hζ⟩ : ∃ ζ : a3b2_zeroFibre DV, g.base ζ = η ∧
      closure ({ζ} : Set (a3b2_zeroFibre DV)) ∈ irreducibleComponents (a3b2_zeroFibre DV) := by
    by_contra hne
    apply hη
    refine a3b2_idealCycle_apply_eq_zero _ _ _ η fun y' hy' h => hne ?_
    refine ⟨(inv g.toImage).base y', ?_, ?_⟩
    · have ei : inv g.toImage ≫ g = g.ker.subschemeι := by
        rw [← cancel_epi g.toImage, IsIso.hom_inv_id_assoc, Scheme.Hom.toImage_imageι]
      rw [← h, ← Scheme.Hom.comp_apply, ei]
    · have := (a3b2_homeomorph_mem_genericPoints (Scheme.homeoOfIso (asIso g.toImage))
        ((inv g.toImage).base y')).1
      have h1 : (Scheme.homeoOfIso (asIso g.toImage)) ((inv g.toImage).base y') = y' := by
        change (inv g.toImage ≫ g.toImage).base y' = y'
        rw [IsIso.inv_hom_id]
        rfl
      rw [h1] at this
      exact this hy'
  -- the bundle structure over `Y`
  obtain ⟨q, hq, hVB, -⟩ := a3b3_normalBundle_isVectorBundle_of p HN
  have hπq : ∀ x, (a3b3_normalBundleProj _ _ HN).base x = (pullback.diagonal p).base (q.base x) :=
    fun x => by rw [← hq]; rfl
  set x₀ := DV.toX.base ((pullback.fst DV.toLine (a3b2_point k 0)).base ζ)
  set y := q.base (g.base ζ)
  have hδy : (pullback.diagonal p).base y = (a3b3_productIdeal p u v).subschemeι.base x₀ := by
    rw [← hπq]
    change (g ≫ a3b3_normalBundleProj _ _ HN).base ζ = _
    rw [hgπ]
    rfl
  -- `y` lies in both closures
  have hfs := a3b3_productIdeal_fst_snd (p := p) u v x₀
  have hfst : ∀ t : Y, (pullback.fst p p).base ((pullback.diagonal p).base t) = t := fun t => by
    rw [← Scheme.Hom.comp_apply (pullback.diagonal p) (pullback.fst p p), pullback.diagonal_fst]
    rfl
  have hsnd : ∀ t : Y, (pullback.snd p p).base ((pullback.diagonal p).base t) = t := fun t => by
    rw [← Scheme.Hom.comp_apply (pullback.diagonal p) (pullback.snd p p), pullback.diagonal_snd]
    rfl
  rw [← hδy, hfst, hsnd] at hfs
  have huy : u ⤳ y := specializes_iff_mem_closure.2 hfs.1
  have hvy : v ⤳ y := specializes_iff_mem_closure.2 hfs.2
  -- the lower bound on the height of `g ζ`
  have hlow := a3b3_cone_height_ge p u v DV ζ hζ y hδy.symm huy hvy
  have hlow' : (height u : WithBot ℕ∞) + height v ≤ height (g.base ζ) :=
    hlow.trans (by exact_mod_cast a3b3_height_le_of_injective g g.isClosedEmbedding.injective ζ)
  -- a component of `V ∩ W` through `y`
  have hyW : y ∈ ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).support : Set Y) := by
    rw [a3m_support_sup_primeIdeal]
    exact hfs
  rw [← Scheme.IdealSheafData.range_subschemeι] at hyW
  obtain ⟨y', hy'⟩ := hyW
  obtain ⟨C, hC, hyC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {y'}
    isIrreducible_singleton
  have hCcl : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
  set w := hC.1.genericPoint
  have hwC : closure ({w} : Set _) = C := by
    rw [hC.1.isGenericPoint_genericPoint_closure.def, hCcl.closure_eq]
  have hwcomp : closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme := by
    rw [hwC]
    exact hC
  set z := (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι.base w
  have hzy : z ⤳ y := by
    have : w ⤳ y' := specializes_iff_mem_closure.2 (hwC ▸ hyC rfl)
    rw [← hy']
    exact this.map (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι.base.hom.continuous
  -- the generic point of `N|_Z` and its height
  obtain ⟨ξ, hξq, hξ⟩ := a3b3_vb_genericFibre q hVB z
  have hξg : ξ ⤳ g.base ζ := hξ _ hzy
  have hξh := a3b3_vb_height_le q hVB ξ
  rw [hξq] at hξh
  have hz := a3b3_height_add_coheight p z
  have hu := a3b3_height_add_coheight p u
  have hv := a3b3_height_add_coheight p v
  have hco := hpr w hwcomp
  have hnat : ∀ {a b : ℕ∞} {m : ℕ}, a + b = m → ∃ a' b' : ℕ, a = a' ∧ b = b' ∧ a' + b' = m := by
    intro a b m h
    induction a using ENat.recTopCoe with
    | top => simp at h
    | coe a' =>
      induction b using ENat.recTopCoe with
      | top => simp at h
      | coe b' => exact ⟨a', b', rfl, rfl, by exact_mod_cast h⟩
  obtain ⟨hz1, cz, ehz, ecz, hzsum⟩ := hnat hz
  obtain ⟨hu1, cu, ehu, ecu, husum⟩ := hnat hu
  obtain ⟨hv1, cv, ehv, ecv, hvsum⟩ := hnat hv
  rw [ecz, ecu, ecv] at hco
  have hco' : cz = cu + cv := by exact_mod_cast hco
  have hup : height ξ ≤ ((hu1 + hv1 : ℕ) : ℕ∞) := by
    refine hξh.trans ?_
    rw [ehz]
    exact_mod_cast (by omega : hz1 + (height (genericPoint Y)).toNat ≤ hu1 + hv1)
  have hlow2 : ((hu1 + hv1 : ℕ) : ℕ∞) ≤ height (g.base ζ) := by
    rw [ehu, ehv] at hlow'
    exact_mod_cast hlow'
  -- so `g ζ` is the generic point of `N|_Z`
  have heq : g.base ζ = ξ := by
    by_contra hne
    have hlt : g.base ζ < ξ := by
      refine ⟨Scheme.le_iff_specializes.2 hξg, fun h => hne ?_⟩
      exact (hξg.antisymm (Scheme.le_iff_specializes.1 h)).eq.symm
    have hfin : height (g.base ζ) < ⊤ :=
      ((height_mono hlt.le).trans hup).trans_lt (ENat.coe_lt_top _)
    have := height_strictMono hlt hfin
    exact absurd (this.trans_le hup) (not_lt.2 hlow2)
  refine ⟨w, hwcomp, ?_, ?_, ?_⟩
  rotate_left
  · rw [heq, ehu, ehv]
    exact le_antisymm (hup.trans (by push_cast; rfl)) (heq ▸ hlow2 |>.trans_eq' (by push_cast; rfl))
  · rw [ehz, ehu, ehv]
    exact_mod_cast (by omega : hz1 + (height (genericPoint Y)).toNat = hu1 + hv1)
  rw [heq]
  ext η'
  constructor
  · intro h
    have h1 : ξ ⤳ η' := specializes_iff_mem_closure.2 h
    have h2 := h1.map (a3b3_normalBundleProj _ _ HN).base.hom.continuous
    rw [hπq ξ, hξq] at h2
    exact specializes_iff_mem_closure.1 h2
  · intro h
    have h1 : (pullback.diagonal p).base z ⤳ (a3b3_normalBundleProj _ _ HN).base η' :=
      specializes_iff_mem_closure.2 h
    rw [hπq] at h1
    have h2 : z ⤳ q.base η' :=
      (pullback.diagonal p).isClosedEmbedding.isInducing.specializes_iff.1 h1
    exact specializes_iff_mem_closure.1 (hξ η' h2)

/-- Under proper intersection, every point where the cone cycle is nonzero is the generic point of
the restriction of the bundle to a component of `closure {u} ∩ closure {v}`.
Source: theorem `a3b3_coneCycle_point`. -/
theorem a3b3_coneCycle_support_of [IsIntegral Y] [IsNoetherian Y] [Smooth p] [IsSeparated p]
    (HN : (a3b3_normalDiagramMap (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)).Coequifibered)
    (hN : IsNoetherian (a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN))
    (D : A3b2Deformation k (pullback p p : Scheme.{u}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    (u v : Y) (hpr : a3i_MeetProperly Y u v)
    (DV : A3b2Deformation k (a3b3_productIdeal p u v).subscheme
      ((a3b3_productIdeal p u v).subschemeι ≫ pullback.fst p p ≫ p)
      ((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι))
    (f : DV.M ⟶ D.M) (hf : IsClosedImmersion f)
    (hX : f ≫ D.toX = DV.toX ≫ (a3b3_productIdeal p u v).subschemeι)
    (hL : f ≫ D.toLine = DV.toLine)
    (e : a3b2_zeroFibre D ⟶ a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN)
    (he : ∀ U : (pullback p p : Scheme.{u}).affineOpens,
      ∃ g : ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).toScheme ⟶
          Spec (CommRingCat.of (a3cc3_normalConeRing ((a3b3_diagonalIdeal p).ideal U))),
        g ≫ Spec.map (CommRingCat.ofHom (a3b2_coneQuotient ((a3b3_diagonalIdeal p).ideal U))) =
          a3b2_zeroFibreRestrict D U ≫ (D.chart U).hom ∧
        ((pullback.fst D.toLine (a3b2_point k 0)) ⁻¹ᵁ (D.toX ⁻¹ᵁ U.1)).ι ≫ e =
          g ≫ Spec.map (CommRingCat.ofHom
              (a3b3_conormalToCone ((a3b3_diagonalIdeal p).ideal U))) ≫
            a3b3_normalChart (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN U) :
    ∀ η : a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN,
      a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e) hN η ≠ 0 →
      ∃ w : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme,
        closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
          irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme ∧
        closure ({η} : Set _) =
          (a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN) ⁻¹'
            closure {(pullback.diagonal p
              ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w))} := fun η hη =>
  let ⟨w, h1, h2, _⟩ := a3b3_coneCycle_point HN hN D u v hpr DV f hf hX hL e he η hη
  ⟨w, h1, h2⟩

end main

end HodgeLean.Adapters

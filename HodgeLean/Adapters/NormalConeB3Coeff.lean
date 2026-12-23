module

public import HodgeLean.Adapters.NormalConeB3CoeffPoints
public import HodgeLean.Adapters.NormalConeB3ChiStable
public import HodgeLean.Adapters.NormalConeB3Regular

@[expose] public section

/-! # Diagonal cone coefficient: the full-preimage coefficient is the diagonal Euler characteristic

Let `z` be the generic point of a component of `V ∩ W`. The full-preimage coefficient of the cone
cycle at `δ(z)` is the cone cycle at the generic point `ξ` of the fibre of the normal bundle over
`δ(z)`. In an affine chart `U` of `Y ×ₖ Y` around `δ(z)` on which the diagonal ideal is generated
by a regular sequence `rs`, the zero fibre of the family of `V ×ₖ W` is `Spec gr_J Γ(V ×ₖ W, U)`,
and `ξ` is the image of a prime `Q` of the chart exactly when `Q` lies over the fibre prime. The
coefficient is then the length of the chart cone at `Q`, which is the Euler characteristic of
`Tor` over the local ring at `δ(z)` (theorem `a3b3_chi_eq_chartLength'`); when there is no such
prime both sides vanish. The cutoff is lowered to `dim 𝒪_{Y,z}` by the vanishing of `Tor` over the
regular local ring `𝒪_{Y,z}`.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}

/-- The full-preimage coefficient of the cone cycle at `δ(z)` is the diagonal Euler characteristic
for every cutoff `m ≥ dim 𝒪_{Y,z}`, and the diagonal `Tor` modules have finite length.
Source: Fulton, *Intersection Theory*, second edition, Example 4.3.4, Proposition 7.1 and
Example 7.1.2; Serre, *Algèbre locale, multiplicités*, Chapitre V, B.3; theorems
`a3b3_chi_eq_chartLength'`, `a3b3_coneChart_eq_generic`, `a3b3_zeroFibreMap_chart`,
`a3b3_imageCycle_apply` and `a3b3_chi_diagonal_stable`. -/
theorem a3b3_fullPreimageCoeff_eq_diagonalEuler_of [IsIntegral Y] [IsNoetherian Y] [Smooth p]
    [IsSeparated p]
    (HN : (a3b3_normalDiagramMap (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p)).Coequifibered)
    (hN : IsNoetherian (a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN))
    (D : A3b2Deformation k (pullback p p : Scheme.{u}) (pullback.fst p p ≫ p)
      (a3b3_diagonalIdeal p))
    (u v : Y)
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
            a3b3_normalChart (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN U)
    (w : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme)
    (hw : closure ({w} : Set (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme) ∈
      irreducibleComponents (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subscheme)
    (z : Y) (hz : (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w = z) :
    (∀ i : ℕ, Module.length (a3b3_diagonalStalk p z)
      (((Tor (ModuleCat.{u} (a3b3_diagonalStalk p z)) i).obj
        (a3b3_productStalkQuot p u v z)).obj (a3b3_diagonalStalkQuot p z)) ≠ ⊤) ∧
    ∀ m : ℕ, (Order.coheight z).toNat ≤ m →
      a3b3_fullPreimageCoeff (a3b3_normalBundleProj (pullback p p : Scheme.{u})
          (a3b3_diagonalIdeal p) HN)
          (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e) hN) (pullback.diagonal p z) =
        a3s_chi m (a3b3_productStalkQuot p u v z) (a3b3_diagonalStalkQuot p z) := by
  subst hz
  obtain rfl := a3b2_eq_subMap D DV f hX hL
  -- the cone embedding `e` is an isomorphism over `Y ×ₖ Y`
  have he' : e = a3b3_coneEmbed D HN := a3b3_eq_coneEmbed D HN e he
  have hiso : IsIso e := by
    rw [he']
    refine a3b3_coneEmbed_isIso D HN fun x => ?_
    obtain ⟨U, hx, h⟩ := a3b3_diagonal_locallyRegular_of p x
    refine ⟨U, hx, ?_⟩
    rcases h with h | ⟨rs, hrs, h⟩
    · exact a3b3_conormalToCone_injective_of_top _ h
    · rw [h]
      exact a3b3_conormalToCone_injective_of_regular rs hrs
  have heπ : e ≫ a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN =
      pullback.fst D.toLine (a3b2_point k 0) ≫ D.toX := by
    rw [he']
    exact a3b3_coneEmbed_proj D HN
  -- the generic point `ξ` of the fibre of the normal bundle over `δ(z)`
  obtain ⟨q, hq, hVB, -⟩ := a3b3_normalBundle_isVectorBundle_of p HN
  have hπq : ∀ x, (a3b3_normalBundleProj _ _ HN) x = pullback.diagonal p (q x) :=
    fun x => by rw [← hq]; rfl
  obtain ⟨ξ, hξq, hξ⟩ := a3b3_vb_genericFibre q hVB
    ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)
  have hξcl : closure {ξ} = (a3b3_normalBundleProj _ _ HN) ⁻¹'
      closure {pullback.diagonal p ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)} := by
    ext η'
    constructor
    · intro h
      have h1 : ξ ⤳ η' := specializes_iff_mem_closure.2 h
      have h2 := h1.map (a3b3_normalBundleProj _ _ HN).base.hom.continuous
      rw [hπq ξ, hξq] at h2
      exact specializes_iff_mem_closure.1 h2
    · intro h
      have h1 : pullback.diagonal p ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) ⤳
          (a3b3_normalBundleProj _ _ HN) η' := specializes_iff_mem_closure.2 h
      rw [hπq] at h1
      have h2 := (pullback.diagonal p).isClosedEmbedding.isInducing.specializes_iff.1 h1
      exact specializes_iff_mem_closure.1 (hξ η' h2)
  have hξx : (a3b3_normalBundleProj _ _ HN) ξ =
      pullback.diagonal p ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) := by
    rw [hπq, hξq]
  have hξg : ∀ η, (a3b3_normalBundleProj _ _ HN) η =
      pullback.diagonal p ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) → ξ ⤳ η := by
    intro η h
    refine specializes_iff_mem_closure.2 ?_
    rw [hξcl, Set.mem_preimage, h]
    exact subset_closure rfl
  -- an affine chart around `δ(z)` with the diagonal ideal generated by a regular sequence
  obtain ⟨U, hxU, rs, hrs, hIU⟩ := a3b3_diagonal_regular_at p
    ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)
  let 𝔭 : Spec Γ((pullback p p : Scheme.{u}), U.1) := U.2.primeIdealOf ⟨_, hxU⟩
  have h𝔭 : U.2.fromSpec 𝔭 =
      pullback.diagonal p ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) :=
    U.2.fromSpec_primeIdealOf ⟨_, hxU⟩
  let : Algebra Γ((pullback p p : Scheme.{u}), U.1) (a3b3_diagonalStalk p
      ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)) :=
    ((pullback p p : Scheme.{u}).presheaf.germ U.1 _ hxU).hom.toAlgebra
  have hloc : IsLocalization.AtPrime (a3b3_diagonalStalk p
      ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)) 𝔭.asIdeal :=
    U.2.isLocalization_stalk ⟨_, hxU⟩
  have hI𝔭 : (a3b3_diagonalIdeal p).ideal U ≤ 𝔭.asIdeal := by
    have hmem : U.2.fromSpec 𝔭 ∈ (a3b3_diagonalIdeal p).support := by
      change _ ∈ ((a3b3_diagonalIdeal p).support : Set (pullback p p : Scheme.{u}))
      rw [a3b3_diagonalIdeal, Scheme.Hom.support_ker,
        (pullback.diagonal p).isClosedEmbedding.isClosed_range.closure_eq, h𝔭]
      exact ⟨_, rfl⟩
    exact (a3b3_fromSpec_mem_support _ U.1 U.2 𝔭).1 hmem
  have hregB : RingTheory.Sequence.IsRegular (a3b3_diagonalStalk p
      ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w))
      (rs.map (algebraMap Γ((pullback p p : Scheme.{u}), U.1) _)) :=
    hrs.toIsWeaklyRegular.isRegular_of_isLocalization_of_mem _ 𝔭.asIdeal
      fun r hr => hI𝔭 (hIU ▸ Ideal.subset_span hr)
  -- the stalks of the two ideals at `δ(z)`
  have hsI : a3b3_stalkIdeal (a3b3_diagonalIdeal p)
      (pullback.diagonal p ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)) =
      Ideal.ofList (rs.map (algebraMap Γ((pullback p p : Scheme.{u}), U.1) _)) := by
    rw [a3b3_stalkIdeal_eq _ U hxU, hIU, Ideal.map_ofList]
    rfl
  have hsK : a3b3_stalkIdeal (a3b3_productIdeal p u v)
      (pullback.diagonal p ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)) =
      ((a3b3_productIdeal p u v).ideal U).map
        (algebraMap Γ((pullback p p : Scheme.{u}), U.1) (a3b3_diagonalStalk p
          ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w))) :=
    a3b3_stalkIdeal_eq _ U hxU
  -- in the local ring at `δ(z)` the two ideals cut out the closed point
  have hV : ∀ 𝔮 : Ideal (a3b3_diagonalStalk p
      ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)), 𝔮.IsPrime →
      ((a3b3_productIdeal p u v).ideal U).map (algebraMap Γ((pullback p p : Scheme.{u}), U.1) _)
        ≤ 𝔮 → Ideal.ofList (rs.map (algebraMap Γ((pullback p p : Scheme.{u}), U.1) _)) ≤ 𝔮 →
      𝔮 = 𝔭.asIdeal.map (algebraMap Γ((pullback p p : Scheme.{u}), U.1) _) := by
    intro 𝔮 h𝔮 h1 h2
    refine a3b3_localization_prime_eq 𝔭.asIdeal ((a3b3_productIdeal p u v).ideal U)
      ((a3b3_diagonalIdeal p).ideal U) (fun 𝔮' h𝔮' hK hI hle => ?_) 𝔮 h𝔮 h1 ?_
    · have := h𝔮'
      exact a3b3_chart_prime_eq u v w hw U.1 U.2 hxU 𝔮' hK hI hle
    · rw [hIU, Ideal.map_ofList]
      exact h2
  refine ⟨fun i => ?_, fun m hm => ?_⟩
  · refine a3s_length_tor_ne_top _ _ i fun 𝔮 h1 h2 => ?_
    rw [Ideal.annihilator_quotient, hsK] at h1
    rw [Ideal.annihilator_quotient, hsI] at h2
    have h3 := hV 𝔮.asIdeal 𝔮.isPrime h1 h2
    ext1
    rw [h3, IsLocalization.AtPrime.map_eq_maximalIdeal]
    rfl
  -- the cutoff `max m |rs|` and the chart form of the Euler characteristic
  rw [a3b3_chi_diagonal_stable p u v _ hm (le_max_left m rs.length)]
  have hchi : a3s_chi (max m rs.length) (a3b3_productStalkQuot p u v
      ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)) (a3b3_diagonalStalkQuot p
      ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)) =
      a3s_chi (max m rs.length) (ModuleCat.of (a3b3_diagonalStalk p
        ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)) (a3b3_diagonalStalk p
        ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) ⧸
          ((a3b3_productIdeal p u v).ideal U).map
            (algebraMap Γ((pullback p p : Scheme.{u}), U.1) (a3b3_diagonalStalk p
            ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)))))
        (ModuleCat.of (a3b3_diagonalStalk p
        ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)) (a3b3_diagonalStalk p
        ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w) ⧸
          Ideal.ofList (rs.map (algebraMap Γ((pullback p p : Scheme.{u}), U.1) (a3b3_diagonalStalk p
            ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)))))) := by
    unfold a3b3_productStalkQuot a3b3_diagonalStalkQuot
    rw [hsK, hsI]
  rw [hchi]
  -- the chart algebra
  have hle' : ((a3b3_diagonalIdeal p).ideal U).map
      (algebraMap Γ((pullback p p : Scheme.{u}), U.1) (a3b3_diagonalStalk p
        ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w))) ≤
      Ideal.ofList (rs.map (algebraMap Γ((pullback p p : Scheme.{u}), U.1) (a3b3_diagonalStalk p
        ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι w)))) := by
    rw [hIU, Ideal.map_ofList]
  obtain ⟨A1, A2⟩ := a3b3_chi_eq_chartLength' (𝔭 := 𝔭.asIdeal)
    ((a3b3_productIdeal p u v).subschemeι.app_surjective U.1 U.2)
    (Scheme.IdealSheafData.ker_subschemeι_app (a3b3_productIdeal p u v) U) hregB
    ((a3b3_diagonalIdeal p).ideal U) hIU hle'
    (((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι).ideal
      (a3b2_subOpen (a3b3_productIdeal p u v) U))
    (a3b2_comap_ideal _ _ U).symm hV (max m rs.length) (le_max_right _ _)
    (G := CommRingCat.of (a3cc3_normalConeRing
      (((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι).ideal
        (a3b2_subOpen (a3b3_productIdeal p u v) U)))) (RingEquiv.refl _)
  obtain ⟨hP₀p, hP₀c, hP₀m⟩ := a3b3_fibrePrime'_spec (𝔭 := 𝔭.asIdeal) hregB
    ((a3b3_diagonalIdeal p).ideal U) hIU hle'
  -- the cone cycle is the image cycle of a closed immersion over `Y ×ₖ Y`
  have hfst : IsClosedImmersion (a3b2_zeroFibreMap DV (a3b2_subMap D DV) hL) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (a3b2_isPullback_zeroFibre D DV _ hL).flip hf
  have : IsClosedImmersion (a3b2_zeroFibreMap DV (a3b2_subMap D DV) hL ≫ e) := inferInstance
  have hgπ : (a3b2_zeroFibreMap DV (a3b2_subMap D DV) hL ≫ e) ≫
      a3b3_normalBundleProj _ _ HN =
      pullback.fst DV.toLine (a3b2_point k 0) ≫ DV.toX ≫ (a3b3_productIdeal p u v).subschemeι := by
    calc _ = a3b2_zeroFibreMap DV _ hL ≫ (e ≫ a3b3_normalBundleProj _ _ HN) :=
          Category.assoc _ _ _
      _ = a3b2_zeroFibreMap DV _ hL ≫ (pullback.fst D.toLine (a3b2_point k 0) ≫ D.toX) := by
          rw [heπ]
      _ = (a3b2_zeroFibreMap DV _ hL ≫ pullback.fst D.toLine (a3b2_point k 0)) ≫ D.toX :=
          (Category.assoc _ _ _).symm
      _ = (pullback.fst DV.toLine (a3b2_point k 0) ≫ a3b2_subMap D DV) ≫ D.toX := by
          rw [(a3b2_isPullback_zeroFibre D DV _ hL).w]
      _ = pullback.fst DV.toLine (a3b2_point k 0) ≫ (a3b2_subMap D DV ≫ D.toX) :=
          Category.assoc _ _ _
      _ = _ := by rw [hX]
  -- a point of the chart of the zero fibre of the family of `V ×ₖ W` maps to `ξ` exactly when its
  -- prime lies over the fibre prime
  have hkey : ∀ Q, (a3b2_zeroFibreMap DV (a3b2_subMap D DV) hL ≫ e)
      ((a3b3_zeroOpen DV (a3b2_subOpen (a3b3_productIdeal p u v) U)).ι
        ((a3b3_coneChart DV (a3b2_subOpen (a3b3_productIdeal p u v) U)).inv Q)) = ξ ↔
      Q.asIdeal.comap (a3b3_subGrMap (I := a3b3_diagonalIdeal p) (K := a3b3_productIdeal p u v) U) =
        a3b3_fibrePrime' 𝔭.asIdeal rs ((a3b3_diagonalIdeal p).ideal U) hle' := by
    intro Q
    have hpt := congrArg (fun φ => φ.base Q) (a3b3_zeroFibreMap_chart D DV U)
    simp only [Scheme.Hom.comp_apply] at hpt
    rw [Scheme.Hom.comp_apply, hpt]
    let P₀ : Spec (CommRingCat.of (a3cc3_normalConeRing ((a3b3_diagonalIdeal p).ideal U))) :=
      ⟨a3b3_fibrePrime' 𝔭.asIdeal rs ((a3b3_diagonalIdeal p).ideal U) hle', hP₀p⟩
    rw [a3b3_coneChart_eq_generic D U e (a3b3_normalBundleProj _ _ HN) heπ 𝔭 ξ
      (hξx.trans h𝔭.symm) (fun η h => hξg η (h.trans h𝔭)) P₀ (PrimeSpectrum.ext hP₀c)
      (fun P hP => hP₀m P.asIdeal P.isPrime (congrArg PrimeSpectrum.asIdeal hP))]
    exact PrimeSpectrum.ext_iff
  rw [a3b3_fullPreimageCoeff_eq _ _ _ ξ hξcl]
  by_cases hex : ∃ Q : Spec (CommRingCat.of (a3cc3_normalConeRing
      (((a3b3_diagonalIdeal p).comap (a3b3_productIdeal p u v).subschemeι).ideal
        (a3b2_subOpen (a3b3_productIdeal p u v) U)))),
      Q.asIdeal.comap (a3b3_subGrMap (I := a3b3_diagonalIdeal p) (K := a3b3_productIdeal p u v) U) =
        a3b3_fibrePrime' 𝔭.asIdeal rs ((a3b3_diagonalIdeal p).ideal U) hle'
  · obtain ⟨Q, hQ⟩ := hex
    rw [@A1 Q.asIdeal Q.isPrime hQ]
    have hgy := (hkey Q).2 hQ
    -- the point `y` is the generic point of a component of the zero fibre
    have hgen : closure ({((a3b3_zeroOpen DV (a3b2_subOpen (a3b3_productIdeal p u v) U)).ι
        ((a3b3_coneChart DV (a3b2_subOpen (a3b3_productIdeal p u v) U)).inv Q))} :
        Set (a3b2_zeroFibre DV)) ∈ irreducibleComponents (a3b2_zeroFibre DV) := by
      refine a3b3_mem_irreducibleComponents_of _ fun ζ₁ h => ?_
      have h1 : (a3b2_zeroFibreMap DV (a3b2_subMap D DV) hL ≫ e) ζ₁ ⤳ ξ :=
        hgy ▸ h.map (a3b2_zeroFibreMap DV (a3b2_subMap D DV) hL ≫ e).base.hom.continuous
      have h2 := h1.map (a3b3_normalBundleProj _ _ HN).base.hom.continuous
      rw [hξx] at h2
      have hx : (a3b3_productIdeal p u v).subschemeι
          (DV.toX (pullback.fst DV.toLine (a3b2_point k 0) ζ₁)) =
          pullback.diagonal p (q ((a3b2_zeroFibreMap DV (a3b2_subMap D DV) hL ≫ e) ζ₁)) := by
        rw [← hπq]
        exact (congrArg (fun φ => φ.base ζ₁) hgπ).symm
      have h3 := a3b3_diag_eq_of_specializes u v w hw (q ((a3b2_zeroFibreMap DV (a3b2_subMap D DV) hL ≫ e) ζ₁)) _ hx (by rw [← hπq]; exact h2)
      have h4 : ξ ⤳ (a3b2_zeroFibreMap DV (a3b2_subMap D DV) hL ≫ e) ζ₁ :=
        hξg _ (by rw [hπq, h3])
      exact (a3b2_zeroFibreMap DV (a3b2_subMap D DV) hL ≫ e).isClosedEmbedding.injective
        ((h1.antisymm h4).eq.trans hgy.symm)
    have hc := a3b3_imageCycle_chart (a3b2_zeroFibreMap DV (a3b2_subMap D DV) hL ≫ e) hN
      (a3b3_zeroOpen DV (a3b2_subOpen (a3b3_productIdeal p u v) U))
      (a3b3_coneChart DV (a3b2_subOpen (a3b3_productIdeal p u v) U)) Q hgen
    rw [← hgy]
    exact hc.trans (Int.cast_natCast _).symm
  · push Not at hex
    rw [A2 (fun Q hQp hQ => hex ⟨Q, hQp⟩ hQ), a3b3_imageCycle_eq_zero _ hN ξ ?_]
    · simp
    rintro ⟨ζ, hζ⟩
    have hζU : ζ ∈ a3b3_zeroOpen DV (a3b2_subOpen (a3b3_productIdeal p u v) U) := by
      have h1 := congrArg (fun φ => φ.base ζ) hgπ
      simp only [Scheme.Hom.comp_apply] at h1
      change (a3b3_productIdeal p u v).subschemeι
        (DV.toX (pullback.fst DV.toLine (a3b2_point k 0) ζ)) ∈ U.1
      have hζ' : e (a3b2_zeroFibreMap DV (a3b2_subMap D DV) hL ζ) = ξ := hζ
      rw [← h1, hζ', hξx]
      exact hxU
    obtain ⟨Q, hQdef⟩ : ∃ Q, (a3b3_coneChart DV (a3b2_subOpen (a3b3_productIdeal p u v) U)).hom
        ⟨ζ, hζU⟩ = Q := ⟨_, rfl⟩
    have hQζ : (a3b3_zeroOpen DV (a3b2_subOpen (a3b3_productIdeal p u v) U)).ι
        ((a3b3_coneChart DV (a3b2_subOpen (a3b3_productIdeal p u v) U)).inv Q) = ζ := by
      rw [← hQdef]
      change ((a3b3_coneChart DV _).hom ≫ (a3b3_coneChart DV _).inv ≫
        (a3b3_zeroOpen DV (a3b2_subOpen (a3b3_productIdeal p u v) U)).ι) ⟨ζ, hζU⟩ = ζ
      rw [Iso.hom_inv_id_assoc]
      rfl
    exact hex Q ((hkey Q).1 (by rw [hQζ]; exact hζ))

end HodgeLean.Adapters

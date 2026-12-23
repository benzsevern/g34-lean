module

public import HodgeLean.Adapters.NormalConeB3Support
public import HodgeLean.Adapters.CycleClassFlatPullbackDefs

@[expose] public section

/-! # Diagonal cone coefficient: flat pullback along the normal bundle

For a vector bundle `q : E ⟶ S`, the scheme-theoretic preimage of the closure of a point `z` is the
restriction of the bundle to `closure {z}`: it is irreducible, its generic point lies over the
generic point of the fibre over `z`, and it is reduced there. So the flat pullback of the point `z`
is that generic point with coefficient one.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry Order

universe u

section inverse
variable {E S : Scheme.{u}} (q : E ⟶ S)

/-- The support of the inverse image of the closure of a point is its preimage.
Source: Mathlib, `Scheme.IdealSheafData.support_comap` and `coe_support_vanishingIdeal`. -/
theorem a3b3_inverseIdeal_support (z : S) :
    ((ccm3_inverseIdeal q z).support : Set E) = q.base ⁻¹' closure {z} := by
  rw [ccm3_inverseIdeal, Scheme.IdealSheafData.support_comap]
  have h := a3m_support_sup_primeIdeal z z
  rw [sup_idem, Set.inter_self] at h
  change q.base ⁻¹' ((ccm3_primeIdeal S z).support : Set S) = _
  rw [h]

/-- When the preimage of the closure of `z` is the closure of a point `ξ`, the inverse image
subscheme has exactly one irreducible component, whose generic point lies over `ξ`.
Source: Mathlib, `Scheme.IdealSheafData.range_subschemeι` and `irreducibleComponents`. -/
theorem a3b3_inverseIdeal_components (z : S) (ξ : E)
    (hξ : closure ({ξ} : Set E) = q.base ⁻¹' closure {z}) :
    ∃ y₀ : (ccm3_inverseIdeal q z).subscheme, (ccm3_inverseIdeal q z).subschemeι.base y₀ = ξ ∧
      closure ({y₀} : Set (ccm3_inverseIdeal q z).subscheme) = Set.univ ∧
      ∀ y : (ccm3_inverseIdeal q z).subscheme,
        closure ({y} : Set (ccm3_inverseIdeal q z).subscheme) ∈
          irreducibleComponents (ccm3_inverseIdeal q z).subscheme ↔ y = y₀ := by
  set K := ccm3_inverseIdeal q z
  have hrange : Set.range K.subschemeι.base = closure {ξ} := by
    rw [Scheme.IdealSheafData.range_subschemeι, a3b3_inverseIdeal_support, hξ]
  obtain ⟨y₀, hy₀⟩ : ξ ∈ Set.range K.subschemeι.base := hrange ▸ subset_closure rfl
  have hemb := K.subschemeι.isClosedEmbedding
  have huniv : closure ({y₀} : Set K.subscheme) = Set.univ := by
    rw [hemb.isInducing.closure_eq_preimage_closure_image, Set.image_singleton, hy₀, ← hrange]
    exact Set.preimage_range _
  have hirr : IsIrreducible (Set.univ : Set K.subscheme) := huniv ▸ isIrreducible_singleton.closure
  refine ⟨y₀, hy₀, huniv, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have h1 := hy.2 hirr (Set.subset_univ _)
    have h2 : y₀ ∈ closure ({y} : Set K.subscheme) := h1 (Set.mem_univ _)
    have h3 : y ∈ closure ({y₀} : Set K.subscheme) := huniv ▸ Set.mem_univ _
    exact ((specializes_iff_mem_closure.2 h2).antisymm (specializes_iff_mem_closure.2 h3)).eq
  · subst hy
    rw [huniv]
    exact ⟨hirr, fun s _ _ => Set.subset_univ s⟩

/-- A localization of a domain at the zero ideal has length one over itself.
Source: Mathlib, `IsFractionRing.toField` and `Module.length_eq_one`. -/
theorem a3b3_length_atBot {R K : Type u} [CommRing R] [IsDomain R] [CommRing K] [Algebra R K]
    (P : Ideal R) [P.IsPrime] (hP : P = ⊥) (h : IsLocalization.AtPrime K P) :
    Module.length K K = 1 := by
  subst hP
  have hpc : (⊥ : Ideal R).primeCompl = nonZeroDivisors R := by
    ext x
    simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
  have : IsFractionRing R K := by
    unfold IsLocalization.AtPrime at h
    rw [hpc] at h
    exact h
  let := IsFractionRing.toField R (K := K)
  exact Module.length_eq_one K K

/-- For a vector bundle, the inverse image of the closure of a point is reduced at its generic
point: its generic length is one.
Source: Fulton, *Intersection Theory*, second edition, §1.7 and Appendix B.3; Mathlib,
`MvPolynomial.quotientEquivQuotientMvPolynomial` and `IsAffineOpen.isLocalization_stalk`. -/
theorem a3b3_vb_genericLength {r : ℕ} (h : a3b3_IsVectorBundle q r) (z : S) (ξ : E)
    (hqξ : q.base ξ = z) (y₀ : (ccm3_inverseIdeal q z).subscheme)
    (hy₀ : (ccm3_inverseIdeal q z).subschemeι.base y₀ = ξ)
    (hgen : closure ({y₀} : Set (ccm3_inverseIdeal q z).subscheme) = Set.univ) :
    ccm3_genericLength q z y₀ = 1 := by
  obtain ⟨ιt, U, t, hcov, hiso, -⟩ := h
  obtain ⟨i, hi⟩ := hcov z
  set ψ := MvPolynomial.eval₂Hom (q.app (U i).1).hom (t i)
  have hch := hiso i
  have hWaff : IsAffineOpen (q ⁻¹ᵁ (U i).1) :=
    IsAffine.of_isIso ((q ⁻¹ᵁ (U i).1).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ))
  have hT : IsIso (q ⁻¹ᵁ (U i).1).toSpecΓ := inferInstanceAs (IsIso hWaff.isoSpec.hom)
  have hS : IsIso (Spec.map (CommRingCat.ofHom ψ)) := by
    have : Spec.map (CommRingCat.ofHom ψ) = inv (q ⁻¹ᵁ (U i).1).toSpecΓ ≫
        ((q ⁻¹ᵁ (U i).1).toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)) := by
      rw [IsIso.inv_hom_id_assoc]
    rw [this]
    infer_instance
  have hψ : IsIso (CommRingCat.ofHom ψ) := by
    have : IsIso (Scheme.Spec.map (CommRingCat.ofHom ψ).op) := hS
    have := isIso_of_reflects_iso (CommRingCat.ofHom ψ).op Scheme.Spec
    exact (isIso_op_iff _).1 this
  let eψ : MvPolynomial (Fin r) Γ(S, (U i).1) ≃+* Γ(E, q ⁻¹ᵁ (U i).1) :=
    (asIso (CommRingCat.ofHom ψ)).commRingCatIsoToRingEquiv
  have heψ : ∀ x, eψ x = ψ x := fun _ => rfl
  -- the ideal of the inverse image over the chart
  have hU' : IsAffineOpen (U i).1 := (U i).2
  set pz := (hU'.primeIdealOf ⟨z, hi⟩).asIdeal
  have hK : (ccm3_inverseIdeal q z).ideal ⟨q ⁻¹ᵁ (U i).1, hWaff⟩ =
      (pz.map (MvPolynomial.C : Γ(S, (U i).1) →+* MvPolynomial (Fin r) Γ(S, (U i).1))).map ψ := by
    rw [Ideal.map_map]
    change ((ccm3_primeIdeal S z).comap q).ideal ⟨q ⁻¹ᵁ (U i).1, hWaff⟩ = _
    rw [a3b3_comap_ideal q _ ⟨(U i).1, hU'⟩ ⟨q ⁻¹ᵁ (U i).1, hWaff⟩ le_rfl,
      a3b3_primeIdeal_ideal z (U i).1 hU' hi]
    congr 1
    ext a
    simp [ψ, Scheme.Hom.app_eq_appLE]
  -- the sections of the inverse image over the chart form a domain
  have : pz.IsPrime := (hU'.primeIdealOf ⟨z, hi⟩).isPrime
  have hdom : IsDomain Γ((ccm3_inverseIdeal q z).subscheme, (ccm3_inverseIdeal q z).subschemeι ⁻¹ᵁ (q ⁻¹ᵁ (U i).1)) := by
    let e1 := ((ccm3_inverseIdeal q z).subschemeObjIso ⟨q ⁻¹ᵁ (U i).1, hWaff⟩).commRingCatIsoToRingEquiv
    let e2 : (Γ(E, q ⁻¹ᵁ (U i).1) ⧸ (ccm3_inverseIdeal q z).ideal ⟨q ⁻¹ᵁ (U i).1, hWaff⟩) ≃+*
        (MvPolynomial (Fin r) Γ(S, (U i).1) ⧸ pz.map MvPolynomial.C) :=
      Ideal.quotientEquiv _ _ eψ.symm (by
        rw [hK]
        exact (Ideal.map_of_equiv eψ).symm)
    let e3 := (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin r) pz).symm.toRingEquiv
    let e := (e1.trans e2).trans e3
    exact Function.Injective.isDomain e.toRingHom e.injective
  -- the generic point corresponds to the zero ideal
  have hW' : IsAffineOpen ((ccm3_inverseIdeal q z).subschemeι ⁻¹ᵁ (q ⁻¹ᵁ (U i).1)) := hWaff.preimage _
  have hy₀W : y₀ ∈ (ccm3_inverseIdeal q z).subschemeι ⁻¹ᵁ (q ⁻¹ᵁ (U i).1) := by
    change q.base ((ccm3_inverseIdeal q z).subschemeι.base y₀) ∈ (U i).1
    rw [hy₀, hqξ]
    exact hi
  set P := hW'.primeIdealOf ⟨y₀, hy₀W⟩
  have hP : P.asIdeal = ⊥ := by
    let b : Spec Γ((ccm3_inverseIdeal q z).subscheme, (ccm3_inverseIdeal q z).subschemeι ⁻¹ᵁ (q ⁻¹ᵁ (U i).1)) := ⟨⊥, Ideal.isPrime_bot⟩
    have h0 := hW'.fromSpec_primeIdealOf ⟨y₀, hy₀W⟩
    have h1 : hW'.fromSpec.base P ⤳ hW'.fromSpec.base b := by
      rw [h0]
      exact specializes_iff_mem_closure.2 (by rw [hgen]; exact Set.mem_univ _)
    have h2 : P ⤳ b := hW'.fromSpec.isOpenEmbedding.isInducing.specializes_iff.1 h1
    exact le_bot_iff.1 ((PrimeSpectrum.le_iff_specializes (R := Γ((ccm3_inverseIdeal q z).subscheme,
      (ccm3_inverseIdeal q z).subschemeι ⁻¹ᵁ (q ⁻¹ᵁ (U i).1))) P b).2 h2)
  let := (ccm3_inverseIdeal q z).subscheme.presheaf.algebra_section_stalk ⟨y₀, hy₀W⟩
  exact a3b3_length_atBot P.asIdeal hP (hW'.isLocalization_stalk ⟨y₀, hy₀W⟩)

/-- The flat pullback of a point along a vector bundle is the generic point of the preimage of its
closure, with coefficient one.
Source: Fulton, *Intersection Theory*, second edition, §1.7 (`q* [V] = [q⁻¹ V]`); theorems
`a3b3_inverseIdeal_components` and `a3b3_vb_genericLength`. -/
theorem a3b3_vb_flatPullbackPrime {r : ℕ} (h : a3b3_IsVectorBundle q r) (z : S) :
    ∃ ξ : E, q.base ξ = z ∧ closure ({ξ} : Set E) = q.base ⁻¹' closure {z} ∧
      ccm3_flatPullbackPrime q z ξ = 1 ∧ ∀ η : E, η ≠ ξ → ccm3_flatPullbackPrime q z η = 0 := by
  classical
  obtain ⟨ξ, hqξ, hspec⟩ := a3b3_vb_genericFibre q h z
  have hcl : closure ({ξ} : Set E) = q.base ⁻¹' closure {z} := by
    apply le_antisymm
    · have hmem : ξ ∈ q.base ⁻¹' closure {z} := by
        rw [Set.mem_preimage, hqξ]
        exact subset_closure rfl
      exact closure_minimal (Set.singleton_subset_iff.2 hmem)
        (isClosed_closure.preimage q.base.hom.continuous)
    · intro η hη
      exact specializes_iff_mem_closure.1 (hspec η (specializes_iff_mem_closure.2 hη))
  obtain ⟨y₀, hy₀, huniv, hcomp⟩ := a3b3_inverseIdeal_components q z ξ hcl
  have hlen := a3b3_vb_genericLength q h z ξ hqξ y₀ hy₀ huniv
  have key : ccm3_flatPullbackPrime q z =
      Function.locallyFinsuppWithin.single ((ccm3_inverseIdeal q z).subschemeι.base y₀)
        ((ccm3_genericLength q z y₀).toNat : ℚ) := by
    unfold ccm3_flatPullbackPrime
    rw [finsum_eq_single _ y₀ (fun y hy => by rw [if_neg (fun h => hy ((hcomp y).1 h))])]
    rw [if_pos ((hcomp y₀).2 rfl)]
  refine ⟨ξ, hqξ, hcl, ?_, fun η hη => ?_⟩
  · rw [key, Function.locallyFinsuppWithin.single_apply, if_pos hy₀.symm, hlen]
    rfl
  · rw [key, Function.locallyFinsuppWithin.single_apply, if_neg (by rw [hy₀]; exact hη)]

end inverse

section gysin
variable {k : Type u} [Field k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}

/-- The diagonal pulls the closure of a diagonal point back to the closure of the point. -/
theorem a3b3_diagonal_preimage_closure [IsSeparated p] (y : Y) :
    (pullback.diagonal p).base ⁻¹' closure {(pullback.diagonal p).base y} = closure {y} := by
  rw [(pullback.diagonal p).isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
    Set.image_singleton]

/-- The zero-section Gysin pullback of the cone cycle of `closure {u} ×ₖ closure {v}` along the
normal bundle of the diagonal, a vector bundle of rank `dim Y` over `Y`, is represented by the cycle
on `Y` of the full-preimage coefficients: under proper intersection the cone cycle is the flat
pullback of that cycle.
Source: Fulton, *Intersection Theory*, second edition, §1.7, Theorem 3.3(a), §3.3, §6.1,
Proposition 7.1, Appendix B.6.6. -/
theorem a3b3_coneCycle_zeroSectionGysin_of [IsIntegral Y] [IsNoetherian Y] [Smooth p] [IsSeparated p]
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
    ∃ (q : a3b3_normalBundle (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN ⟶ Y)
        (γ : AlgebraicCycle Y ℚ) (d : ℕ),
      q ≫ pullback.diagonal p = a3b3_normalBundleProj (pullback p p : Scheme.{u})
        (a3b3_diagonalIdeal p) HN ∧
      (∀ y : Y, γ y = a3b3_fullPreimageCoeff
        (a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN)
        (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e) hN) (pullback.diagonal p y)) ∧
      a3b3_IsZeroSectionGysin q hN.toIsLocallyNoetherian d (Order.height (genericPoint Y)).toNat
        (a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e) hN) γ := by
  classical
  obtain ⟨q, hq, hVB, hflat⟩ := a3b3_normalBundle_isVectorBundle_of p HN
  set π := a3b3_normalBundleProj (pullback p p : Scheme.{u}) (a3b3_diagonalIdeal p) HN
  set C := a3b3_imageCycle (a3b2_zeroFibreMap DV f hL ≫ e) hN
  set n := (Order.height (genericPoint Y)).toNat
  have hπq : ∀ x, π.base x = (pullback.diagonal p).base (q.base x) := fun x => by
    rw [← hq]; rfl
  -- the generic points of the fibres
  have hξ : ∀ y : Y, ∃ ξ, q.base ξ = y ∧ closure ({ξ} : Set _) = π.base ⁻¹' closure
      {(pullback.diagonal p).base y} ∧ ccm3_flatPullbackPrime q y ξ = 1 ∧
      ∀ η, η ≠ ξ → ccm3_flatPullbackPrime q y η = 0 := by
    intro y
    obtain ⟨ξ, h1, h2, h3, h4⟩ := a3b3_vb_flatPullbackPrime q hVB y
    refine ⟨ξ, h1, ?_, h3, h4⟩
    rw [h2]
    ext x
    simp only [Set.mem_preimage, hπq, ← a3b3_diagonal_preimage_closure (p := p) y]
  choose ξ hξq hξcl hξ1 hξ0 using hξ
  have hγξ : ∀ y, a3b3_fullPreimageCoeff π C ((pullback.diagonal p).base y) = C (ξ y) :=
    fun y => a3b3_fullPreimageCoeff_eq π C _ (ξ y) (hξcl y)
  -- equal fibre closures force equal points
  have hξinj : ∀ y y', closure ({ξ y} : Set _) = closure {ξ y'} → y = y' := by
    intro y y' h
    have h1 : ξ y ⤳ ξ y' := specializes_iff_mem_closure.2 (h ▸ subset_closure rfl)
    have h2 : ξ y' ⤳ ξ y := specializes_iff_mem_closure.2 (h.symm ▸ subset_closure rfl)
    rw [← hξq y, ← hξq y', (h1.antisymm h2).eq]
  -- the cone cycle and the cycle on `Y` have finite support
  have hCfin : (Function.support C).Finite := by
    have := (Function.locallyFinsupp.locallyFiniteSupport C).finite_inter_support_of_isCompact
      (W := Set.univ) isCompact_univ
    simpa using this
  have hγfin : (Function.support fun y => C (ξ y)).Finite := by
    refine (hCfin.image q.base).subset ?_
    intro y hy
    exact ⟨ξ y, hy, hξq y⟩
  let γ : AlgebraicCycle Y ℚ :=
    { toFun := fun y => C (ξ y)
      supportWithinDomain' := Set.subset_univ _
      supportLocallyFiniteWithinDomain' := fun _ _ =>
        ⟨Set.univ, Filter.univ_mem, hγfin.subset Set.inter_subset_right⟩ }
  have hγ : ∀ y, γ y = C (ξ y) := fun y => rfl
  -- the points of the cone cycle
  have hpt := a3b3_coneCycle_point HN hN D u v hpr DV f hf hX hL e he
  have hfinu : height u ≠ ⊤ := fun h => by
    have := a3b3_height_add_coheight p u
    rw [h, top_add] at this
    exact ENat.top_ne_natCast _ this
  have hfinv : height v ≠ ⊤ := fun h => by
    have := a3b3_height_add_coheight p v
    rw [h, top_add] at this
    exact ENat.top_ne_natCast _ this
  set a := (height u).toNat
  set b := (height v).toNat
  have ha : height u = a := (ENat.natCast_toNat hfinu).symm
  have hb : height v = b := (ENat.natCast_toNat hfinv).symm
  have hcomp : ∀ y : Y, γ y ≠ 0 → (height y : ℕ∞) + n = a + b := by
    intro y hy
    obtain ⟨w, -, hcl, -, hht⟩ := hpt (ξ y) hy
    have : y = (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι.base w :=
      hξinj _ _ (hcl.trans (hξcl _).symm)
    rw [this, ← ha, ← hb]
    exact hht
  refine ⟨q, γ, a + b - n, hq, fun y => (hγ y).trans (hγξ y).symm, hVB, hflat, ?_, ?_, ?_⟩
  · intro y hy
    have h1 := hcomp y hy
    have hfin : height y ≠ ⊤ := fun h => by
      rw [h, top_add] at h1
      exact ENat.top_ne_natCast (a + b) (h1.trans (Nat.cast_add a b).symm)
    rw [← ENat.natCast_toNat hfin] at h1 ⊢
    have h2 : (height y).toNat + n = a + b := by exact_mod_cast h1
    exact_mod_cast (by omega : (height y).toNat = a + b - n)
  · intro η hη
    obtain ⟨w, -, -, hηh, hht⟩ := hpt η hη
    rw [ha, hb] at hηh hht
    have hfin : height ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι.base w) ≠ ⊤ :=
      fun h => by
        rw [h, top_add] at hht
        exact ENat.top_ne_natCast (a + b) (hht.trans (Nat.cast_add a b).symm)
    rw [← ENat.natCast_toNat hfin] at hht
    have h2 : (height ((ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι.base w)).toNat + n =
        a + b := by exact_mod_cast hht
    rw [hηh]
    exact_mod_cast (by omega : a + b = a + b - n + n)
  · -- the cone cycle is the flat pullback of `γ`
    have hCeq : C = ccm3_flatPullback q γ := by
      have hsupp : (Function.support fun x : Y =>
          (ccm3_flatPullbackPrime q x).mapRange (γ x * ·) (mul_zero _)) ⊆ hγfin.toFinset := by
        intro x hx
        rw [Set.Finite.coe_toFinset]
        intro h0
        have h0' : C (ξ x) = 0 := h0
        apply hx
        ext η
        rw [Function.locallyFinsuppWithin.mapRange_apply]
        change C (ξ x) * _ = 0
        rw [h0', zero_mul]
      unfold ccm3_flatPullback
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      ext η
      rw [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
      simp only [Function.locallyFinsuppWithin.mapRange_apply]
      by_cases hC : C η = 0
      · rw [hC]
        refine (Finset.sum_eq_zero fun x _ => ?_).symm
        by_cases hx : η = ξ x
        · rw [hx, hξ1, mul_one, hγ, ← hx]
          exact hC
        · rw [hξ0 x η hx, mul_zero]
      · obtain ⟨w, -, hcl, -, -⟩ := hpt η hC
        set y₀ := (ccm3_primeIdeal Y u ⊔ ccm3_primeIdeal Y v).subschemeι.base w
        have hηξ : η = ξ y₀ := by
          have h' := hcl.trans (hξcl y₀).symm
          have h1 : η ⤳ ξ y₀ := specializes_iff_mem_closure.2 (h' ▸ subset_closure rfl)
          have h2 : ξ y₀ ⤳ η := specializes_iff_mem_closure.2 (h'.symm ▸ subset_closure rfl)
          exact (h1.antisymm h2).eq
        have hy₀ : y₀ ∈ hγfin.toFinset := by
          rw [Set.Finite.mem_toFinset, Function.mem_support]
          change C (ξ y₀) ≠ 0
          rwa [← hηξ]
        rw [Finset.sum_eq_single y₀ (fun x _ hx => ?_) (fun h => (h hy₀).elim), hηξ, hξ1,
          mul_one, hγ]
        rw [hξ0 x _ (fun h => hx (by rw [← hξq x, ← h, hηξ, hξq])), mul_zero]
    change C - _ ∈ _
    rw [← hCeq, sub_self]
    exact zero_mem _

end gysin

end HodgeLean.Adapters

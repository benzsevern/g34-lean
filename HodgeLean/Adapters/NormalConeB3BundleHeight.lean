module

public import HodgeLean.Adapters.NormalConeB3Bundle
public import HodgeLean.Adapters.NormalConeB3Height

@[expose] public section

/-! # Diagonal cone coefficient: heights of points of a vector bundle

For a vector bundle `q : E ⟶ S` of rank `r` over a locally Noetherian scheme, the height of a point
of `E` is at most the height of its image plus `r`, and the preimage of the closure of a point `z`
of `S` is the closure of one point, the generic point of the fibre over `z`.
-/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry Order

universe u

/-- A morphism from an open subscheme, injective on points, does not lower heights of points of
the open set.
Source: Mathlib, `Order.height_le_height_apply_of_strictMono` and
`Topology.IsInducing.specializes_iff`. -/
theorem a3b3_height_subtype_le {E Z : Scheme.{u}} (O : E.Opens) (f : O.toScheme ⟶ Z)
    (hf : Function.Injective f.base) (x : (O : Set E)) : height x ≤ height (f.base x) := by
  refine height_le_height_apply_of_strictMono (fun y : (O : Set E) => f.base y)
    (fun a b hab => ?_) x
  have hspec : ∀ a b : (O : Set E), a ≤ b → f.base a ≤ f.base b := by
    intro a b h
    rw [Scheme.le_iff_specializes]
    have h' : (b : E) ⤳ (a : E) := h
    have : (b : O.toScheme) ⤳ (a : O.toScheme) :=
      (O.ι.isOpenEmbedding.isInducing.specializes_iff (x := b) (y := a)).1 h'
    exact this.map f.base.hom.continuous
  refine ⟨hspec a b hab.le, fun h2 => ?_⟩
  have h1 := hspec a b hab.le
  rw [Scheme.le_iff_specializes] at h1
  have := hf ((Scheme.le_iff_specializes.1 h2).antisymm h1).eq
  subst this
  exact lt_irrefl _ hab

section vb
variable {E S : Scheme.{u}} (q : E ⟶ S)

/-- The coordinate morphism of a chart of a vector bundle.
Source: definition `a3b3_IsVectorBundle`. -/
abbrev a3b3_vbChart (U : S.Opens) {r : ℕ} (t : Fin r → Γ(E, q ⁻¹ᵁ U)) :
    (q ⁻¹ᵁ U).toScheme ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) Γ(S, U))) :=
  (q ⁻¹ᵁ U).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (q.app U).hom t))

/-- The coordinate morphism lies over the base.
Source: Mathlib, `Scheme.Opens.toSpecΓ_naturality`. -/
theorem a3b3_vbChart_C (U : S.Opens) {r : ℕ} (t : Fin r → Γ(E, q ⁻¹ᵁ U)) :
    a3b3_vbChart q U t ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : Γ(S, U) →+*
      MvPolynomial (Fin r) Γ(S, U))) = q ∣_ U ≫ U.toSpecΓ := by
  rw [a3b3_vbChart, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← Scheme.Opens.toSpecΓ_naturality]
  congr 3
  ext a
  simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_C]
  rfl

/-- On points: the prime of a point of a chart contracts to the prime of its image.
Source: theorem `a3b3_vbChart_C`; Mathlib, `Spec.map_base`. -/
theorem a3b3_vbChart_comap (U : S.Opens) {r : ℕ} (t : Fin r → Γ(E, q ⁻¹ᵁ U))
    (x : (q ⁻¹ᵁ U).toScheme) :
    ((a3b3_vbChart q U t).base x).asIdeal.comap (MvPolynomial.C : Γ(S, U) →+*
      MvPolynomial (Fin r) Γ(S, U)) = (U.toSpecΓ.base ((q ∣_ U).base x)).asIdeal := by
  have := congrArg (fun φ => φ.base x) (a3b3_vbChart_C q U t)
  simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
  rw [← this]
  rfl

theorem a3b3_comap_map_C {R : Type u} [CommRing R] {r : ℕ} (p : Ideal R) :
    (p.map (MvPolynomial.C : R →+* MvPolynomial (Fin r) R)).comap MvPolynomial.C = p := by
  ext a
  rw [Ideal.mem_comap, MvPolynomial.mem_map_C_iff]
  constructor
  · intro h
    simpa using h 0
  · intro ha m
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact ha
    · exact p.zero_mem

/-- The height of a point of a vector bundle of rank `r` over a locally Noetherian scheme is at most
the height of its image plus `r`.
Source: Hartshorne, *Algebraic Geometry*, II, Exercise 3.20; Mathlib,
`MvPolynomial.ringKrullDim_of_isNoetherianRing`. -/
theorem a3b3_vb_height_le [IsLocallyNoetherian S] {r : ℕ} (h : a3b3_IsVectorBundle q r)
    (η : E) : height η ≤ height (q.base η) + r := by
  obtain ⟨ι, U, t, hcov, hiso, -⟩ := h
  refine hc9k8_height_le_of_upperSets η _ fun z _ => ?_
  obtain ⟨i, hi⟩ := hcov (q.base z)
  refine ⟨(q ⁻¹ᵁ (U i).1 : Set E), hc9k8_isUpperSet_of_isOpen _ (q ⁻¹ᵁ (U i).1).isOpen, hi,
    fun hη => ?_⟩
  have := hiso i
  set m := a3b3_vbChart q (U i).1 (t i)
  have hm : Function.Injective m.base :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso m))).injective
  refine (a3b3_height_subtype_le _ m hm ⟨η, hη⟩).trans ?_
  set P := m.base ⟨η, hη⟩
  have : IsNoetherianRing Γ(S, (U i).1) := IsLocallyNoetherian.component_noetherian (U i)
  set p := P.asIdeal.comap (MvPolynomial.C : Γ(S, (U i).1) →+* MvPolynomial (Fin r) Γ(S, (U i).1))
  have hpP : p.map MvPolynomial.C ≤ P.asIdeal := Ideal.map_comap_le
  have hp : p = ((U i).1.toSpecΓ.base ((q ∣_ (U i).1).base ⟨η, hη⟩)).asIdeal :=
    a3b3_vbChart_comap q (U i).1 (t i) ⟨η, hη⟩
  have hpt : (U i).2.fromSpec.base ((U i).1.toSpecΓ.base ((q ∣_ (U i).1).base ⟨η, hη⟩)) =
      q.base η := by
    have := congrArg (fun φ : (U i).1.toScheme ⟶ S => φ.base ((q ∣_ (U i).1).base ⟨η, hη⟩))
      (U i).2.toSpecΓ_fromSpec
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
    rw [this]
    have h4 := congrArg (fun φ : (q ⁻¹ᵁ (U i).1).toScheme ⟶ S => φ.base ⟨η, hη⟩)
      (morphismRestrict_ι q (U i).1)
    simp only [Scheme.Hom.comp_base] at h4
    exact h4
  have h1 : (height P : WithBot ℕ∞) ≤ ringKrullDim (Γ(S, (U i).1) ⧸ p) + r := by
    rw [hc9k8_height_spec]
    calc ringKrullDim (MvPolynomial (Fin r) Γ(S, (U i).1) ⧸ P.asIdeal)
        ≤ ringKrullDim (MvPolynomial (Fin r) Γ(S, (U i).1) ⧸ p.map MvPolynomial.C) :=
          ringKrullDim_le_of_surjective (Ideal.Quotient.factor hpP)
            (Ideal.Quotient.factor_surjective hpP)
      _ = ringKrullDim (MvPolynomial (Fin r) (Γ(S, (U i).1) ⧸ p)) :=
          (ringKrullDim_eq_of_ringEquiv
            (MvPolynomial.quotientEquivQuotientMvPolynomial p).toRingEquiv).symm
      _ = ringKrullDim (Γ(S, (U i).1) ⧸ p) + r := by
          rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ENat.card_eq_coe_fintype_card,
            Fintype.card_fin]
          rfl
  have h2 : ringKrullDim (Γ(S, (U i).1) ⧸ p) ≤ height (q.base η) := by
    rw [hp, ← hpt]
    have : IsOpenImmersion (U i).2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec _
    exact a3b3_ringKrullDim_le_height (U i).2.fromSpec _
  have h3 : (height P : WithBot ℕ∞) ≤ ((height (q.base η) + r : ℕ∞) : WithBot ℕ∞) := by
    refine h1.trans ?_
    push_cast
    gcongr
  exact_mod_cast h3

/-- In a chart of a vector bundle, the point over `z` cut out by `p_z[x₁, …, x_r]` lies over `z`
and specializes to every point of the chart lying over a specialization of `z`.
Source: Mathlib, `MvPolynomial.quotientEquivQuotientMvPolynomial` and
`PrimeSpectrum.le_iff_specializes`. -/
theorem a3b3_vb_chartGeneric {r : ℕ} (U : S.affineOpens) (t : Fin r → Γ(E, q ⁻¹ᵁ U.1))
    (hiso : IsIso (a3b3_vbChart q U.1 t)) (z : S) (hz : z ∈ U.1) :
    ∃ ξ : E, q.base ξ = z ∧ ∀ η : E, η ∈ q ⁻¹ᵁ U.1 → z ⤳ q.base η → ξ ⤳ η := by
  set m := a3b3_vbChart q U.1 t
  set pz : Spec Γ(S, U.1) := U.1.toSpecΓ.base ⟨z, hz⟩
  have hprime : (pz.asIdeal.map (MvPolynomial.C : Γ(S, U.1) →+*
      MvPolynomial (Fin r) Γ(S, U.1))).IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    let e := (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin r) pz.asIdeal).symm
    have : pz.asIdeal.IsPrime := pz.isPrime
    exact Function.Injective.isDomain e.toRingEquiv.toRingHom e.injective
  let Pz : Spec (CommRingCat.of (MvPolynomial (Fin r) Γ(S, U.1))) := ⟨_, hprime⟩
  set w := (inv m).base Pz
  have hmw : m.base w = Pz := by
    change (inv m ≫ m).base Pz = Pz
    rw [IsIso.inv_hom_id]
    rfl
  have hU : IsIso U.1.toSpecΓ := inferInstanceAs (IsIso U.2.isoSpec.hom)
  have hTinj : Function.Injective U.1.toSpecΓ.base :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso U.1.toSpecΓ))).injective
  have hιq : ∀ x : (q ⁻¹ᵁ U.1).toScheme, U.1.ι.base ((q ∣_ U.1).base x) = q.base x.1 := by
    intro x
    have h4 := congrArg (fun φ : (q ⁻¹ᵁ U.1).toScheme ⟶ S => φ.base x) (morphismRestrict_ι q U.1)
    simp only [Scheme.Hom.comp_base] at h4
    exact h4
  refine ⟨(q ⁻¹ᵁ U.1).ι.base w, ?_, fun η hη hzη => ?_⟩
  · have h1 := a3b3_vbChart_comap q U.1 t w
    rw [hmw] at h1
    change (pz.asIdeal.map MvPolynomial.C).comap MvPolynomial.C = _ at h1
    rw [a3b3_comap_map_C] at h1
    have h2 : (q ∣_ U.1).base w = ⟨z, hz⟩ := hTinj (PrimeSpectrum.ext h1.symm)
    have h3 := hιq w
    rw [h2] at h3
    exact h3.symm
  · let η' : (q ⁻¹ᵁ U.1).toScheme := ⟨η, hη⟩
    have hle : pz.asIdeal ≤ (U.1.toSpecΓ.base ((q ∣_ U.1).base η')).asIdeal := by
      refine (PrimeSpectrum.le_iff_specializes (R := Γ(S, U.1)) pz _).2 ?_
      have h3 : (⟨z, hz⟩ : U.1.toScheme) ⤳ (q ∣_ U.1).base η' := by
        apply (U.1.ι.isOpenEmbedding.isInducing.specializes_iff).1
        have h6 := hιq η'
        change z ⤳ _
        rw [h6]
        exact hzη
      exact h3.map U.1.toSpecΓ.base.hom.continuous
    have hPz : Pz ⤳ m.base η' := by
      refine (PrimeSpectrum.le_iff_specializes (R := MvPolynomial (Fin r) Γ(S, U.1)) Pz _).1 ?_
      change pz.asIdeal.map MvPolynomial.C ≤ (m.base η').asIdeal
      rw [← a3b3_vbChart_comap q U.1 t η'] at hle
      exact (Ideal.map_mono hle).trans Ideal.map_comap_le
    have h5 : w ⤳ η' := by
      have := hPz.map (inv m).base.hom.continuous
      convert this using 1
      change η' = (m ≫ inv m).base η'
      rw [IsIso.hom_inv_id]
      rfl
    exact h5.map (q ⁻¹ᵁ U.1).ι.base.hom.continuous

/-- The preimage under a vector bundle of the closure of a point `z` is the closure of one point
over `z`: a point over `z` specializing to every point over a specialization of `z`.
Source: theorem `a3b3_vb_chartGeneric`. -/
theorem a3b3_vb_genericFibre {r : ℕ} (h : a3b3_IsVectorBundle q r) (z : S) :
    ∃ ξ : E, q.base ξ = z ∧ ∀ η : E, z ⤳ q.base η → ξ ⤳ η := by
  obtain ⟨ι, U, t, hcov, hiso, -⟩ := h
  obtain ⟨i, hi⟩ := hcov z
  obtain ⟨ξ, hξ, hspec⟩ := a3b3_vb_chartGeneric q (U i) (t i) (hiso i) z hi
  refine ⟨ξ, hξ, fun η hη => ?_⟩
  obtain ⟨j, hj⟩ := hcov (q.base η)
  have hzj : z ∈ (U j).1 := hη.mem_open (U j).1.isOpen hj
  obtain ⟨ξ', hξ', hspec'⟩ := a3b3_vb_chartGeneric q (U j) (t j) (hiso j) z hzj
  have h1 : ξ ⤳ ξ' := hspec ξ' (show q.base ξ' ∈ (U i).1 from hξ' ▸ hi) (hξ' ▸ specializes_rfl)
  exact h1.trans (hspec' η hj hη)

end vb

end HodgeLean.Adapters

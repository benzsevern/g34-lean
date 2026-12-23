module

public import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothDefs
import HodgeLean.Foundations.Library.Families.SmoothLiftOpen
import HodgeLean.Foundations.Library.Families.ThetaModuliSmoothLifts
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_isPullback
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_IsPullback_trans
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_IsPullback_congr_and_id
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_IsPullback_of_isPullback_comp
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback_of_faithfullyFlat_etale
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_thetaTypeLocally_of_isThetaAdapted
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! # Étale cover and descent for theta type over a Weil small lift -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaDescent

/-- A module killed by base change to `R ⧸ I`, with `I ^ 2 = 0`, is zero (Nakayama for a square-zero ideal).
Source: Matsumura, *Commutative Ring Theory* (1986), §2, Thm. 2.2 (Nakayama's lemma; citation not checked
against the text); for a square-zero ideal the argument `M = I • M = I ^ 2 • M` needs no finiteness. -/
private theorem subsingleton_of_subsingleton_quotTensor {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (hI : I ^ 2 = ⊥) [Subsingleton ((R ⧸ I) ⊗[R] M)] : Subsingleton M := by
  have h1 : Subsingleton (M ⧸ (I • (⊤ : Submodule R M))) :=
    (TensorProduct.quotTensorEquivQuotSMul M I).symm.toEquiv.subsingleton
  have h2 : I • (⊤ : Submodule R M) = ⊤ := Submodule.Quotient.subsingleton_iff.mp h1
  have h3 : (⊤ : Submodule R M) = ⊥ := by
    calc (⊤ : Submodule R M) = I • (I • ⊤) := by rw [h2, h2]
      _ = (I ^ 2) • ⊤ := by rw [sq, Submodule.mul_smul]
      _ = ⊥ := by rw [hI, Submodule.bot_smul]
  refine ⟨fun a b => ?_⟩
  rw [(Submodule.eq_bot_iff _).mp h3 a Submodule.mem_top, (Submodule.eq_bot_iff _).mp h3 b Submodule.mem_top]

/-- An ideal `m` with `m + I = R` and `I ^ 2 = 0` is the unit ideal. -/
private theorem eq_top_of_sup_eq_top_of_sq_eq_bot {R : Type*} [CommRing R] {m I : Ideal R} (h : m ⊔ I = ⊤)
    (hI : I ^ 2 = ⊥) : m = ⊤ := by
  refine top_le_iff.mp ?_
  calc (⊤ : Ideal R) = (m ⊔ I) * (m ⊔ I) := by rw [h, Ideal.top_mul]
    _ ≤ m := by
      rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
      rw [← sq, hI]
      exact bot_le

/-- Lift an étale faithfully flat algebra along a surjection with square-zero kernel. -/
private theorem lift_etale {R R₀ : Type} [CommRing R] [CommRing R₀]
    (π : R →+* R₀) (hπ : Function.Surjective π) (hI : RingHom.ker π ^ 2 = ⊥)
    (B₀ : Type) [CommRing B₀] [Algebra R₀ B₀]
    [Algebra.Etale R₀ B₀] [Module.FaithfullyFlat R₀ B₀] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B), Algebra.Etale R B ∧ Module.FaithfullyFlat R B ∧
      ∃ ψ : B →+* B₀, Function.Surjective ψ ∧ ψ.comp (algebraMap R B) = (algebraMap R₀ B₀).comp π ∧
        RingHom.ker ψ = (RingHom.ker π).map (algebraMap R B) := by
  set I := RingHom.ker π with hIdef
  let e : (R ⧸ I) ≃+* R₀ := RingHom.quotientKerEquivOfSurjective hπ
  let alg1 : Algebra (R ⧸ I) R₀ := e.toRingHom.toAlgebra
  let alg2 : Algebra (R ⧸ I) B₀ := ((algebraMap R₀ B₀).comp e.toRingHom).toAlgebra
  have tower : IsScalarTower (R ⧸ I) R₀ B₀ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have he : Algebra.Etale (R ⧸ I) R₀ :=
    Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) (fun _ => rfl))
  have hEt : Algebra.Etale (R ⧸ I) B₀ := Algebra.Etale.comp (R ⧸ I) R₀ B₀
  obtain ⟨B, _, _, hBsm, ⟨φ⟩⟩ := SmoothLift.exists_smooth_lift_of_smooth I hI B₀
  let J := I.map (algebraMap R B)
  let Φ : (B ⧸ J) ≃ₐ[R ⧸ I] B₀ := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).trans φ
  let ψ : B →+* B₀ := Φ.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk J)
  have hcomm : ψ.comp (algebraMap R B) = (algebraMap R₀ B₀).comp π := by
    ext r
    change Φ (Ideal.Quotient.mk J (algebraMap R B r)) = algebraMap R₀ B₀ (π r)
    have h1 : Ideal.Quotient.mk J (algebraMap R B r) =
        algebraMap (R ⧸ I) (B ⧸ J) (Ideal.Quotient.mk I r) := rfl
    rw [h1, AlgEquiv.commutes]
    rfl
  refine ⟨B, inferInstance, inferInstance, ?_, ?_, ψ, ?_, hcomm, ?_⟩
  · rw [Algebra.Etale.iff_formallyUnramified_and_smooth]
    refine ⟨⟨?_⟩, hBsm⟩
    have hU : Algebra.FormallyUnramified (R ⧸ I) ((R ⧸ I) ⊗[R] B) :=
      Algebra.FormallyUnramified.of_equiv φ.symm
    let _ := Algebra.TensorProduct.rightAlgebra (R := R) (A := R ⧸ I) (B := B)
    have : Subsingleton ((R ⧸ I) ⊗[R] Ω[B⁄R]) :=
      (KaehlerDifferential.tensorKaehlerEquivBase R (R ⧸ I) B ((R ⧸ I) ⊗[R] B)).toEquiv.subsingleton
    exact subsingleton_of_subsingleton_quotTensor I hI
  · refine (Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top R B).mpr ⟨inferInstance, fun m hm => ?_⟩
    have hm' : m.map (algebraMap R B) = ⊤ := by
      rw [Ideal.smul_top_eq_map] at hm
      exact (Submodule.restrictScalars_eq_top_iff _ _ _).mp hm
    have h0 : (m.map π).map (algebraMap R₀ B₀) = ⊤ := by
      rw [Ideal.map_map, ← hcomm, ← Ideal.map_map, hm', Ideal.map_top]
    have h1 : m.map π = ⊤ := by
      refine ((Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top R₀ B₀).mp (inferInstance : Module.FaithfullyFlat R₀ B₀)).2 _ ?_
      rw [Ideal.smul_top_eq_map, h0]
      rfl
    have h2 : m ⊔ I = ⊤ := by
      have h := Ideal.comap_map_of_surjective π hπ m
      rw [h1, Ideal.comap_top, ← RingHom.ker_eq_comap_bot] at h
      exact h.symm
    exact eq_top_of_sup_eq_top_of_sq_eq_bot h2 hI
  · exact Φ.toRingEquiv.surjective.comp Ideal.Quotient.mk_surjective
  · ext x
    rw [RingHom.mem_ker]
    change Φ.toRingEquiv (Ideal.Quotient.mk J x) = 0 ↔ x ∈ J
    rw [map_eq_zero_iff _ Φ.toRingEquiv.injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Over a local base, the polarization comparison over an open neighborhood of the closed point
gives a global comparison, so a local pullback morphism exhibits a pullback.
Source: FLT port of anthropics/fermats-last-theorem at 6e837e75, `PolarisedAbelianScheme.IsPullback` and
`Polarisation.locIsoOnBase_iff_nonempty_iso_of_field` (checked against source). -/
private theorem isPullback_of_isLocalPullbackHom_of_isLocalRing {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S']
    [IsLocalRing S'] (φ : S →+* S') (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
    (c : u'.A ⟶ u.A)
    (hc : SatisfyingUniversalFamily.IsLocalPullbackHom (Spec.map (CommRingCat.ofHom φ)) u u' c) :
    PolarisedAbelianScheme.IsPullback φ u u' := by
  obtain ⟨hsq, hmul, hP, hloc⟩ := hc
  refine ⟨c, hsq, hmul, hP, ?_⟩
  obtain ⟨U, hsU, ⟨e⟩⟩ := hloc (IsLocalRing.closedPoint S')
  let V : u'.A.Opens := u'.f ⁻¹ᵁ U
  have hV : ∀ x : u'.A, x ∈ V := by
    intro x
    show u'.f x ∈ U
    exact (IsLocalRing.specializes_closedPoint (R := S') (u'.f x)).mem_open U.2 hsU
  have : IsIso V.ι := by
    rw [isIso_iff_isOpenImmersion_and_epi_base]
    refine ⟨inferInstance, ?_⟩
    rw [TopCat.epi_iff_surjective]
    intro x
    exact ⟨⟨x, hV x⟩, rfl⟩
  let E : Scheme.Modules.pullback V.ι ⋙ Scheme.Modules.pullback (inv V.ι) ≅ 𝟭 u'.A.Modules :=
    Scheme.Modules.pullbackComp (inv V.ι) V.ι ≪≫ Scheme.Modules.pullbackCongr (IsIso.inv_hom_id V.ι) ≪≫
      Scheme.Modules.pullbackId u'.A
  exact ⟨(E.app ((Scheme.Modules.pullback c).obj u.pol)).symm ≪≫
    (Scheme.Modules.pullback (inv V.ι)).mapIso e ≪≫ E.app u'.pol⟩

/-- The image of a primitive `(N+1)`-th root of unity of `ℂ` in any ring satisfies the root-of-unity hypotheses of
`PolarisedAbelianScheme.ThetaTypeLocally`.
Source: Mathlib `IsPrimitiveRoot.pow_ne_one_of_pos_of_lt`; FLT port at 6e837e75, `ThetaTypeLocally` (checked against
source). -/
private theorem rootOfUnity_map_hyps {N : ℕ} {A : Type} [CommRing A] (φ : ℂ →+* A) {z : ℂ} (hz : IsPrimitiveRoot z (N + 1)) :
    (φ z) ^ (N + 1) = 1 ∧ ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - (φ z) ^ j) := by
  refine ⟨?_, fun j hj0 hjN ↦ ?_⟩
  · rw [← map_pow, hz.pow_eq_one, map_one]
  · have h' : IsUnit (φ (1 - z ^ j)) :=
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hj0.ne' hjN).symm)).map φ
    rwa [map_sub, map_one, map_pow] at h'

/-- Theta type passes to a polarized lift across a square-zero surjection of local rings if an
adapted frame lifts after passing to the lifted étale cover.
Source: FLT port at 6e837e75, `thetaTypeLocally_of_isThetaAdapted` and
`thetaTypeLocally_of_isPullback_of_faithfullyFlat_etale` (checked against source). -/
public theorem thetaTypeLocally_of_frame_lift_of_ker_sq_eq_bot
    {g N n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    (liftFrame :
      ∀ (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
        {B B₀ : Type} [CommRing B] [IsNoetherianRing B] [CommRing B₀]
        (ψ : B →+* B₀), Function.Surjective ψ →
        RingHom.ker ψ ^ 2 = ⊥ → IsUnit ((N + 1 : ℕ) : B) →
        ∀ (u : PolarisedAbelianScheme g (N + 1) n B) (Y₀ : FramedPolarisedAbelianScheme g N n B₀),
          PolarisedAbelianScheme.IsPullback ψ u Y₀.toPolarisedAbelianScheme → Y₀.IsThetaAdapted δ e →
          ∃ Y : FramedPolarisedAbelianScheme g N n B,
            PolarisedAbelianScheme.IsPullback (RingHom.id B) u Y.toPolarisedAbelianScheme ∧
              Y.IsThetaAdapted δ e)
    {T' T : Type} [CommRing T'] [IsLocalRing T'] [IsNoetherianRing T'] [CommRing T]
    [Nontrivial T] [Algebra ℂ T'] [Algebra ℂ T]
    (π : T' →+* T) (hπ : Function.Surjective π) (hI2 : RingHom.ker π ^ 2 = ⊥)
    (X' : PolarisedAbelianScheme g (N + 1) n T') (X : PolarisedAbelianScheme g (N + 1) n T)
    (c : X.A ⟶ X'.A)
    (hc : SatisfyingUniversalFamily.IsLocalPullbackHom (Spec.map (CommRingCat.ofHom π)) X' X c)
    (hX : PolarisedAbelianScheme.ThetaTypeLocally δ T X) :
    PolarisedAbelianScheme.ThetaTypeLocally δ T' X' := by
  have : IsLocalRing T := IsLocalRing.of_surjective' π hπ
  have hpb : PolarisedAbelianScheme.IsPullback π X' X :=
    isPullback_of_isLocalPullbackHom_of_isLocalRing π X' X c hc
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (N + 1) :=
    ⟨_, Complex.isPrimitiveRoot_exp (N + 1) (Nat.succ_ne_zero N)⟩
  obtain ⟨hzT1, hzT2⟩ := rootOfUnity_map_hyps (algebraMap ℂ T) hz
  have hδd : ∏ i, δ i = N + 1 :=
    ThetaModuliSmooth.prod_eq_of_thetaTypeLocally δ X hX (algebraMap ℂ T z) hzT1 hzT2
  obtain ⟨R₀', _, _, hff₀, het₀, Y₀, e, hY₀, had₀⟩ := hX T (algebraMap ℂ T z) hzT1 hzT2
  letI := het₀
  letI := hff₀
  obtain ⟨S', _, _, hetS, hffS, ψ, hψ, hψc, hψk⟩ := lift_etale π hπ hI2 R₀'
  obtain ⟨X'S, hX'S⟩ := PolarisedAbelianScheme.exists_isPullback (algebraMap T' S') X'
  have h1 : PolarisedAbelianScheme.IsPullback (((algebraMap T R₀').comp (algebraMap T T)).comp π) X'
      Y₀.toPolarisedAbelianScheme :=
    PolarisedAbelianScheme.IsPullback.trans π _ X' X Y₀.toPolarisedAbelianScheme hpb hY₀
  have h2 : PolarisedAbelianScheme.IsPullback (ψ.comp (algebraMap T' S')) X' Y₀.toPolarisedAbelianScheme := by
    refine PolarisedAbelianScheme.IsPullback.congr_and_id.1 _ _ _ _ ?_ h1
    rw [hψc, Algebra.algebraMap_self, RingHom.comp_id]
  have h3 : PolarisedAbelianScheme.IsPullback ψ X'S Y₀.toPolarisedAbelianScheme :=
    PolarisedAbelianScheme.IsPullback.of_isPullback_comp (algebraMap T' S') ψ X' X'S
      Y₀.toPolarisedAbelianScheme h2 hX'S
  letI := hetS
  letI := hffS
  letI : IsNoetherianRing S' := Algebra.FiniteType.isNoetherianRing T' S'
  have hψ2 : RingHom.ker ψ ^ 2 = ⊥ := by
    rw [hψk, ← Ideal.map_pow, hI2, Ideal.map_bot]
  let φS : ℂ →+* S' := (algebraMap T' S').comp (algebraMap ℂ T')
  have hunit : IsUnit ((N + 1 : ℕ) : S') := by
    have h := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N) : ((N + 1 : ℕ) : ℂ) ≠ 0)).map φS
    rwa [map_natCast] at h
  obtain ⟨Y, hYpb, hYad⟩ := liftFrame e ψ hψ hψ2 hunit X'S Y₀ h3 had₀
  have h4 : PolarisedAbelianScheme.IsPullback (algebraMap T' S') X' Y.toPolarisedAbelianScheme :=
    PolarisedAbelianScheme.IsPullback.congr_and_id.1 _ _ _ _ (RingHom.id_comp _)
      (PolarisedAbelianScheme.IsPullback.trans _ _ X' X'S Y.toPolarisedAbelianScheme hX'S hYpb)
  obtain ⟨hz1, hz2⟩ := rootOfUnity_map_hyps (RingHom.id ℂ) hz
  have hθ : PolarisedAbelianScheme.ThetaTypeLocally δ S' Y.toPolarisedAbelianScheme :=
    FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted δ hδd e ℂ z hz1 hz2 S'
      (Spec.map (CommRingCat.ofHom φS)) Y hYad
  exact PolarisedAbelianScheme.thetaTypeLocally_of_isPullback_of_faithfullyFlat_etale δ S' X'
    Y.toPolarisedAbelianScheme h4 hθ

#print axioms thetaTypeLocally_of_frame_lift_of_ker_sq_eq_bot

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftThetaDescent

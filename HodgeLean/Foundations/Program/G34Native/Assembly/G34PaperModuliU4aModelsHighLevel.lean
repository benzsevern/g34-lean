module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliU4aModelsDefs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isPullback_type0
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_thetaTypeLocally_of_isThetaAdapted
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_PolarisedAbelianScheme_thetaTypeLocally_of_isPullback
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Finite split affine models of the forget-frame map at level at least three
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open scoped BigOperators

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4aModelsHighLevel

open G34PaperModuliU4aModels

/-- Base change of a point factoring through a subscheme gives the same factorization after precomposition.
Source: Mathlib v4.36.0, `CategoryTheory.Category.assoc` and `CategoryTheory.whisker_eq`. -/
private theorem affinePoint_lift_of_precomposition {S W X Y : Scheme.{0}} (u : S ⟶ W)
    (ι : X ⟶ Y) (z : W ⟶ X) (a : W ⟶ Y) (a' : S ⟶ Y)
    (hz : z ≫ ι = a) (ha : a' = u ≫ a) :
    ∃ z' : S ⟶ X, z' ≫ ι = a' :=
  ⟨u ≫ z, (Category.assoc _ _ _).trans ((whisker_eq u hz).trans ha.symm)⟩

/-- Projecting after a section recovers the original base point.
Source: Mathlib v4.36.0, `CategoryTheory.Category.assoc` and `CategoryTheory.Category.comp_id`. -/
private theorem comp_projection_of_section {S T W P : Scheme.{0}} (l : S ⟶ T) (a : T ⟶ W)
    (p : P ⟶ W) (σ : W ⟶ P) (hσ : σ ≫ p = 𝟙 W) :
    (l ≫ a ≫ σ) ≫ p = l ≫ a :=
  (Category.assoc _ _ _).trans
    (whisker_eq l ((Category.assoc _ _ _).trans
      ((whisker_eq a hσ).trans (Category.comp_id a))))

private theorem isIso_sigmaDesc_of_sections {W P : Scheme.{0}} {Γ : Type}
    (p : P ⟶ W) (σ : Γ → (W ⟶ P)) (hσ : ∀ γ, σ γ ≫ p = 𝟙 W)
    (hfree : ∀ (T : Type) [CommRing T] [Nontrivial T] (x : Spec (CommRingCat.of T) ⟶ W)
      (γ γ' : Γ), x ≫ σ γ = x ≫ σ γ' → γ = γ')
    (hloc : ∀ (T : Type) [CommRing T] (x : Spec (CommRingCat.of T) ⟶ P),
      ∃ (m : ℕ) (r : Fin m → T), Ideal.span (Set.range r) = ⊤ ∧ ∀ j, ∃ γ : Γ,
        Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (r j)))) ≫ x =
          Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (r j)))) ≫ x ≫ p ≫ σ γ) :
    IsIso (Sigma.desc σ) := by
  have hbranch {Z : Scheme.{0}} (x : Z ⟶ W) (γ γ' : Γ) (h : x ≫ σ γ = x ≫ σ γ') :
      x ≫ Sigma.ι (fun _ : Γ ↦ W) γ = x ≫ Sigma.ι (fun _ : Γ ↦ W) γ' := by
    by_cases he : γ = γ'
    · rw [he]
    · have : IsEmpty Z := ⟨fun z ↦ he (hfree (Z.residueField z) (Z.fromSpecResidueField z ≫ x) γ γ'
        ((Category.assoc _ _ _).trans ((whisker_eq (Z.fromSpecResidueField z) h).trans
          (Category.assoc _ _ _).symm)))⟩
      exact isInitialOfIsEmpty.hom_ext _ _
  choose m r hr hlocal using fun i : P.affineOpenCover.I₀ ↦ hloc _ (P.affineOpenCover.f i)
  choose γ hγ using hlocal
  let V : P.OpenCover := P.affineOpenCover.openCover.bind fun i ↦
    (Scheme.affineOpenCoverOfSpanRangeEqTop (r i) (hr i)).openCover
  have hk (k : V.I₀) : V.f k = V.f k ≫ p ≫ σ (γ k.1 k.2) := by
    obtain ⟨i, j⟩ := k
    exact (hγ i j).trans (Category.assoc _ _ _).symm
  have hglue {Z : Scheme.{0}} (w : Z ⟶ P) (a b : Γ)
      (ha : w ≫ p ≫ σ a = w) (hb : w ≫ p ≫ σ b = w) :
      w ≫ p ≫ Sigma.ι (fun _ : Γ ↦ W) a = w ≫ p ≫ Sigma.ι (fun _ : Γ ↦ W) b := by
    simpa only [Category.assoc] using hbranch (w ≫ p) a b
      ((Category.assoc _ _ _).trans (ha.trans (hb.symm.trans (Category.assoc _ _ _).symm)))
  let liftChart (k : V.I₀) := V.f k ≫ p ≫ Sigma.ι (fun _ : Γ ↦ W) (γ k.1 k.2)
  have hoverlap (k l : V.I₀) :
      pullback.fst (V.f k) (V.f l) ≫ liftChart k =
        pullback.snd (V.f k) (V.f l) ≫ liftChart l := by
    have hw : pullback.fst (V.f k) (V.f l) ≫ V.f k =
        pullback.snd (V.f k) (V.f l) ≫ V.f l := pullback.condition
    have h := hglue (pullback.fst (V.f k) (V.f l) ≫ V.f k) (γ k.1 k.2) (γ l.1 l.2)
      (by simpa only [Category.assoc] using whisker_eq (pullback.fst (V.f k) (V.f l)) (hk k).symm)
      (by rw [hw]; simpa only [Category.assoc] using
        whisker_eq (pullback.snd (V.f k) (V.f l)) (hk l).symm)
    calc
      _ = (pullback.fst (V.f k) (V.f l) ≫ V.f k) ≫ p ≫
          Sigma.ι (fun _ : Γ ↦ W) (γ k.1 k.2) := (Category.assoc _ _ _).symm
      _ = (pullback.fst (V.f k) (V.f l) ≫ V.f k) ≫ p ≫
          Sigma.ι (fun _ : Γ ↦ W) (γ l.1 l.2) := h
      _ = _ := by rw [hw]; exact Category.assoc _ _ _
  let ψ := V.glueMorphisms liftChart hoverlap
  have hψ (k : V.I₀) : V.f k ≫ ψ = liftChart k := V.ι_glueMorphisms _ hoverlap k
  have hψ_right : ψ ≫ Sigma.desc σ = 𝟙 P := by
    refine V.hom_ext _ _ fun k ↦ ?_
    rw [← Category.assoc, hψ, Category.comp_id]
    simpa only [liftChart, Category.assoc, Sigma.ι_comp_desc] using (hk k).symm
  refine ⟨⟨ψ, ?_, hψ_right⟩⟩
  refine Sigma.hom_ext _ _ fun a ↦ ?_
  simp only [Sigma.ι_comp_desc_assoc, Category.comp_id]
  refine Scheme.Cover.hom_ext (V.pullback₁ (σ a)) _ _ fun k ↦ ?_
  change pullback.fst (σ a) (V.f k) ≫ σ a ≫ ψ =
    pullback.fst (σ a) (V.f k) ≫ Sigma.ι (fun _ : Γ ↦ W) a
  let t := pullback.fst (σ a) (V.f k)
  let w := pullback.snd (σ a) (V.f k)
  have hw : t ≫ σ a = w ≫ V.f k := pullback.condition
  have hwp : (w ≫ V.f k) ≫ p = t := by rw [← hw, Category.assoc, hσ, Category.comp_id]
  have h := hglue (w ≫ V.f k) (γ k.1 k.2) a
    (by simpa only [Category.assoc] using whisker_eq w (hk k).symm)
    (by rw [← Category.assoc, hwp, hw])
  change t ≫ σ a ≫ ψ = t ≫ _
  calc
    _ = (w ≫ V.f k) ≫ ψ :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ) hw)
    _ = (w ≫ V.f k) ≫ p ≫ Sigma.ι (fun _ : Γ ↦ W) (γ k.1 k.2) :=
      (Category.assoc _ _ _).trans ((whisker_eq w (hψ k)).trans (Category.assoc _ _ _).symm)
    _ = (w ≫ V.f k) ≫ p ≫ Sigma.ι (fun _ : Γ ↦ W) a := h
    _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Sigma.ι (fun _ : Γ ↦ W) a) hwp)

private theorem finiteSplit_model_of_sections {R : Type} [CommRing R] {P : Scheme.{0}}
    {Γ : Type} [Finite Γ] (p : P ⟶ Spec (CommRingCat.of R))
    (σ : Γ → (Spec (CommRingCat.of R) ⟶ P)) (hσ : ∀ γ, σ γ ≫ p = 𝟙 _)
    (hiso : IsIso (Sigma.desc σ)) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A), Algebra.IsFiniteSplit R A ∧
      ∃ e : P ≅ Spec (CommRingCat.of A),
        e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = p := by
  let ρ := sigmaSpec (fun _ : Γ ↦ CommRingCat.of R)
  let e := (asIso (Sigma.desc σ)).symm ≪≫ asIso ρ
  refine ⟨Γ → R, inferInstance, inferInstance, inferInstance, e, ?_⟩
  refine (cancel_epi (Sigma.desc σ)).1 ?_
  refine Sigma.hom_ext _ _ fun γ ↦ ?_
  have he : Sigma.desc σ ≫ e.hom = ρ := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, asIso_inv, IsIso.hom_inv_id_assoc, asIso_hom]
  rw [← Category.assoc (Sigma.desc σ), he, ← Category.assoc, ι_sigmaSpec,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have heval : (Pi.evalRingHom (fun _ : Γ ↦ R) γ).comp (algebraMap R (Γ → R)) = RingHom.id R :=
    RingHom.ext fun _ ↦ rfl
  simp only [heval, CommRingCat.ofHom_id, Spec.map_id, Sigma.ι_comp_desc_assoc, hσ]

/-- The finite FLT action gives a finite split algebra over each faithfully flat affine chart.
Source: FLT at `6e837e75`, `exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq`
and `exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally`; Mathlib v4.36.0,
`Scheme.Cover.glueMorphisms` and `AlgebraicGeometry.sigmaSpec` (checked against source). -/
theorem forgetFrame_affineFiniteEtaleModels_for_flt {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i))) (hn : 3 ≤ n)
    {H Hθ M : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    (ι : Hθ ⟶ H) (hιc : IsClosedImmersion ι)
    (hιθ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S),
      X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1)
    (hM : PolarisedAbelianScheme.Satisfying.IsFineModuli g (N + 1) n
      (PolarisedAbelianScheme.ThetaTypeLocally δ) M πM pt)
    (κ : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hκ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ κ.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1) :
    HasAffineFiniteEtaleModels κ.left := by
  intro i
  have : IsClosedImmersion ι := hιc
  have hδd : ∏ i, δ i = N + 1 := by
    simpa only [Fintype.card_fin, Fintype.card_pi, ZMod.card] using (Fintype.card_congr e).symm
  have hprim2 := Complex.isPrimitiveRoot_exp (2 * (N + 1)) (by omega)
  have hprim := IsPrimitiveRoot.pow (a := 2) (b := N + 1) (by omega) hprim2 rfl
  obtain ⟨ζ, ω, hζ, hζu, hω⟩ : ∃ ζ ω : ℂ, ζ ^ (N + 1) = 1 ∧
      (∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j)) ∧ ω ^ 2 = ζ :=
    ⟨_, _, hprim.pow_eq_one,
      fun j hj0 hjN ↦
        isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt hj0.ne' hjN).symm),
      rfl⟩
  have hn' : IsUnit ((n : ℕ) : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hd : IsUnit ((N + 1 : ℕ) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))
  obtain ⟨Γ, _, _, act, hval, hθ, hone, hmul, hiso, hbc, hfree, htrans⟩ :=
    FramedPolarisedAbelianScheme.exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq
      g N n δ hδd e hn ℂ hn' hd ζ hζ hζu ω hω
  let m := M.affineOpenCover.f i
  obtain ⟨X, hX⟩ := hM.pt_surjective (M.affineOpenCover.X i) (m ≫ πM) ⟨m, rfl⟩
  obtain ⟨R, hR, algR, hff, F, hFθ, hF⟩ :=
    PolarisedAbelianScheme.exists_faithfullyFlat_isThetaAdapted_isPullback_of_thetaTypeLocally
      δ hδd e ℂ ζ hζ hζu (M.affineOpenCover.X i) (m ≫ πM) X.val X.prop
  let baseMap := @algebraMap (M.affineOpenCover.X i) R _ _ algR
  let W := Spec (CommRingCat.of R)
  let v := Spec.map (CommRingCat.ofHom baseMap)
  let b := v ≫ m
  let s := v ≫ m ≫ πM
  let f := κ.left
  let p := pullback.snd f b
  let q := pullback.fst f b
  have hpb : q ≫ f = p ≫ b := pullback.condition
  have hκover : f ≫ πM = ι ≫ πH := Over.w κ
  have hs : b ≫ πM = s := Category.assoc _ _ _
  obtain ⟨z₀, hz₀⟩ := (hιθ R s F).1 hFθ
  have hex (γ : Γ) : ∃ z : W ⟶ Hθ, z ≫ ι = (ptH R s (act R s γ F)).1 :=
    (hιθ R s _).1 (hθ R s γ F hFθ)
  choose z hz using hex
  have hzover (γ : Γ) : z γ ≫ f = b := by
    have hγpb : PolarisedAbelianScheme.IsPullback baseMap X.val
        (act R s γ F).toPolarisedAbelianScheme := by
      rw [hval]
      exact hF
    have hγθ := PolarisedAbelianScheme.thetaTypeLocally_of_isPullback δ
      baseMap X.val _ hγpb X.prop
    exact (hκ R s _ hγθ (z γ) (hz γ)).trans
      ((hM.pt_pullback (M.affineOpenCover.X i) R baseMap (m ≫ πM) s rfl X ⟨_, hγθ⟩ hγpb).trans
        (whisker_eq v (congrArg Subtype.val hX)))
  let σ (γ : Γ) : W ⟶ pullback f b :=
    pullback.lift (z γ) (𝟙 W) ((hzover γ).trans (Category.id_comp b).symm)
  have hσ (γ : Γ) : σ γ ≫ p = 𝟙 W := pullback.lift_snd _ _ _
  have hσq (γ : Γ) : σ γ ≫ q = z γ := pullback.lift_fst _ _ _
  have hσqι (γ : Γ) : σ γ ≫ q ≫ ι = z γ ≫ ι :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ι) (hσq γ))
  have hpoints (T : Type) [CommRing T] (φ : R →+* T)
      (Y : FramedPolarisedAbelianScheme g N n T) (hY : FramedPolarisedAbelianScheme.IsPullback φ F Y) :
      Y.IsThetaAdapted δ e ∧ ∀ γ : Γ,
        (ptH T (Spec.map (CommRingCat.ofHom φ) ≫ s)
          (act T (Spec.map (CommRingCat.ofHom φ) ≫ s) γ Y)).1 =
          Spec.map (CommRingCat.ofHom φ) ≫ z γ ≫ ι := by
    let u := Spec.map (CommRingCat.ofHom φ)
    have hYpt : (ptH T (u ≫ s) Y).1 = u ≫ (ptH R s F).1 :=
      hH.pt_pullback R T φ s (u ≫ s) rfl F Y hY
    refine ⟨(hιθ T (u ≫ s) Y).2 (affinePoint_lift_of_precomposition u ι z₀ _ _ hz₀ hYpt), ?_⟩
    intro γ
    exact (hH.pt_pullback R T φ s _ rfl _ _ (hbc R T φ s _ rfl γ F Y hY)).trans
      (whisker_eq _ (hz γ).symm)
  have hfreeSections (T : Type) [CommRing T] [Nontrivial T] (x : Spec (CommRingCat.of T) ⟶ W)
      (γ γ' : Γ) (he : x ≫ σ γ = x ≫ σ γ') : γ = γ' := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective x
    obtain ⟨Y, hY⟩ := FramedPolarisedAbelianScheme.exists_isPullback_type0 φ.hom F
    obtain ⟨hYθ, hYpt⟩ := hpoints T φ.hom Y hY
    let t := Spec.map φ ≫ s
    have hbranches : Spec.map φ ≫ z γ ≫ ι = Spec.map φ ≫ z γ' ≫ ι := by
      simpa only [Category.assoc, hσqι] using congrArg (· ≫ q ≫ ι) he
    have hpt : ptH T t (act T t γ Y) = ptH T t (act T t γ' Y) :=
      Subtype.ext ((hYpt γ).trans (hbranches.trans (hYpt γ').symm))
    have hmove := hiso T t γ'⁻¹ _ _ (hH.pt_injective T t _ _ hpt)
    have hm := hH.pt_iso T t _ _ (hmul T t γ'⁻¹ γ Y)
    have hm' := hH.pt_iso T t _ _ (hmul T t γ'⁻¹ γ' Y)
    rw [inv_mul_cancel] at hm'
    have hp := hm.trans ((hH.pt_iso T t _ _ hmove).trans
      (hm'.symm.trans (hH.pt_iso T t _ _ (hone T t Y))))
    exact (inv_mul_eq_one.mp (hfree T t (γ'⁻¹ * γ) Y hYθ (hH.pt_injective T t _ _ hp))).symm
  have hloc (T : Type) [CommRing T] (x : Spec (CommRingCat.of T) ⟶ pullback f b) :
      ∃ (k : ℕ) (r : Fin k → T), Ideal.span (Set.range r) = ⊤ ∧ ∀ j, ∃ γ : Γ,
        Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (r j)))) ≫ x =
          Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (r j)))) ≫ x ≫ p ≫ σ γ := by
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (x ≫ p)
    let t := Spec.map φ ≫ s
    have hxt : (x ≫ q ≫ ι) ≫ πH = t := by
      change (x ≫ q ≫ ι) ≫ πH = Spec.map φ ≫ s
      simpa only [Category.assoc, hκover] using
        calc
          x ≫ ((q ≫ f) ≫ πM) = x ≫ ((p ≫ b) ≫ πM) :=
            whisker_eq x (congrArg (· ≫ πM) hpb)
          _ = Spec.map φ ≫ s := by rw [Category.assoc, hs, ← Category.assoc, hφ]
    obtain ⟨Z, hZ⟩ := hH.pt_surjective T t ⟨x ≫ q ≫ ι, hxt⟩
    have hZpt : (ptH T t Z).1 = x ≫ q ≫ ι := congrArg Subtype.val hZ
    have hZθ : Z.IsThetaAdapted δ e := (hιθ T t Z).2 ⟨x ≫ q, by rw [Category.assoc, hZpt]⟩
    obtain ⟨Y, hY⟩ := FramedPolarisedAbelianScheme.exists_isPullback_type0 φ.hom F
    obtain ⟨hYθ, hYpt⟩ := hpoints T φ.hom Y hY
    have hTT (V : FramedPolarisedAbelianScheme g N n T) (hV : V.IsThetaAdapted δ e) :
        PolarisedAbelianScheme.ThetaTypeLocally δ T V.toPolarisedAbelianScheme :=
      FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted δ hδd e ℂ ζ hζ hζu T t V hV
    have hYθ' := hTT (act T t 1 Y) (hθ T t 1 Y hYθ)
    have hYpp : (pt T t ⟨(act T t 1 Y).toPolarisedAbelianScheme, hYθ'⟩).1 = x ≫ p ≫ b := by
      calc
        _ = (Spec.map φ ≫ z 1) ≫ f :=
          (hκ T t _ hYθ' (Spec.map φ ≫ z 1) ((Category.assoc _ _ _).trans (hYpt 1).symm)).symm
        _ = Spec.map φ ≫ b := (Category.assoc _ _ _).trans (whisker_eq _ (hzover 1))
        _ = x ≫ p ≫ b := (congrArg (· ≫ b) hφ).trans (Category.assoc _ _ _)
    have hZpp : (pt T t ⟨Z.toPolarisedAbelianScheme, hTT Z hZθ⟩).1 = x ≫ p ≫ b := by
      rw [← hκ T t Z (hTT Z hZθ) (x ≫ q) ((Category.assoc _ _ _).trans hZpt.symm),
        Category.assoc, hpb]
    have hYZ : PolarisedAbelianScheme.Iso Y.toPolarisedAbelianScheme Z.toPolarisedAbelianScheme := by
      have hYZ' := hM.pt_injective T t ⟨_, hYθ'⟩ ⟨_, hTT Z hZθ⟩
        (Subtype.ext (hYpp.trans hZpp.symm))
      change PolarisedAbelianScheme.Iso (act T t 1 Y).toPolarisedAbelianScheme
        Z.toPolarisedAbelianScheme at hYZ'
      rw [hval] at hYZ'
      exact hYZ'
    obtain ⟨k, r, hr, hj⟩ := htrans T t Y Z hYθ hZθ hYZ
    refine ⟨k, r, hr, fun j ↦ ?_⟩
    let L := Localization.Away (r j)
    let l := Spec.map (CommRingCat.ofHom (algebraMap T L))
    obtain ⟨Yj, hYj⟩ := FramedPolarisedAbelianScheme.exists_isPullback_type0 (algebraMap T L) Y
    obtain ⟨Zj, hZj⟩ := FramedPolarisedAbelianScheme.exists_isPullback_type0 (algebraMap T L) Z
    obtain ⟨γ, hγ⟩ := hj j Yj Zj hYj hZj
    refine ⟨γ, pullback.hom_ext ?_ ?_⟩
    · refine (cancel_mono ι).1 ?_
      have hactj := hH.pt_pullback T L (algebraMap T L) t (l ≫ t) rfl _ _
        (hbc T L (algebraMap T L) t (l ≫ t) rfl γ Y Yj hYj)
      have hZjpt := hH.pt_pullback T L (algebraMap T L) t (l ≫ t) rfl Z Zj hZj
      have heq : l ≫ Spec.map φ ≫ z γ ≫ ι = l ≫ x ≫ q ≫ ι :=
        (whisker_eq l (hYpt γ)).symm.trans
          (hactj.symm.trans ((congrArg Subtype.val (hH.pt_iso L (l ≫ t) _ _ hγ)).trans
            (hZjpt.trans (whisker_eq l hZpt))))
      have hlocal : l ≫ x ≫ p ≫ z γ ≫ ι = l ≫ x ≫ q ≫ ι :=
        (whisker_eq l ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z γ ≫ ι) hφ.symm))).trans heq
      change ((l ≫ x) ≫ q) ≫ ι = ((l ≫ x ≫ p ≫ σ γ) ≫ q) ≫ ι
      simpa only [Category.assoc, hσqι] using hlocal.symm
    · change (l ≫ x) ≫ p = (l ≫ x ≫ p ≫ σ γ) ≫ p
      exact (Category.assoc l x p).trans (comp_projection_of_section l (x ≫ p) p (σ γ) (hσ γ)).symm
  have hsplit := isIso_sigmaDesc_of_sections p σ hσ hfreeSections hloc
  obtain ⟨A, hARing, hAAlg, hA, iso, hiso⟩ := finiteSplit_model_of_sections p σ hσ hsplit
  exact ⟨R, hR, algR, hff, A, hARing, hAAlg, hA, iso, hiso⟩

end HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4aModelsHighLevel

end

#print axioms HodgeLean.Foundations.Program.G34Native.G34PaperModuliU4aModelsHighLevel.forgetFrame_affineFiniteEtaleModels_for_flt

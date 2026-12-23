module

public import HodgeLean.Foundations.Library.Families.ForgetFrameEtaleDefs
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isPullback_type0
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_FramedPolarisedAbelianScheme_thetaTypeLocally_of_isThetaAdapted
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_existsUnique_hom_over_of_forall_schemeHomOver
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # A2-W unit U5 (S2): FLT's action on the points of the theta-adapted locus (body)

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.148-150, lem:locus l.354-360.

- `hom_eq_of_comp_affinePoints_eq` (generic): two maps `Z₁ ⟶ Z₂` of schemes over `Spec R` that agree on every affine
  point `Spec T ⟶ Z₁` are equal (the uniqueness clause of FLT's `existsUnique_hom_over_of_forall_schemeHomOver`).
- `forgetFrame_pointAction_of_flt`: `forgetFrame_pointAction_target`. FLT's finite group `Γ` acts on framed objects
  (`exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq` at `B = ℂ`, `ω = exp (2πi/(2(N+1)))`,
  `ζ = ω ^ 2`). On points of `Hθ`, `γ` sends the point of a theta-adapted object `X` to the point of
  `γ • X`; this is natural in the ring, so FLT's `existsUnique_hom_over_of_forall_schemeHomOver` makes it a map
  `a γ : Hθ ⟶ Hθ` over `Spec ℂ` with `pt (γ • X) = pt X ≫ a γ`. Then `a γ` is over `M` (the action keeps the polarised
  object), free on points over nonzero rings (FLT's freeness, with `pt (γ'⁻¹ • γ • X) = pt X ≫ a γ ≫ a γ'⁻¹`), and
  Zariski-locally transitive (FLT's local transitivity, with the base change of framed objects
  `exists_isPullback_type0` and `pt_pullback`). FLT's own `exists_monoidHom_aut_forall_pt_act_eq_of_isFineModuli` is
  not applied: it asks for `IsSeparated` of the structure map, which the binders do not give (its proof does not use
  it).

Claimed: `forgetFrame_pointAction_target` from FLT's theorems.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

universe u

/-- **Maps of schemes are determined by affine points.** Two maps `f₁ f₂ : Z₁ ⟶ Z₂` of schemes over `Spec R`, with
`f₁` over `Spec R`, that agree after composing with every `x : Spec T ⟶ Z₁` are equal.
Source: FLT port at 6e837e75 (2026), `AlgebraicGeometry.Scheme.existsUnique_hom_over_of_forall_schemeHomOver`
(uniqueness clause; checked against source). -/
theorem hom_eq_of_comp_affinePoints_eq {R : Type u} [CommRing R] {Z₁ Z₂ : Scheme.{u}}
    (ζ₁ : Z₁ ⟶ Spec (CommRingCat.of R)) (ζ₂ : Z₂ ⟶ Spec (CommRingCat.of R)) (f₁ f₂ : Z₁ ⟶ Z₂)
    (hf₁ : f₁ ≫ ζ₂ = ζ₁)
    (h : ∀ (T : Type u) [CommRing T] (x : Spec (CommRingCat.of T) ⟶ Z₁), x ≫ f₁ = x ≫ f₂) : f₁ = f₂ := by
  obtain ⟨ε, -, -, huniq⟩ := Scheme.existsUnique_hom_over_of_forall_schemeHomOver ζ₁ ζ₂
    (fun T _ φ x ↦ ⟨x.1 ≫ f₁, by rw [Category.assoc, hf₁, x.2]⟩)
    (fun T T' _ _ φ ψ x ↦ Category.assoc _ _ _)
  exact (huniq f₁ fun T _ φ x ↦ rfl).trans (huniq f₂ fun T _ φ x ↦ (h T x.1).symm).symm

/-- **FLT's action on the points of the theta-adapted locus.** At the binders of the base's `forgetFrame_etale_aux`,
there are maps `a γ : Hθ ⟶ Hθ` over `M`, free on points over nonzero rings and Zariski-locally transitive on pairs of
points with the same image in `M`: `a γ` sends the point of a theta-adapted framed object `X` to the point of `γ • X`
for FLT's finite group action.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.2 subsec:moduli l.150 (checked against
source); FLT port at 6e837e75 (2026),
`AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq`,
`AlgebraicGeometry.Scheme.existsUnique_hom_over_of_forall_schemeHomOver`,
`AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isPullback_type0` and
`AlgebraicGeometry.FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted` (statements; checked against
source), with the fields of `AlgebraicGeometry.FramedPolarisedAbelianScheme.IsFineModuli` and
`AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.IsFineModuli`. -/
theorem forgetFrame_pointAction_of_flt : forgetFrame_pointAction_target := by
  intro g N n hn δ _ e H πH ptH hH Hθ ι hιc hιθ M πM pt hM c hc
  have : IsClosedImmersion ι := hιc
  -- FLT's finite group action over `ℂ`
  have hδd : ∏ i, δ i = N + 1 := by
    simpa only [Fintype.card_fin, Fintype.card_pi, ZMod.card] using (Fintype.card_congr e).symm
  have hN : N + 1 ≠ 0 := Nat.succ_ne_zero N
  have hprim2 := Complex.isPrimitiveRoot_exp (2 * (N + 1)) (by omega)
  have hprim := IsPrimitiveRoot.pow (a := 2) (b := N + 1) (by omega) hprim2 rfl
  obtain ⟨ζ, ω, hζ, hζu, hω⟩ : ∃ ζ ω : ℂ, ζ ^ (N + 1) = 1 ∧
      (∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j)) ∧ ω ^ 2 = ζ :=
    ⟨_, _, hprim.pow_eq_one,
      fun j hj0 hjN ↦
        isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hprim.pow_ne_one_of_pos_of_lt hj0.ne' hjN).symm),
      rfl⟩
  have hn' : IsUnit ((n : ℕ) : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hd : IsUnit ((N + 1 : ℕ) : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hN)
  obtain ⟨Γ, instΓ, -, act, hact_val, hactθ, hact_one, hact_mul, hact_iso, hact_bc, hfree, htrans⟩ :=
    FramedPolarisedAbelianScheme.exists_finite_group_action_isThetaAdapted_free_transitive_of_sq_eq g N n δ hδd e hn
      ℂ hn' hd ζ hζ hζu ω hω
  have hTT : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S), X.IsThetaAdapted δ e →
      PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme := by
    intro S _ s X hX
    exact FramedPolarisedAbelianScheme.thetaTypeLocally_of_isThetaAdapted δ hδd e ℂ ζ hζ hζu S s X hX
  have hptM : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (P P' : PolarisedAbelianScheme g (N + 1) n S), P = P' →
      ∀ (hP : PolarisedAbelianScheme.ThetaTypeLocally δ S P) (hP' : PolarisedAbelianScheme.ThetaTypeLocally δ S P'),
        pt S s ⟨P, hP⟩ = pt S s ⟨P', hP'⟩ := by
    intro S _ s P P' hPP hP hP'
    subst hPP
    rfl
  have hcw : c.left ≫ πM = ι ≫ πH := Over.w c
  -- framed objects at the points of `Hθ`
  have hfr : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι ≫ πH = s →
      ∃ X : FramedPolarisedAbelianScheme g N n S, X.IsThetaAdapted δ e ∧ (ptH S s X).1 = y ≫ ι := by
    intro S _ s y hy
    obtain ⟨X, hX⟩ := hH.pt_surjective S s ⟨y ≫ ι, (Category.assoc _ _ _).trans hy⟩
    have hX1 : (ptH S s X).1 = y ≫ ι := congrArg Subtype.val hX
    exact ⟨X, (hιθ S s X).2 ⟨y, hX1.symm⟩, hX1⟩
  have hfr' := hfr
  choose Xof hXofθ hXof using hfr'
  have hact_pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)) (γ : Γ)
      (X X' : FramedPolarisedAbelianScheme g N n S), ptH S s X = ptH S s X' →
      ptH S s (act S s γ X) = ptH S s (act S s γ X') := by
    intro S _ s γ X X' h
    exact hH.pt_iso S s _ _ (hact_iso S s γ X X' (hH.pt_injective S s X X' h))
  -- the action on points
  have hP : ∀ (γ : Γ) (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (y : Spec (CommRingCat.of S) ⟶ Hθ) (hy : y ≫ ι ≫ πH = s),
      ∃ z : Spec (CommRingCat.of S) ⟶ Hθ, z ≫ ι = (ptH S s (act S s γ (Xof S s y hy))).1 := by
    intro γ S _ s y hy
    exact (hιθ S s _).1 (hactθ S s γ _ (hXofθ S s y hy))
  choose P hP using hP
  have hPover : ∀ (γ : Γ) (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (y : Spec (CommRingCat.of S) ⟶ Hθ) (hy : y ≫ ι ≫ πH = s), P γ S s y hy ≫ ι ≫ πH = s := by
    intro γ S _ s y hy
    rw [← Category.assoc, hP]
    exact (ptH S s _).2
  have hB : ∀ (γ : Γ) (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S) (y : Spec (CommRingCat.of S) ⟶ Hθ) (hy : y ≫ ι ≫ πH = s),
      (ptH S s X).1 = y ≫ ι → (ptH S s (act S s γ X)).1 = P γ S s y hy ≫ ι := by
    intro γ S _ s X y hy h
    exact (congrArg Subtype.val (hact_pt S s γ X _ (Subtype.ext (h.trans (hXof S s y hy).symm)))).trans
      (hP γ S s y hy).symm
  have hnat : ∀ (γ : Γ) (T T' : Type) [CommRing T] [CommRing T'] (ψ : T →+* T')
      (s : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of ℂ)) (s' : Spec (CommRingCat.of T') ⟶ Spec (CommRingCat.of ℂ))
      (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s') (y : Spec (CommRingCat.of T) ⟶ Hθ) (hy : y ≫ ι ≫ πH = s)
      (hy' : (Spec.map (CommRingCat.ofHom ψ) ≫ y) ≫ ι ≫ πH = s'),
      P γ T' s' (Spec.map (CommRingCat.ofHom ψ) ≫ y) hy' = Spec.map (CommRingCat.ofHom ψ) ≫ P γ T s y hy := by
    intro γ T T' _ _ ψ s s' hs y hy hy'
    obtain ⟨Z, hZ⟩ := FramedPolarisedAbelianScheme.exists_isPullback_type0 ψ (Xof T s y hy)
    have hZpt : (ptH T' s' Z).1 = (Spec.map (CommRingCat.ofHom ψ) ≫ y) ≫ ι := by
      rw [hH.pt_pullback T T' ψ s s' hs _ Z hZ, hXof, Category.assoc]
    refine (cancel_mono ι).1 ?_
    rw [← hB γ T' s' Z _ hy' hZpt, hH.pt_pullback T T' ψ s s' hs _ _ (hact_bc T T' ψ s s' hs γ _ Z hZ),
      Category.assoc, ← hB γ T s _ y hy (hXof T s y hy)]
  -- the maps `a γ : Hθ ⟶ Hθ`
  have hE : ∀ γ : Γ, ∃ ε : Hθ ⟶ Hθ, ε ≫ ι ≫ πH = ι ≫ πH ∧
      ∀ (T : Type) [CommRing T] (φ : ℂ →+* T) (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) (ι ≫ πH)),
        x.1 ≫ ε = P γ T _ x.1 x.2 := by
    intro γ
    obtain ⟨ε, hε, hεpt, -⟩ := Scheme.existsUnique_hom_over_of_forall_schemeHomOver (ι ≫ πH) (ι ≫ πH)
      (fun T _ φ x ↦ ⟨P γ T _ x.1 x.2, hPover γ T _ x.1 x.2⟩)
      (fun T T' _ _ φ ψ x ↦
        hnat γ T T' ψ (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom (ψ.comp φ)))
          (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]) x.1 x.2 _)
    exact ⟨ε, hε, hεpt⟩
  choose a ha_over ha_pt using hE
  have hBa : ∀ (γ : Γ) (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S) (y : Spec (CommRingCat.of S) ⟶ Hθ),
      (ptH S s X).1 = y ≫ ι → (ptH S s (act S s γ X)).1 = (y ≫ a γ) ≫ ι := by
    intro γ S _ s X y h
    have hy : y ≫ ι ≫ πH = s := by
      rw [← Category.assoc, ← h]
      exact (ptH S s X).2
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    have h2 : y ≫ a γ = P γ S _ y hy := ha_pt γ S φ.hom ⟨y, hy⟩
    rw [h2]
    exact hB γ S _ X y hy h
  refine ⟨Γ, a, fun γ ↦ ?_, ?_, ?_⟩
  · -- `a γ` is over `M`
    rw [Category.id_comp]
    refine hom_eq_of_comp_affinePoints_eq (ι ≫ πH) πM (a γ ≫ c.left) c.left ?_ ?_
    · rw [Category.assoc, hcw]
      exact ha_over γ
    · intro T _ x
      obtain ⟨s, hs⟩ : ∃ s, x ≫ ι ≫ πH = s := ⟨_, rfl⟩
      obtain ⟨X, hX, h1⟩ := hfr T s x hs
      have h2 := hBa γ T s X x h1
      rw [← Category.assoc, hc T s _ (hTT T s _ (hactθ T s γ X hX)) (x ≫ a γ) h2.symm,
        hc T s X (hTT T s X hX) x h1.symm]
      exact congrArg Subtype.val (hptM T s _ _ (hact_val T s γ X) _ _)
  · -- free on points over nonzero rings
    intro T _ _ x γ γ' hγ
    obtain ⟨s, hs⟩ : ∃ s, x ≫ ι ≫ πH = s := ⟨_, rfl⟩
    obtain ⟨X, hX, h1⟩ := hfr T s x hs
    have hA := hBa γ T s X x h1
    have hA' := hBa γ' T s X x h1
    have hC := hBa γ'⁻¹ T s _ (x ≫ a γ) hA
    have hC' := hBa γ'⁻¹ T s _ (x ≫ a γ') hA'
    rw [hγ] at hC
    have hmul := hH.pt_iso T s _ _ (hact_mul T s γ'⁻¹ γ X)
    have hmul' := hH.pt_iso T s _ _ (hact_mul T s γ'⁻¹ γ' X)
    have hone := hH.pt_iso T s _ _ (hact_one T s X)
    rw [inv_mul_cancel] at hmul'
    have hfix : ptH T s (act T s (γ'⁻¹ * γ) X) = ptH T s X :=
      hmul.trans ((Subtype.ext (hC.trans hC'.symm)).trans (hmul'.symm.trans hone))
    exact (inv_mul_eq_one.mp (hfree T s (γ'⁻¹ * γ) X hX (hH.pt_injective T s _ _ hfix))).symm
  · -- Zariski-locally transitive on pairs of points with the same image in `M`
    intro T _ x₁ x₂ hx
    obtain ⟨s, hs⟩ : ∃ s, x₁ ≫ ι ≫ πH = s := ⟨_, rfl⟩
    have hs₂ : x₂ ≫ ι ≫ πH = s := by
      rw [← hcw, ← Category.assoc, ← hx, Category.assoc, hcw, hs]
    obtain ⟨X₁, hX₁, h₁⟩ := hfr T s x₁ hs
    obtain ⟨X₂, hX₂, h₂⟩ := hfr T s x₂ hs₂
    have hc₁ := hc T s X₁ (hTT T s X₁ hX₁) x₁ h₁.symm
    have hc₂ := hc T s X₂ (hTT T s X₂ hX₂) x₂ h₂.symm
    have hiso : PolarisedAbelianScheme.Iso X₂.toPolarisedAbelianScheme X₁.toPolarisedAbelianScheme :=
      hM.pt_injective T s ⟨X₂.toPolarisedAbelianScheme, hTT T s X₂ hX₂⟩
        ⟨X₁.toPolarisedAbelianScheme, hTT T s X₁ hX₁⟩ (Subtype.ext (hc₂.symm.trans (hx.symm.trans hc₁)))
    obtain ⟨m, r, hr, hj⟩ := htrans T s X₂ X₁ hX₂ hX₁ hiso
    refine ⟨m, r, hr, fun j ↦ ?_⟩
    obtain ⟨Y, hY⟩ :=
      FramedPolarisedAbelianScheme.exists_isPullback_type0 (algebraMap T (Localization.Away (r j))) X₂
    obtain ⟨Y', hY'⟩ :=
      FramedPolarisedAbelianScheme.exists_isPullback_type0 (algebraMap T (Localization.Away (r j))) X₁
    obtain ⟨γ, hγ⟩ := hj j Y Y' hY hY'
    refine ⟨γ, (cancel_mono ι).1 ?_⟩
    have hYpt := hH.pt_pullback T _ (algebraMap T (Localization.Away (r j))) s _ rfl X₂ Y hY
    have hY'pt := hH.pt_pullback T _ (algebraMap T (Localization.Away (r j))) s _ rfl X₁ Y' hY'
    rw [h₂, ← Category.assoc] at hYpt
    rw [h₁, ← Category.assoc] at hY'pt
    have hact := hBa γ _ _ Y _ hYpt
    have hfin : ((Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (r j)))) ≫ x₂) ≫ a γ) ≫ ι =
        (Spec.map (CommRingCat.ofHom (algebraMap T (Localization.Away (r j)))) ≫ x₁) ≫ ι :=
      hact.symm.trans ((congrArg Subtype.val (hH.pt_iso _ _ _ _ hγ)).trans hY'pt)
    simpa only [Category.assoc] using hfin

end HodgeLean.Foundations.Library.Families.ThetaModuliSmooth

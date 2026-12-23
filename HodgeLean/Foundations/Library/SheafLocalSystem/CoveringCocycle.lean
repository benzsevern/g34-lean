module

public import HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycleDefs
public import HodgeLean.Foundations.Library.SheafLocalSystem.ExtOneComap

@[expose] public section

/-!
# Global sections of the cocycle sheaf of a quotient covering

For a quotient covering `p : E → B` by `G`, a rational local system `L` on `B` and a coefficient
module `(ρ, φ)` of `Gᵐᵒᵖ` identified with the global flat sections of `p^*L`
(`IsDeckSectionCoefficient`), this module identifies `H⁰(B, Z)` of the cocycle sheaf
`Z = CoveringCocycle.cocycleSheaf` with the one-cocycles `Z¹(Gᵐᵒᵖ, W)`, compatibly with the
coboundary map `P → Z` on global sections.

* `CoveringCocycle.secEquiv`: `Hom(ℤ_B, F) ≃+ F(B)` for an abelian sheaf `F` on `B`.
* `CoveringCocycle.sectionOf`: `W →+ P(B)`, the inverse of `φ`.
* `CoveringCocycle.cocycleClass`: `Z¹(Gᵐᵒᵖ, W) →+ H⁰(B, Z)`.
* `CoveringCocycle.cocycleClass_injective`, `cocycleClass_surjective`,
  `cocycleClass_mem_range_iff`: it is bijective, and a cocycle lands in the image of
  `H⁰(B, P) → H⁰(B, Z)` exactly when it is a coboundary.
* `CoveringCocycle.inflation`: given short exactness of `0 → L → P → Z → 0`, the map
  `H¹(Gᵐᵒᵖ, W) → H¹(B, L)` induced by the connecting map, with
  `inflation_injective` and `sheafH1Comap_eq_zero_iff_mem_range_inflation`.

General topology, sheaf cohomology and group cohomology only; no G34 term.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Abelian

namespace HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycle

open HodgeLean.Foundations.Program

variable {B : Type} [TopologicalSpace B]

/-- The constant sheaf `ℤ_B`.
Source: Mathlib `CategoryTheory.constantSheaf`. -/
abbrev constZ (B : Type) [TopologicalSpace B] :
    Sheaf (Opens.grothendieckTopology (TopCat.of B)) AddCommGrpCat.{0} :=
  (constantSheaf (Opens.grothendieckTopology (TopCat.of B)) AddCommGrpCat.{0}).obj
    (AddCommGrpCat.of (ULift ℤ))

/-- Morphisms out of `ℤ_B` are global sections: `Hom(ℤ_B, F) ≃+ F(B)`.
Source: Mathlib `CategoryTheory.Sheaf.H.equiv₀`, `Abelian.Ext.addEquiv₀`. -/
def secEquiv (F : Sheaf (Opens.grothendieckTopology (TopCat.of B)) AddCommGrpCat.{0}) :
    (constZ B ⟶ F) ≃+ F.obj.obj (Opposite.op ⊤) :=
  Ext.addEquiv₀.symm.trans
    (Sheaf.H.equiv₀ F isTerminalTop : Sheaf.H.{0} F 0 ≃+ F.obj.obj (Opposite.op ⊤))

/-- `secEquiv` is natural.
Source: Mathlib `CategoryTheory.Sheaf.H.equiv₀_symm_naturality`,
`CategoryTheory.Sheaf.H.addEquiv₀_map`. -/
theorem secEquiv_symm_comp {F F' : Sheaf (Opens.grothendieckTopology (TopCat.of B))
    AddCommGrpCat.{0}} (f : F ⟶ F') (t : F.obj.obj (Opposite.op ⊤)) :
    (secEquiv F).symm t ≫ f = (secEquiv F').symm (f.hom.app (Opposite.op ⊤) t) := by
  simp only [secEquiv, AddEquiv.symm_trans_apply, AddEquiv.symm_symm]
  rw [← Sheaf.H.addEquiv₀_map, Sheaf.H.equiv₀_symm_naturality]

section Covering

variable (L : d1_LocalSystem B) {E : Type} [TopologicalSpace E] {G : Type} [Group G]
  [MulAction G E] (p : C(E, B)) (hp : IsQuotientCoveringMap p G)
  {W : Type} [AddCommGroup W] [Module ℚ W] (ρ : Representation ℚ Gᵐᵒᵖ W)
  (φ : (L.pullback p).flatSections ⊤ ≃ₗ[ℚ] W)

/-- The global section of `P = p_*(p^*L)` with coefficient `w ∈ W`: `φ⁻¹ w`.
Source: `IsDeckSectionCoefficient`. -/
def sectionOf : W →+ (sectionSheaf L p).obj.obj (Opposite.op ⊤) where
  toFun w := φ.symm w
  map_zero' := φ.symm.map_zero
  map_add' := φ.symm.map_add

/-- `sectionOf` is injective.
Source: Mathlib `LinearEquiv.injective`. -/
theorem sectionOf_injective : Function.Injective (sectionOf L p φ) :=
  φ.symm.injective

/-- Every global section of `P` is `sectionOf` of its coefficient.
Source: Mathlib `LinearEquiv.symm_apply_apply`. -/
theorem sectionOf_apply_coeff (t : (sectionSheaf L p).obj.obj (Opposite.op ⊤)) :
    sectionOf L p φ (φ t) = t :=
  φ.symm_apply_apply t

variable {L p hp ρ φ}

/-- On global sections the deck action is `ρ`.
Source: `IsDeckSectionCoefficient`. -/
theorem deckHom_sectionOf (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ)
    (k : Gᵐᵒᵖ) (w : W) :
    (deckHom L p hp k).hom.app (Opposite.op ⊤) (sectionOf L p φ w) =
      sectionOf L p φ (ρ k w) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  have h := hφ k.unop (φ.symm w) x.1
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

variable (L p hp ρ φ)

/-- The cochain `ℤ_B → ∏_k P` of a function `z : Gᵐᵒᵖ → W`.
Source: `secEquiv`, `sectionOf`. -/
def cochainOf (z : Gᵐᵒᵖ → W) : constZ B ⟶ cochainOne (G := G) L p :=
  Pi.lift fun k ↦ (secEquiv (sectionSheaf L p)).symm (sectionOf L p φ (z k))

theorem cochainOf_π (z : Gᵐᵒᵖ → W) (k : Gᵐᵒᵖ) :
    cochainOf L p φ z ≫ Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) k =
      (secEquiv (sectionSheaf L p)).symm (sectionOf L p φ (z k)) :=
  Pi.lift_comp_π _ _

theorem cochainOf_add (z z' : Gᵐᵒᵖ → W) :
    cochainOf L p φ (z + z') = cochainOf L p φ z + cochainOf L p φ z' := by
  refine Pi.hom_ext _ _ fun k ↦ ?_
  rw [Preadditive.add_comp, cochainOf_π, cochainOf_π, cochainOf_π, Pi.add_apply, map_add,
    map_add]

theorem cochainOf_injective : Function.Injective (cochainOf (G := G) L p φ) := by
  intro z z' h
  funext k
  have hk : (secEquiv (sectionSheaf L p)).symm (sectionOf L p φ (z k)) =
      (secEquiv (sectionSheaf L p)).symm (sectionOf L p φ (z' k)) := by
    rw [← cochainOf_π, ← cochainOf_π, h]
  exact sectionOf_injective L p φ ((secEquiv _).symm.injective hk)

variable {L p hp ρ φ}

/-- A one-cocycle gives a cochain killed by the differential.
Source: Mathlib `groupCohomology.mem_cocycles₁_iff`; `deckHom_sectionOf`. -/
theorem cochainOf_cocycleDiff
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ)
    (z : groupCohomology.cocycles₁ (Rep.of ρ)) :
    cochainOf L p φ z ≫ cocycleDiff L p hp = 0 := by
  refine Pi.hom_ext _ _ fun kk ↦ ?_
  have hz := (groupCohomology.mem_cocycles₁_iff (A := Rep.of ρ) z).1 z.2 kk.1 kk.2
  rw [Category.assoc, cocycleDiff_π, Preadditive.comp_sub, Preadditive.comp_sub, cochainOf_π,
    cochainOf_π, ← Category.assoc, cochainOf_π, secEquiv_symm_comp, deckHom_sectionOf hφ,
    ← map_sub, ← map_sub, ← map_sub, ← map_sub, Limits.zero_comp]
  have h0 : z (kk.1 * kk.2) - z kk.1 - ρ kk.1 (z kk.2) = 0 := by
    rw [hz]
    change ρ kk.1 (z kk.2) + z kk.1 - z kk.1 - ρ kk.1 (z kk.2) = 0
    abel
  rw [h0, map_zero, map_zero]

/-- **The class of a one-cocycle in `H⁰(B, Z)`.** Source: Grothendieck, Tôhoku Math. J. 9 (1957),
§5.2 (citation not checked against the text); `cochainOf_cocycleDiff`. -/
def cocycleClass (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ) :
    groupCohomology.cocycles₁ (Rep.of ρ) →+ Sheaf.H.{0} (cocycleSheaf L p hp) 0 where
  toFun z := Ext.addEquiv₀.symm (kernel.lift _ _ (cochainOf_cocycleDiff hφ z))
  map_zero' := by
    rw [AddEquiv.map_eq_zero_iff]
    refine (cancel_mono (kernel.ι (cocycleDiff L p hp))).1 ?_
    rw [kernel.lift_ι, Limits.zero_comp]
    refine Pi.hom_ext _ _ fun k ↦ ?_
    rw [cochainOf_π, Limits.zero_comp]
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  map_add' z z' := by
    rw [← map_add, AddEquiv.apply_eq_iff_eq]
    refine (cancel_mono (kernel.ι (cocycleDiff L p hp))).1 ?_
    rw [kernel.lift_ι, Preadditive.add_comp, kernel.lift_ι, kernel.lift_ι]
    exact cochainOf_add L p φ z z'

theorem cocycleClass_ι (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ)
    (z : groupCohomology.cocycles₁ (Rep.of ρ)) :
    Ext.addEquiv₀ (cocycleClass hφ z) ≫ kernel.ι (cocycleDiff L p hp) = cochainOf L p φ z := by
  change Ext.addEquiv₀ (Ext.addEquiv₀.symm _) ≫ _ = _
  rw [AddEquiv.apply_symm_apply, kernel.lift_ι]

/-- `cocycleClass` is injective.
Source: `cochainOf_injective`; Mathlib `groupCohomology.cocycles₁_ext`. -/
theorem cocycleClass_injective
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ) :
    Function.Injective (cocycleClass (hp := hp) hφ) := by
  intro z z' h
  have h' := congrArg (fun y ↦ Ext.addEquiv₀ y ≫ kernel.ι (cocycleDiff L p hp)) h
  simp only [cocycleClass_ι (hp := hp) hφ] at h'
  exact groupCohomology.cocycles₁_ext fun k ↦ congrFun (cochainOf_injective L p φ h') k

variable (L p φ) in
/-- The coefficient in `W` of a morphism `ℤ_B → P`.
Source: `secEquiv`. -/
def coeffOf (c : constZ B ⟶ sectionSheaf L p) : W :=
  φ (secEquiv (sectionSheaf L p) c)

variable (L p φ) in
theorem secEquiv_symm_sectionOf_coeffOf (c : constZ B ⟶ sectionSheaf L p) :
    (secEquiv (sectionSheaf L p)).symm (sectionOf L p φ (coeffOf L p φ c)) = c := by
  rw [coeffOf, sectionOf_apply_coeff, AddEquiv.symm_apply_apply]

variable (L p φ) in
theorem coeffOf_secEquiv_symm_sectionOf (w : W) :
    coeffOf L p φ ((secEquiv (sectionSheaf L p)).symm (sectionOf L p φ w)) = w := by
  rw [coeffOf, AddEquiv.apply_symm_apply]
  exact φ.apply_symm_apply w

theorem coeffOf_deckHom (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ)
    (c : constZ B ⟶ sectionSheaf L p) (k : Gᵐᵒᵖ) :
    coeffOf L p φ (c ≫ deckHom L p hp k) = ρ k (coeffOf L p φ c) := by
  conv_lhs => rw [← secEquiv_symm_sectionOf_coeffOf L p φ c]
  rw [secEquiv_symm_comp, deckHom_sectionOf hφ, coeffOf_secEquiv_symm_sectionOf]

variable (L p φ) in
theorem coeffOf_sub (c c' : constZ B ⟶ sectionSheaf L p) :
    coeffOf L p φ (c - c') = coeffOf L p φ c - coeffOf L p φ c' := by
  simp only [coeffOf, map_sub]
  exact φ.map_sub _ _

/-- `cocycleClass` is surjective: every global section of the cocycle sheaf comes from a
one-cocycle.
Source: Mathlib `groupCohomology.mem_cocycles₁_iff`; `coeffOf_deckHom`. -/
theorem cocycleClass_surjective
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ) :
    Function.Surjective (cocycleClass (hp := hp) hφ) := by
  intro y
  let m := Ext.addEquiv₀ y ≫ kernel.ι (cocycleDiff L p hp)
  let c : Gᵐᵒᵖ → (constZ B ⟶ sectionSheaf L p) := fun k ↦
    m ≫ Pi.π (fun _ : Gᵐᵒᵖ ↦ sectionSheaf L p) k
  have hm : m ≫ cocycleDiff L p hp = 0 := by
    simp only [m, Category.assoc, kernel.condition, Limits.comp_zero]
  have hc : ∀ kk : Gᵐᵒᵖ × Gᵐᵒᵖ, c (kk.1 * kk.2) - c kk.1 - c kk.2 ≫ deckHom L p hp kk.1 = 0 := by
    intro kk
    have := congrArg (· ≫ Pi.π (fun _ : Gᵐᵒᵖ × Gᵐᵒᵖ ↦ sectionSheaf L p) kk) hm
    beta_reduce at this
    rw [Category.assoc, cocycleDiff_π, Preadditive.comp_sub, Preadditive.comp_sub,
      Limits.zero_comp] at this
    simpa only [c, Category.assoc] using this
  let f : Gᵐᵒᵖ → W := fun k ↦ coeffOf L p φ (c k)
  have hf : f ∈ groupCohomology.cocycles₁ (Rep.of ρ) := by
    rw [groupCohomology.mem_cocycles₁_iff]
    intro k₁ k₂
    have h0 := congrArg (coeffOf L p φ) (hc (k₁, k₂))
    rw [coeffOf_sub, coeffOf_sub, coeffOf_deckHom hφ] at h0
    have h00 : coeffOf L p φ (0 : constZ B ⟶ sectionSheaf L p) = 0 := by
      show φ (secEquiv (sectionSheaf L p) 0) = 0
      rw [map_zero]
      exact φ.map_zero
    rw [h00] at h0
    change f (k₁ * k₂) = ρ k₁ (f k₂) + f k₁
    rw [← sub_eq_zero, ← h0]
    abel
  refine ⟨⟨f, hf⟩, ?_⟩
  apply Ext.addEquiv₀.injective
  refine (cancel_mono (kernel.ι (cocycleDiff L p hp))).1 ?_
  rw [cocycleClass_ι (hp := hp) hφ]
  refine Pi.hom_ext _ _ fun k ↦ ?_
  rw [cochainOf_π]
  exact secEquiv_symm_sectionOf_coeffOf L p φ (c k)

variable (ρ) in
/-- The one-cocycle `k ↦ ρ k w - w` of `w ∈ W`.
Source: Mathlib `groupCohomology.d₀₁_apply_mem_cocycles₁`. -/
def coboundaryOf (w : W) : groupCohomology.cocycles₁ (Rep.of ρ) :=
  ⟨groupCohomology.d₀₁ (Rep.of ρ) w, groupCohomology.d₀₁_apply_mem_cocycles₁ (A := Rep.of ρ) w⟩

/-- On coboundaries, `cocycleClass` is the coboundary map on global sections.
Source: `deckHom_sectionOf`, `secEquiv_symm_comp`. -/
theorem cocycleClass_coboundaryOf
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ) (w : W) :
    cocycleClass (hp := hp) hφ (coboundaryOf ρ w) = Sheaf.H.map (coboundaryHom L p hp) 0
      (Ext.addEquiv₀.symm ((secEquiv (sectionSheaf L p)).symm (sectionOf L p φ w))) := by
  apply Ext.addEquiv₀.injective
  rw [Sheaf.H.addEquiv₀_map, AddEquiv.apply_symm_apply]
  refine (cancel_mono (kernel.ι (cocycleDiff L p hp))).1 ?_
  rw [cocycleClass_ι, Category.assoc, coboundaryHom, kernel.lift_ι]
  refine Pi.hom_ext _ _ fun k ↦ ?_
  rw [cochainOf_π, Category.assoc, coboundaryCochain_π, Preadditive.comp_sub, Category.comp_id,
    secEquiv_symm_comp, deckHom_sectionOf hφ, ← map_sub, ← map_sub]
  rfl

/-- A cocycle lands in the image of `H⁰(B, P) → H⁰(B, Z)` exactly when it is a coboundary.
Source: `cocycleClass_coboundaryOf`, `cocycleClass_injective`. -/
theorem cocycleClass_mem_range_iff
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ)
    (z : groupCohomology.cocycles₁ (Rep.of ρ)) :
    cocycleClass (hp := hp) hφ z ∈ (Sheaf.H.map (coboundaryHom L p hp) 0).range ↔
      ⇑z ∈ groupCohomology.coboundaries₁ (Rep.of ρ) := by
  constructor
  · rintro ⟨x, hx⟩
    let w := coeffOf L p φ (Ext.addEquiv₀ x)
    have hxw : x = Ext.addEquiv₀.symm ((secEquiv (sectionSheaf L p)).symm (sectionOf L p φ w)) := by
      rw [secEquiv_symm_sectionOf_coeffOf, AddEquiv.symm_apply_apply]
    have hz : z = coboundaryOf ρ w := by
      apply cocycleClass_injective hφ
      rw [cocycleClass_coboundaryOf hφ, ← hxw, hx]
    rw [hz]
    exact ⟨w, rfl⟩
  · rintro ⟨w, hw⟩
    have hz : z = coboundaryOf ρ w := groupCohomology.cocycles₁_ext fun k ↦ (congrFun hw k).symm
    rw [hz, cocycleClass_coboundaryOf hφ]
    exact ⟨_, rfl⟩

end Covering

section Inflation

variable {L : d1_LocalSystem B} {E : Type} [TopologicalSpace E] {G : Type} [Group G]
  [MulAction G E] {p : C(E, B)} {hp : IsQuotientCoveringMap p G}
  {W : Type} [AddCommGroup W] [Module ℚ W] {ρ : Representation ℚ Gᵐᵒᵖ W}
  {φ : (L.pullback p).flatSections ⊤ ≃ₗ[ℚ] W}

/-- The connecting map kills the image of `H⁰(B, P)`.
Source: Mathlib `ShortComplex.ShortExact.comp_extClass`. -/
theorem δ_map_coboundaryHom
    (hS : (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).ShortExact) (x : Sheaf.H.{0} (sectionSheaf L p) 0) :
    Sheaf.H.δ hS 0 1 rfl (Sheaf.H.map (coboundaryHom L p hp) 0 x) = 0 := by
  change (x.comp (Ext.mk₀ (coboundaryHom L p hp)) (add_zero 0)).comp hS.extClass (zero_add 1) = 0
  rw [Ext.comp_assoc_of_second_deg_zero]
  have h0 : (Ext.mk₀ (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).g).comp hS.extClass (zero_add 1) = 0 := hS.comp_extClass
  exact (congrArg (fun y ↦ x.comp y (zero_add 1)) h0).trans (Ext.comp_zero _ _ _ _ _)

/-- The surjection `Z¹ → H¹` of group cohomology, as an additive map.
Source: Mathlib `groupCohomology.H1π`. -/
abbrev H1πAdd (ρ : Representation ℚ Gᵐᵒᵖ W) :
    groupCohomology.cocycles₁ (Rep.of ρ) →+ groupCohomology.H1 (Rep.of ρ) :=
  (groupCohomology.H1π (Rep.of ρ)).hom.toAddMonoidHom

theorem H1πAdd_surjective (ρ : Representation ℚ Gᵐᵒᵖ W) : Function.Surjective (H1πAdd ρ) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- **The inflation map** `H¹(Gᵐᵒᵖ, W) → H¹(B, L)` of a quotient covering, given short exactness of
`0 → L → P → Z → 0`: the connecting map applied to the class of a cocycle in `H⁰(B, Z)`. Source:
Grothendieck, Tôhoku Math. J. 9 (1957), §5.2 (citation not checked against the text); Mathlib
`AddMonoidHom.liftOfRightInverseAux`, `CategoryTheory.Sheaf.H.δ`. -/
def inflation (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ)
    (hS : (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).ShortExact) :
    groupCohomology.H1 (Rep.of ρ) →+ Sheaf.H.{0} L.toAbSheaf 1 :=
  (H1πAdd ρ).liftOfRightInverseAux (Function.surjInv (H1πAdd_surjective ρ))
    (Function.rightInverse_surjInv (H1πAdd_surjective ρ))
    ((Sheaf.H.δ hS 0 1 rfl).comp (cocycleClass (hp := hp) hφ)) (by
      intro z hz
      rw [AddMonoidHom.mem_ker] at hz ⊢
      have hcob := (groupCohomology.H1π_eq_zero_iff z).1 hz
      obtain ⟨x, hx⟩ := (cocycleClass_mem_range_iff hφ z).2 hcob
      rw [AddMonoidHom.comp_apply, ← hx]
      exact δ_map_coboundaryHom hS x)

theorem inflation_H1π (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ)
    (hS : (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).ShortExact) (z : groupCohomology.cocycles₁ (Rep.of ρ)) :
    inflation hφ hS (H1πAdd ρ z) = Sheaf.H.δ hS 0 1 rfl (cocycleClass (hp := hp) hφ z) :=
  AddMonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ z

/-- The inflation map is injective.
Source: Mathlib `CategoryTheory.Sheaf.H.longSequence_exact₃`,
`groupCohomology.H1π_eq_zero_iff`; `cocycleClass_mem_range_iff`. -/
theorem inflation_injective (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ)
    (hS : (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).ShortExact) :
    Function.Injective (inflation hφ hS) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨z, rfl⟩ := H1πAdd_surjective ρ y
  rw [inflation_H1π] at hy
  obtain ⟨x, hx⟩ := Sheaf.H.longSequence_exact₃ hS (cocycleClass (hp := hp) hφ z) rfl hy
  exact (groupCohomology.H1π_eq_zero_iff z).2 ((cocycleClass_mem_range_iff hφ z).1 ⟨x, hx⟩)

/-- The kernel of pullback `H¹(B, L) → H¹(E, p^*L)` is the image of the inflation map.
Source: `ExtOneComap.sheafH1Comap_eq_zero_iff_mem_range_δ`, `cocycleClass_surjective`. -/
theorem sheafH1Comap_eq_zero_iff_mem_range_inflation
    (hφ : L.IsDeckSectionCoefficient p (fun g _ ↦ hp.map_smul g) ρ φ)
    (hS : (ShortComplex.mk (L.toAbSheafComapHom p) (coboundaryHom L p hp)
      (comap_coboundaryHom L p hp)).ShortExact) (c : Sheaf.H.{0} L.toAbSheaf 1) :
    L.sheafH1Comap p c = 0 ↔ c ∈ (inflation hφ hS).range := by
  rw [ExtOneComap.sheafH1Comap_eq_zero_iff_mem_range_δ L p _ _ hS c]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := cocycleClass_surjective hφ y
    exact ⟨H1πAdd ρ z, inflation_H1π hφ hS z⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := H1πAdd_surjective ρ y
    exact ⟨cocycleClass (hp := hp) hφ z, (inflation_H1π hφ hS z).symm⟩

end Inflation

end HodgeLean.Foundations.Library.SheafLocalSystem.CoveringCocycle

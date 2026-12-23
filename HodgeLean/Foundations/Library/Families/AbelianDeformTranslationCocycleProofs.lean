module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportPoints
import HodgeLean.Foundations.Library.Families.DualNumberThickening
import HodgeLean.Foundations.Library.Families.DualThickeningSections
import HodgeLean.Foundations.Library.Families.StructureCechCycles
import Mathlib.Tactic.LinearCombination

/-! Body of the existence of the translation cocycle of a unit cocycle.

Ported from the filled G34 proof `exists_translationCocycle_aux`, with its premise
`hOpens` supplied by
`AbelianDeformInvariantDifferentialsSupportPoints.mulRight_tangent_preimage_eq`.
Right translation by a tangent point is a first-order map `φ` of the dual-number thickening
(`φ^♯ f = f + ε D f`); the coefficients `D(u_ab) u_ba` of the transition units form the cycle. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian NeronModelInfra

namespace HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

universe u

set_option maxHeartbeats 400000 in
private theorem tangentPoint_add_and_scale {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom) :
    let t := SquareZero.toBase k k
    let τ : Lie X G → SchemeHomOver t X.hom := fun v ↦
      ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩
    (∀ v w, τ (v + w) = G.mul t (τ v) (τ w)) ∧
      (∀ (c : k) v, (τ (c • v)).val =
        SquareZero.specMap k (c • (LinearMap.id : k →ₗ[k] k)) ≫ (τ v).val) := by
  let B := Spec (CommRingCat.of k)
  let pt := (G.one (𝟙 B)).val
  let t₁ := SquareZero.toBase k k
  let t₂ := SquareZero.toBase k (k × k)
  let := AbelianDeformPolarisation.identityStalkAlgebra X G
  let γ := Classical.choose
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace X.hom pt (G.one (𝟙 B)).2)
  have hγ := Classical.choose_spec
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace X.hom pt (G.one (𝟙 B)).2)
  have hscale (c : k) (v : Lie X G) :
      ((γ k).symm v).map (c • LinearMap.id : k →ₗ[k] k) = (γ k).symm (c • v) := by
    apply (γ k).injective
    rw [hγ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, LinearMap.smul_comp, LinearMap.id_comp]
  refine ⟨fun v w ↦ ?_, fun c v ↦ (congrArg Subtype.val (hscale c v)).symm⟩
  let p := (γ k).symm v
  let q := (γ k).symm w
  let l := LinearMap.inl k k k
  let r := LinearMap.inr k k k
  let fst := LinearMap.fst k k k
  let snd := LinearMap.snd k k k
  let add := fst + snd
  let R : SchemeHomOver t₂ X.hom :=
    G.mul t₂ ⟨(p.map l).val, (p.map l).property.1⟩ ⟨(q.map r).val, (q.map r).property.1⟩
  have hmap (φ : (k × k) →ₗ[k] k) (z : TangentPoints X.hom pt k) (j : k →ₗ[k] k × k) :
      GoodReductionJacobian.schemeHomOverComp (SquareZero.specMap k φ)
          (SquareZero.specMap_toBase k φ)
          (⟨(z.map j).val, (z.map j).property.1⟩ : SchemeHomOver t₂ X.hom) =
      ⟨(z.map (φ ∘ₗ j)).val, (z.map (φ ∘ₗ j)).property.1⟩ := by
    apply Subtype.ext
    change SquareZero.specMap k φ ≫ (z.map j).val = (z.map (φ ∘ₗ j)).val
    simp only [TangentPoints.map_coe, ← Category.assoc, ← SquareZero.specMap_comp]
  have hre (φ : (k × k) →ₗ[k] k) :
      GoodReductionJacobian.schemeHomOverComp (SquareZero.specMap k φ)
          (SquareZero.specMap_toBase k φ) R =
      G.mul t₁ ⟨(p.map (φ ∘ₗ l)).val, (p.map (φ ∘ₗ l)).property.1⟩
        ⟨(q.map (φ ∘ₗ r)).val, (q.map (φ ∘ₗ r)).property.1⟩ := by
    rw [show R = G.mul t₂ ⟨(p.map l).val, (p.map l).property.1⟩
        ⟨(q.map r).val, (q.map r).property.1⟩ from rfl, G.mul_natural, hmap, hmap]
  have hid (z : TangentPoints X.hom pt k) : z.map LinearMap.id = z := by
    apply TangentPoints.ext
    rw [TangentPoints.map_coe, SquareZero.specMap_id, Category.id_comp]
  have hz (z : TangentPoints X.hom pt k) :
      (⟨(z.map 0).val, (z.map 0).property.1⟩ : SchemeHomOver t₁ X.hom) = G.one t₁ := by
    have hzero : SquareZero.specMap k (0 : k →ₗ[k] k) = t₁ ≫ SquareZero.basePoint k k := by
      change SquareZero.specMap k (0 : k →ₗ[k] k) =
        SquareZero.toBase k k ≫ SquareZero.basePoint k k
      rw [SquareZero.toBase, SquareZero.basePoint, SquareZero.specMap, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      change TrivSqZeroExt.map (0 : k →ₗ[k] k) x = TrivSqZeroExt.inl x.fst
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_map, TrivSqZeroExt.fst_inl]
      · rw [TrivSqZeroExt.snd_map, LinearMap.zero_apply, TrivSqZeroExt.snd_inl]
    rw [← G.one_natural (𝟙 B) t₁ t₁ (Category.comp_id _)]
    apply Subtype.ext
    change SquareZero.specMap k (0 : k →ₗ[k] k) ≫ z.val = t₁ ≫ pt
    rw [hzero, Category.assoc, z.property.2]
  have hf : SquareZero.specMap k fst ≫ R.val = p.val := by
    have h := hre fst
    rw [show fst ∘ₗ l = LinearMap.id from LinearMap.fst_comp_inl k k k,
      show fst ∘ₗ r = 0 from LinearMap.fst_comp_inr k k k, hz, G.mul_one, hid] at h
    exact congrArg Subtype.val h
  have hs : SquareZero.specMap k snd ≫ R.val = q.val := by
    have h := hre snd
    rw [show snd ∘ₗ l = 0 from LinearMap.snd_comp_inl k k k,
      show snd ∘ₗ r = LinearMap.id from LinearMap.snd_comp_inr k k k, hz, G.one_mul, hid] at h
    exact congrArg Subtype.val h
  let z : TangentPoints X.hom pt (k × k) := ⟨R.val, R.property, by
    rw [← SquareZero.basePoint_specMap k fst, Category.assoc, hf, p.property.2]⟩
  have hfst : fst ∘ₗ γ (k × k) z = v := by
    rw [← hγ, show z.map fst = p from TangentPoints.ext hf, Equiv.apply_symm_apply]
  have hsnd : snd ∘ₗ γ (k × k) z = w := by
    rw [← hγ, show z.map snd = q from TangentPoints.ext hs, Equiv.apply_symm_apply]
  have hadd : z.map add = (γ k).symm (v + w) := by
    apply (γ k).injective
    rw [hγ, Equiv.apply_symm_apply, show add = fst + snd from rfl, LinearMap.add_comp, hfst, hsnd]
  have h := hre add
  rw [show add ∘ₗ l = LinearMap.id from LinearMap.ext fun x ↦ by simp [add, fst, snd, l],
    show add ∘ₗ r = LinearMap.id from LinearMap.ext fun x ↦ by simp [add, fst, snd, r], hid,
    hid] at h
  apply Subtype.ext
  exact (congrArg Subtype.val hadd).symm.trans (congrArg Subtype.val h)

section TranslationCocycleSteps

open Scheme.Modules.GlueOfCocycle (rO rO_rO rO_refl)

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

local notation "XT" => pullback X.hom (SquareZero.toBase k k)
local notation "pT" => pullback.fst X.hom (SquareZero.toBase k k)
local notation "sT" => pullback.snd X.hom (SquareZero.toBase k k)

private theorem dual_mul_step {R : Type*} [CommRing R] (e a b c d : R) (he : e * e = 0) :
    (a + e * c) * (b + e * d) = a * b + e * (a * d + b * c) := by
  linear_combination (c * d) * he

private theorem dual_add_step {R : Type*} [CommRing R] (e a b c d : R) (he : e * e = 0) :
    a + e * b + e * (c + e * d) = a + e * (b + c) := by
  linear_combination d * he

private theorem dual_unit_step {A R : Type*} [CommRing A] [CommRing R] (P : A →+* R) (e : R)
    (x x' d : A) (hx : x * x' = 1) :
    P x + e * P d = (1 + e * P (d * x')) * P x := by
  have h : P x * P x' = 1 := by rw [← map_mul, hx, map_one]
  rw [map_mul]
  linear_combination (-(e * P d)) * h

private theorem dual_scale_step {R : Type*} [CommRing R] (e a b c : R) :
    a + c * e * b = a + e * (c * b) := by
  ring

private theorem logDeriv_cocycle_step {R : Type*} [CommRing R] (x x' y y' z z' dx dy dz : R)
    (hxy : x * y = z) (hx : x * x' = 1) (hy : y * y' = 1) (hz : z * z' = 1)
    (hdz : dz = x * dy + y * dx) :
    dy * y' - dz * z' + dx * x' = 0 := by
  linear_combination (-z') * hdz - (dy * y' + dx * x') * hz -
    (dy * y' * z' + dx * x' * z') * hxy + dy * x * z' * hy + dx * y * z' * hx

private theorem alt_sum_three {M : Type*} [AddCommGroup M] (A B C : M) (h : A - B + C = 0) :
    (-1 : ℤ) ^ ((0 : Fin 3) : ℕ) • A + (-1 : ℤ) ^ ((1 : Fin 3) : ℕ) • B +
      (-1 : ℤ) ^ ((2 : Fin 3) : ℕ) • C = 0 := by
  have e0 : (-1 : ℤ) ^ ((0 : Fin 3) : ℕ) = 1 := by norm_num
  have e1 : (-1 : ℤ) ^ ((1 : Fin 3) : ℕ) = -1 := by norm_num
  have e2 : (-1 : ℤ) ^ ((2 : Fin 3) : ℕ) = 1 := by norm_num
  rw [e0, e1, e2, one_zsmul, neg_one_zsmul, one_zsmul, ← sub_eq_add_neg]
  exact h

private theorem appLE_comp_apply {Y Z T : Scheme.{u}} (f : Y ⟶ Z) (g : Z ⟶ T) {U : T.Opens}
    {V : Z.Opens} {W : Y.Opens} (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (x : Γ(T, U)) :
    (f.appLE V W e₂).hom ((g.appLE U V e₁).hom x) =
      ((f ≫ g).appLE U W (e₂.trans (f.preimage_mono e₁))).hom x :=
  congrArg (fun F ↦ F.hom x) (Scheme.Hom.appLE_comp_appLE f g U V W e₁ e₂)

private theorem appLE_apply_congr {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g) {U : Z.Opens}
    {V : Y.Opens} (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) (x : Γ(Z, U)) :
    (f.appLE U V e).hom x = (g.appLE U V e').hom x := by
  subst h
  rfl

private theorem appLE_apply_of_eq_id {Y : Scheme.{u}} {ψ : Y ⟶ Y} (h : ψ = 𝟙 Y) {V : Y.Opens}
    (e : V ≤ ψ ⁻¹ᵁ V) (x : Γ(Y, V)) : (ψ.appLE V V e).hom x = x := by
  subst h
  rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact rO_refl x

private theorem appLE_rO_apply {Y Z : Scheme.{u}} (φ : Y ⟶ Z) {U U' : Z.Opens} {V V' : Y.Opens}
    (hU : U' ≤ U) (hV : V' ≤ V) (e : V ≤ φ ⁻¹ᵁ U) (e' : V' ≤ φ ⁻¹ᵁ U') (x : Γ(Z, U)) :
    (φ.appLE U' V' e').hom (rO hU x) = rO hV ((φ.appLE U V e).hom x) :=
  (congrArg (fun F ↦ F.hom x) (Scheme.Hom.map_appLE φ e' (homOfLE hU).op)).trans
    (congrArg (fun F ↦ F.hom x) (Scheme.Hom.appLE_map φ e (homOfLE hV).op)).symm

private theorem unitCocycle_mul_swap {Y : Scheme.{u}} {ι : Type u} {U : ι → Y.Opens}
    (g : Scheme.Modules.UnitCocycle U) {W : Y.Opens} (a b : ι) (hab : W ≤ U a ⊓ U b)
    (hba : W ≤ U b ⊓ U a) : rO hab (g.u a b) * rO hba (g.u b a) = 1 := by
  rw [g.cocycle_le a b a hab hba (le_inf (hab.trans inf_le_left) (hab.trans inf_le_left)),
    g.refl, map_one]

/-- The zero section of the dual-number thickening `X ×ₖ Spec k[ε] → X`. -/
private noncomputable def thickZero : X.left ⟶ XT :=
  pullback.lift (𝟙 _) (X.hom ≫ SquareZero.basePoint k k) (by
    rw [Category.id_comp, Category.assoc, SquareZero.basePoint_toBase, Category.comp_id])

private theorem thickZero_fst : thickZero X ≫ pT = 𝟙 _ := pullback.lift_fst _ _ _

private theorem thickZero_snd : thickZero X ≫ sT = X.hom ≫ SquareZero.basePoint k k :=
  pullback.lift_snd _ _ _

set_option maxHeartbeats 400000 in
private theorem thickZero_mulRight (G : RelativeGroupLaw k X.hom)
    (x : SchemeHomOver (SquareZero.toBase k k) X.hom)
    (hx : SquareZero.basePoint k k ≫ x.1 = (G.one (𝟙 _)).1) :
    thickZero X ≫ G.mulRight (SquareZero.toBase k k) x = 𝟙 _ := by
  have hψ : thickZero X ≫ sT ≫ SquareZero.toBase k k = X.hom := by
    rw [← Category.assoc, thickZero_snd, Category.assoc, SquareZero.basePoint_toBase,
      Category.comp_id]
  have h := G.mul_natural _ X.hom (thickZero X) hψ (G.fstPoint _) (G.sndPoint _ x)
  have h1 : GoodReductionJacobian.schemeHomOverComp (thickZero X) hψ
      (G.fstPoint (SquareZero.toBase k k)) =
        (⟨𝟙 X.left, Category.id_comp _⟩ : SchemeHomOver X.hom X.hom) :=
    Subtype.ext (thickZero_fst X)
  have h2 : GoodReductionJacobian.schemeHomOverComp (thickZero X) hψ
      (G.sndPoint (SquareZero.toBase k k) x) = G.one X.hom := by
    rw [← G.one_natural (𝟙 _) X.hom X.hom (Category.comp_id _)]
    apply Subtype.ext
    change thickZero X ≫ sT ≫ x.1 = X.hom ≫ (G.one (𝟙 _)).1
    rw [← Category.assoc, thickZero_snd, Category.assoc, hx]
  rw [h1, h2, G.mul_one] at h
  exact congrArg Subtype.val h

set_option maxHeartbeats 400000 in
private theorem mulRight_mul (G : RelativeGroupLaw k X.hom)
    (x y : SchemeHomOver (SquareZero.toBase k k) X.hom) :
    G.mulRight (SquareZero.toBase k k) (G.mul (SquareZero.toBase k k) x y) =
      pullback.lift (G.mulRight _ x) (sT) (G.mulRight_over _ x) ≫
        G.mulRight (SquareZero.toBase k k) y := by
  have hΦ : pullback.lift (G.mulRight _ x) (sT) (G.mulRight_over _ x) ≫ sT ≫
      SquareZero.toBase k k = sT ≫ SquareZero.toBase k k := by
    rw [← Category.assoc, pullback.lift_snd]
  have h1 := G.mul_natural _ _ _ hΦ (G.fstPoint (SquareZero.toBase k k)) (G.sndPoint _ y)
  have h2 : GoodReductionJacobian.schemeHomOverComp _ hΦ (G.fstPoint (SquareZero.toBase k k)) =
      G.mul _ (G.fstPoint (SquareZero.toBase k k)) (G.sndPoint _ x) :=
    Subtype.ext (pullback.lift_fst _ _ _)
  have h3 : GoodReductionJacobian.schemeHomOverComp _ hΦ (G.sndPoint (SquareZero.toBase k k) y) =
      G.sndPoint _ y := by
    apply Subtype.ext
    change _ ≫ sT ≫ y.1 = sT ≫ y.1
    rw [← Category.assoc, pullback.lift_snd]
  have h4 : G.sndPoint (SquareZero.toBase k k) (G.mul _ x y) =
      G.mul _ (G.sndPoint (SquareZero.toBase k k) x) (G.sndPoint _ y) :=
    G.mul_natural _ _ (sT) rfl x y
  rw [h2, h3, G.mul_assoc, ← h4] at h1
  exact (congrArg Subtype.val h1).symm

set_option maxHeartbeats 400000 in
private theorem appLE_eps {Y : Scheme.{u}} (ψ : Y ⟶ XT) (V : (XT).Opens) (V' : Y.Opens)
    (e : V' ≤ ψ ⁻¹ᵁ V) :
    (ψ.appLE V V' e).hom (AbelianDeformPolarisation.epsilonSection X V) =
      rO (le_top : V' ≤ ⊤) ((ψ ≫ sT).appTop.hom (DualThickeningSections.epsTop k)) := by
  have h := appLE_rO_apply ψ (U := ⊤) (V := ψ ⁻¹ᵁ ⊤) (le_top : V ≤ ⊤) le_top le_rfl e
    ((sT).appTop.hom (DualThickeningSections.epsTop k))
  rw [Scheme.Hom.appLE_eq_app] at h
  rw [Scheme.Hom.comp_appTop]
  exact h

set_option maxHeartbeats 400000 in
private theorem thickZero_eps (V : (XT).Opens) (W : X.left.Opens) (e : W ≤ thickZero X ⁻¹ᵁ V) :
    ((thickZero X).appLE V W e).hom (AbelianDeformPolarisation.epsilonSection X V) = 0 := by
  have hbp : (SquareZero.basePoint k k).appTop.hom (DualThickeningSections.epsTop k) = 0 := by
    have h := congrArg (fun F ↦ F.hom (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k))
      (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom))
    change (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
      (TrivSqZeroExt.fst (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k)) = _ at h
    rw [TrivSqZeroExt.fst_inr, map_zero] at h
    exact h.symm
  rw [appLE_eps, thickZero_snd, Scheme.Hom.comp_appTop]
  change rO _ (X.hom.appTop.hom ((SquareZero.basePoint k k).appTop.hom
    (DualThickeningSections.epsTop k))) = 0
  rw [hbp, map_zero, map_zero]

set_option maxHeartbeats 400000 in
private theorem exists_expansion (φ : XT ⟶ X.left) (hφ : thickZero X ≫ φ = 𝟙 _)
    (W : X.left.Opens) (hW : pT ⁻¹ᵁ W ≤ φ ⁻¹ᵁ W) (f : Γ(X.left, W)) :
    ∃ g, (φ.appLE W (pT ⁻¹ᵁ W) hW).hom f = DualThickeningSections.dualSection X W (f, g) := by
  obtain ⟨⟨a, g⟩, h⟩ :=
    DualThickeningSections.dualSection_surjective X W ((φ.appLE W _ hW).hom f)
  refine ⟨g, ?_⟩
  have hle : W ≤ thickZero X ⁻¹ᵁ (pT ⁻¹ᵁ W) :=
    le_of_eq (congrArg (· ⁻¹ᵁ W) (thickZero_fst X)).symm
  have h1 := congrArg ((thickZero X).appLE (pT ⁻¹ᵁ W) W hle).hom h
  rw [appLE_comp_apply, appLE_apply_of_eq_id hφ] at h1
  have ha : a = f := by
    rw [← h1]
    simp only [DualThickeningSections.dualSection, map_add, map_mul, thickZero_eps, zero_mul,
      add_zero]
    rw [Scheme.Hom.app_eq_appLE, appLE_comp_apply, appLE_apply_of_eq_id (thickZero_fst X)]
  rw [← h, ha]

private theorem scaleMap_toBase (c : k) :
    SquareZero.specMap k (c • (LinearMap.id : k →ₗ[k] k)) ≫ SquareZero.toBase k k =
      SquareZero.toBase k k :=
  SquareZero.specMap_toBase k (c • (LinearMap.id : k →ₗ[k] k))

/-- The scaling `ε ↦ c ε` on the dual-number thickening, over `X`. -/
private noncomputable def thickScale (c : k) : XT ⟶ XT :=
  pullback.lift (pT) (sT ≫ SquareZero.specMap k (c • (LinearMap.id : k →ₗ[k] k))) (by
    rw [pullback.condition, Category.assoc, scaleMap_toBase])

private theorem thickScale_fst (c : k) : thickScale X c ≫ pT = pT := pullback.lift_fst _ _ _

private theorem thickScale_snd (c : k) :
    thickScale X c ≫ sT = sT ≫ SquareZero.specMap k (c • (LinearMap.id : k →ₗ[k] k)) :=
  pullback.lift_snd _ _ _

set_option maxHeartbeats 400000 in
private theorem mulRight_scale (G : RelativeGroupLaw k X.hom) (c : k)
    (x y : SchemeHomOver (SquareZero.toBase k k) X.hom)
    (hxy : y.1 = SquareZero.specMap k (c • (LinearMap.id : k →ₗ[k] k)) ≫ x.1) :
    G.mulRight (SquareZero.toBase k k) y =
      thickScale X c ≫ G.mulRight (SquareZero.toBase k k) x := by
  have hΨ : thickScale X c ≫ sT ≫ SquareZero.toBase k k = sT ≫ SquareZero.toBase k k := by
    rw [← Category.assoc, thickScale_snd, Category.assoc, scaleMap_toBase]
  have h1 := G.mul_natural _ _ _ hΨ (G.fstPoint (SquareZero.toBase k k)) (G.sndPoint _ x)
  have h2 : GoodReductionJacobian.schemeHomOverComp _ hΨ (G.fstPoint (SquareZero.toBase k k)) =
      G.fstPoint _ := Subtype.ext (thickScale_fst X c)
  have h3 : GoodReductionJacobian.schemeHomOverComp _ hΨ (G.sndPoint (SquareZero.toBase k k) x) =
      G.sndPoint _ y := by
    apply Subtype.ext
    change _ ≫ sT ≫ x.1 = sT ≫ y.1
    rw [← Category.assoc, thickScale_snd, Category.assoc, hxy]
  rw [h2, h3] at h1
  exact (congrArg Subtype.val h1).symm

set_option maxHeartbeats 400000 in
private theorem thickScale_eps (c : k) (W : X.left.Opens)
    (e : pT ⁻¹ᵁ W ≤ thickScale X c ⁻¹ᵁ (pT ⁻¹ᵁ W)) :
    ((thickScale X c).appLE (pT ⁻¹ᵁ W) (pT ⁻¹ᵁ W) e).hom
        (AbelianDeformPolarisation.epsilonSection X _) =
      ((pT).app W).hom ((X.hom.appLE ⊤ W le_top).hom
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) *
          AbelianDeformPolarisation.epsilonSection X _ := by
  have hm : TrivSqZeroExt.map (R' := k) (c • (LinearMap.id : k →ₗ[k] k))
      (TrivSqZeroExt.inr (1 : k)) = TrivSqZeroExt.inl c * TrivSqZeroExt.inr 1 := by
    rw [TrivSqZeroExt.inl_mul_inr]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_map, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_inr]
    · rw [TrivSqZeroExt.snd_map, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inr,
        LinearMap.smul_apply, LinearMap.id_apply]
  have hs := congrArg (fun F ↦ F.hom (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      (TrivSqZeroExt.map (R' := k) (c • (LinearMap.id : k →ₗ[k] k))).toRingHom))
  have hb := congrArg (fun F ↦ F.hom c)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))))
  have h1 : (SquareZero.specMap k (c • (LinearMap.id : k →ₗ[k] k))).appTop.hom
      (DualThickeningSections.epsTop k) =
      (SquareZero.toBase k k).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) *
        DualThickeningSections.epsTop k := by
    calc (SquareZero.specMap k (c • (LinearMap.id : k →ₗ[k] k))).appTop.hom
          (DualThickeningSections.epsTop k)
        = (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).inv.hom
            (TrivSqZeroExt.map (R' := k) (c • (LinearMap.id : k →ₗ[k] k))
              (TrivSqZeroExt.inr (1 : k))) := hs.symm
      _ = (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k k))).inv.hom
            (TrivSqZeroExt.inl c * TrivSqZeroExt.inr 1) := by rw [hm]
      _ = _ := by
        rw [map_mul]
        exact congrArg (· * DualThickeningSections.epsTop k) hb
  have hsc (y : Γ(Spec (CommRingCat.of k), ⊤)) :
      rO (le_top : pT ⁻¹ᵁ W ≤ ⊤) ((sT).appTop.hom ((SquareZero.toBase k k).appTop.hom y)) =
        ((pT).app W).hom ((X.hom.appLE ⊤ W le_top).hom y) := by
    have hc : (sT).appTop.hom ((SquareZero.toBase k k).appTop.hom y) =
        (pT).appTop.hom (X.hom.appTop.hom y) := by
      have h := congrArg (fun F : XT ⟶ Spec (CommRingCat.of k) ↦ F.appTop.hom y)
        (pullback.condition (f := X.hom) (g := SquareZero.toBase k k))
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
      exact h.symm
    rw [hc]
    exact DualThickeningSections.proj_app_rO X (le_top : W ≤ ⊤) _
  rw [appLE_eps, thickScale_snd, Scheme.Hom.comp_appTop]
  change rO _ ((sT).appTop.hom ((SquareZero.specMap k (c • (LinearMap.id : k →ₗ[k] k))).appTop.hom
    (DualThickeningSections.epsTop k))) = _
  rw [h1, map_mul, map_mul]
  exact congrArg (· * AbelianDeformPolarisation.epsilonSection X _) (hsc _)

/-- A morphism from the dual-number thickening that restricts to the identity on the zero
section and preserves the preimages of opens. -/
private structure FirstOrderMap where
  map : XT ⟶ X.left
  zero : thickZero X ≫ map = 𝟙 _
  opens : ∀ W : X.left.Opens, pT ⁻¹ᵁ W ≤ map ⁻¹ᵁ W

variable {X}

/-- The first-order part `D f` in `φ^♯ f = f + ε D f`. -/
private noncomputable def firstDeriv (T : FirstOrderMap X) (W : X.left.Opens)
    (f : Γ(X.left, W)) : Γ(X.left, W) :=
  Classical.choose (exists_expansion X T.map T.zero W (T.opens W) f)

private theorem firstDeriv_spec (T : FirstOrderMap X) (W : X.left.Opens) (f : Γ(X.left, W)) :
    (T.map.appLE W (pT ⁻¹ᵁ W) (T.opens W)).hom f =
      DualThickeningSections.dualSection X W (f, firstDeriv T W f) :=
  Classical.choose_spec (exists_expansion X T.map T.zero W (T.opens W) f)

private theorem firstDeriv_eq (T : FirstOrderMap X) {W : X.left.Opens} {f g : Γ(X.left, W)}
    (e : pT ⁻¹ᵁ W ≤ T.map ⁻¹ᵁ W)
    (h : (T.map.appLE W (pT ⁻¹ᵁ W) e).hom f = DualThickeningSections.dualSection X W (f, g)) :
    firstDeriv T W f = g :=
  (DualNumberThickening.eq_of_fst_app_add_epsilon_mul_eq X
    ((firstDeriv_spec T W f).symm.trans h)).2

set_option maxHeartbeats 400000 in
private theorem firstDeriv_rO (T : FirstOrderMap X) {W W' : X.left.Opens} (h : W' ≤ W)
    (f : Γ(X.left, W)) : firstDeriv T W' (rO h f) = rO h (firstDeriv T W f) := by
  apply firstDeriv_eq T (T.opens W')
  exact (appLE_rO_apply T.map h ((pT).preimage_mono h) (T.opens W) (T.opens W') f).trans
    ((congrArg (rO ((pT).preimage_mono h)) (firstDeriv_spec T W f)).trans
      (DualNumberThickening.res_fst_app_add_epsilon_mul X h _ _))

set_option maxHeartbeats 400000 in
private theorem firstDeriv_mul (T : FirstOrderMap X) (W : X.left.Opens) (f₁ f₂ : Γ(X.left, W)) :
    firstDeriv T W (f₁ * f₂) = f₁ * firstDeriv T W f₂ + f₂ * firstDeriv T W f₁ := by
  apply firstDeriv_eq T (T.opens W)
  rw [map_mul, firstDeriv_spec T W f₁, firstDeriv_spec T W f₂]
  simp only [DualThickeningSections.dualSection, map_add, map_mul]
  exact dual_mul_step _ _ _ _ _ (DualNumberThickening.epsilonSection_mul_self X _)

set_option maxHeartbeats 400000 in
private theorem firstDeriv_comp (T₁ T₂ T : FirstOrderMap X) (Φ : XT ⟶ XT)
    (h₁ : Φ ≫ pT = T₁.map) (h₂ : Φ ≫ sT = sT) (h : T.map = Φ ≫ T₂.map)
    (W : X.left.Opens) (f : Γ(X.left, W)) :
    firstDeriv T W f = firstDeriv T₁ W f + firstDeriv T₂ W f := by
  apply firstDeriv_eq T (T.opens W)
  have hle : pT ⁻¹ᵁ W ≤ Φ ⁻¹ᵁ (pT ⁻¹ᵁ W) :=
    (T₁.opens W).trans (le_of_eq (congrArg (· ⁻¹ᵁ W) h₁).symm)
  have hP (y : Γ(X.left, W)) :
      (Φ.appLE (pT ⁻¹ᵁ W) (pT ⁻¹ᵁ W) hle).hom (((pT).app W).hom y) =
        DualThickeningSections.dualSection X W (y, firstDeriv T₁ W y) := by
    rw [Scheme.Hom.app_eq_appLE, appLE_comp_apply,
      appLE_apply_congr h₁ (U := W) (V := pT ⁻¹ᵁ W) _ (T₁.opens W)]
    exact firstDeriv_spec T₁ W y
  have hε : (Φ.appLE (pT ⁻¹ᵁ W) (pT ⁻¹ᵁ W) hle).hom
      (AbelianDeformPolarisation.epsilonSection X (pT ⁻¹ᵁ W)) =
        AbelianDeformPolarisation.epsilonSection X (pT ⁻¹ᵁ W) := by
    rw [appLE_eps, h₂, AbelianDeformPolarisation.epsilonSection]
  rw [appLE_apply_congr h (U := W) (V := pT ⁻¹ᵁ W) _
      (hle.trans (Φ.preimage_mono (T₂.opens W))),
    ← appLE_comp_apply Φ T₂.map (T₂.opens W) hle, firstDeriv_spec T₂ W f]
  simp only [DualThickeningSections.dualSection, map_add, map_mul]
  rw [hP, hP, hε]
  simp only [DualThickeningSections.dualSection]
  exact dual_add_step _ _ _ _ _ (DualNumberThickening.epsilonSection_mul_self X _)

set_option maxHeartbeats 400000 in
private theorem firstDeriv_scale (T₁ T : FirstOrderMap X) (c : k)
    (h : T.map = thickScale X c ≫ T₁.map) (W : X.left.Opens) (f : Γ(X.left, W)) :
    firstDeriv T W f = (X.hom.appLE ⊤ W le_top).hom
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) * firstDeriv T₁ W f := by
  apply firstDeriv_eq T (T.opens W)
  have hle : pT ⁻¹ᵁ W ≤ thickScale X c ⁻¹ᵁ (pT ⁻¹ᵁ W) :=
    le_of_eq (congrArg (· ⁻¹ᵁ W) (thickScale_fst X c)).symm
  have hP (y : Γ(X.left, W)) :
      ((thickScale X c).appLE (pT ⁻¹ᵁ W) (pT ⁻¹ᵁ W) hle).hom (((pT).app W).hom y) =
        ((pT).app W).hom y := by
    rw [Scheme.Hom.app_eq_appLE, appLE_comp_apply,
      appLE_apply_congr (thickScale_fst X c) (U := W) (V := pT ⁻¹ᵁ W) _ le_rfl]
  rw [appLE_apply_congr h (U := W) (V := pT ⁻¹ᵁ W) _
      (hle.trans ((thickScale X c).preimage_mono (T₁.opens W))),
    ← appLE_comp_apply (thickScale X c) T₁.map (T₁.opens W) hle, firstDeriv_spec T₁ W f]
  simp only [DualThickeningSections.dualSection, map_add, map_mul]
  rw [hP, hP, thickScale_eps]
  exact dual_scale_step _ _ _ _

/-- The coefficient `D(u_ab) u_ba` of the logarithmic derivative of a unit cocycle. -/
private noncomputable def logCoef (T : FirstOrderMap X) {ι : Type u} {U : ι → X.left.Opens}
    (g : Scheme.Modules.UnitCocycle U) (W : X.left.Opens) (a b : ι) (hab : W ≤ U a ⊓ U b)
    (hba : W ≤ U b ⊓ U a) : Γ(X.left, W) :=
  firstDeriv T W (rO hab (g.u a b)) * rO hba (g.u b a)

set_option maxHeartbeats 400000 in
private theorem logCoef_rO (T : FirstOrderMap X) {ι : Type u} {U : ι → X.left.Opens}
    (g : Scheme.Modules.UnitCocycle U) {W W' : X.left.Opens} (h : W' ≤ W) (a b : ι)
    (hab : W ≤ U a ⊓ U b) (hba : W ≤ U b ⊓ U a) (hab' : W' ≤ U a ⊓ U b)
    (hba' : W' ≤ U b ⊓ U a) :
    rO h (logCoef T g W a b hab hba) = logCoef T g W' a b hab' hba' := by
  unfold logCoef
  rw [map_mul, ← firstDeriv_rO, rO_rO, rO_rO]

set_option maxHeartbeats 400000 in
private theorem logCoef_cocycle (T : FirstOrderMap X) {ι : Type u} {U : ι → X.left.Opens}
    (g : Scheme.Modules.UnitCocycle U) {W : X.left.Opens} (a b c : ι)
    (hab : W ≤ U a ⊓ U b) (hba : W ≤ U b ⊓ U a) (hbc : W ≤ U b ⊓ U c) (hcb : W ≤ U c ⊓ U b)
    (hac : W ≤ U a ⊓ U c) (hca : W ≤ U c ⊓ U a) :
    logCoef T g W b c hbc hcb - logCoef T g W a c hac hca + logCoef T g W a b hab hba = 0 := by
  have hxy := g.cocycle_le a b c hab hbc hac
  have hdz : firstDeriv T W (rO hac (g.u a c)) =
      rO hab (g.u a b) * firstDeriv T W (rO hbc (g.u b c)) +
        rO hbc (g.u b c) * firstDeriv T W (rO hab (g.u a b)) := by
    rw [← hxy, firstDeriv_mul]
  exact logDeriv_cocycle_step _ _ _ _ _ _ _ _ _ hxy (unitCocycle_mul_swap g a b hab hba)
    (unitCocycle_mul_swap g b c hbc hcb) (unitCocycle_mul_swap g a c hac hca) hdz

end TranslationCocycleSteps

theorem nonempty_translationCocycle_aux
    {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    {K : X.left.OrderedAffineCover} (g : Scheme.Modules.UnitCocycle K.U) :
    Nonempty (TranslationCocycle X G g) := by
  classical
  have hOpens (v : Lie X G) (U : X.left.Opens) :
      let p := tangentPoint X G v
      (pullback.fst X.hom (SquareZero.toBase k k)) ⁻¹ᵁ U =
        G.mulRight (SquareZero.toBase k k) ⟨p.val, p.property.1⟩ ⁻¹ᵁ U :=
    AbelianDeformInvariantDifferentialsSupportPoints.mulRight_tangent_preimage_eq X G
      (tangentPoint X G v) U
  let T : Lie X G → FirstOrderMap X := fun v ↦
    { map := G.mulRight (SquareZero.toBase k k)
        ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩
      zero := thickZero_mulRight X G _ (tangentPoint X G v).property.2
      opens := fun W ↦ (hOpens v W).le }
  have hab (ij : Fin 2 → K.ι) :
      Stacks.CategoryTheory.CechComplex.inter K.U ij ≤ K.U (ij 0) ⊓ K.U (ij 1) :=
    le_inf (leOfHom (Stacks.CategoryTheory.CechComplex.interπ K.U ij 0))
      (leOfHom (Stacks.CategoryTheory.CechComplex.interπ K.U ij 1))
  have hba (ij : Fin 2 → K.ι) :
      Stacks.CategoryTheory.CechComplex.inter K.U ij ≤ K.U (ij 1) ⊓ K.U (ij 0) :=
    le_inf (leOfHom (Stacks.CategoryTheory.CechComplex.interπ K.U ij 1))
      (leOfHom (Stacks.CategoryTheory.CechComplex.interπ K.U ij 0))
  let w (v : Lie X G) (ij : Fin 2 → K.ι) :
      Γ(X.left, Stacks.CategoryTheory.CechComplex.inter K.U ij) :=
    logCoef (T v) g _ (ij 0) (ij 1) (hab ij) (hba ij)
  have hw (v : Lie X G) (s : Fin 3 → K.ι) :
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
        ((AbelianDeformCohomology.structureSections X).map
          (Stacks.CategoryTheory.CechComplex.interMap K.U s i.succAbove).op).hom
            (w v (s ∘ i.succAbove)) = 0 := by
    have hs (a b : Fin 3) :
        Stacks.CategoryTheory.CechComplex.inter K.U s ≤ K.U (s a) ⊓ K.U (s b) :=
      le_inf (leOfHom (Stacks.CategoryTheory.CechComplex.interπ K.U s a))
        (leOfHom (Stacks.CategoryTheory.CechComplex.interπ K.U s b))
    have hterm (σ : Fin 2 → Fin 3) :
        ((AbelianDeformCohomology.structureSections X).map
          (Stacks.CategoryTheory.CechComplex.interMap K.U s σ).op).hom (w v (s ∘ σ)) =
          logCoef (T v) g _ (s (σ 0)) (s (σ 1)) (hs (σ 0) (σ 1)) (hs (σ 1) (σ 0)) := by
      change Scheme.Modules.GlueOfCocycle.rO
        (leOfHom (Stacks.CategoryTheory.CechComplex.interMap K.U s σ))
        (logCoef (T v) g _ (s (σ 0)) (s (σ 1)) (hab (s ∘ σ)) (hba (s ∘ σ))) = _
      exact logCoef_rO (T v) g _ _ _ _ _ _ _
    rw [Fin.sum_univ_three, hterm, hterm, hterm]
    exact alt_sum_three _ _ _ (logCoef_cocycle (T v) g (s 0) (s 1) (s 2) _ _ _ _ _ _)
  choose z hz using fun v ↦ StructureCechCycles.exists_cycle K (w v) (hw v)
  have hadd (v v' : Lie X G) : z (v + v') = z v + z v' := by
    apply StructureCechCycles.cycles_ext K
    intro t
    rw [map_add, map_add, hz, hz, hz]
    have hτ : (⟨(tangentPoint X G (v + v')).val, (tangentPoint X G (v + v')).property.1⟩ :
        SchemeHomOver (SquareZero.toBase k k) X.hom) =
        G.mul (SquareZero.toBase k k)
          ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩
          ⟨(tangentPoint X G v').val, (tangentPoint X G v').property.1⟩ :=
      (tangentPoint_add_and_scale X G).1 v v'
    have hD := firstDeriv_comp (T v) (T v') (T (v + v'))
      (pullback.lift (T v).map (pullback.snd X.hom (SquareZero.toBase k k))
        (G.mulRight_over _ _)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      ((congrArg (G.mulRight (SquareZero.toBase k k)) hτ).trans (mulRight_mul X G _ _))
      _ (Scheme.Modules.GlueOfCocycle.rO (hab t) (g.u (t 0) (t 1)))
    exact (congrArg (· * Scheme.Modules.GlueOfCocycle.rO (hba t) (g.u (t 1) (t 0))) hD).trans
      (add_mul _ _ _)
  have hsmul (c : k) (v : Lie X G) : z (c • v) = (RingHom.id k) c • z v := by
    apply StructureCechCycles.cycles_ext K
    intro t
    rw [map_smul, map_smul, hz, hz]
    have hD := firstDeriv_scale (T v) (T (c • v)) c
      (mulRight_scale X G c _ _ ((tangentPoint_add_and_scale X G).2 c v)) _
      (Scheme.Modules.GlueOfCocycle.rO (hab t) (g.u (t 0) (t 1)))
    exact (congrArg (· * Scheme.Modules.GlueOfCocycle.rO (hba t) (g.u (t 1) (t 0))) hD).trans
      (mul_assoc _ _ _)
  refine ⟨{ cycles := { toFun := z, map_add' := hadd, map_smul' := hsmul }
            opens_eq := hOpens
            on_overlap := ?_ }⟩
  intro v ij
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hz v ij]
  exact (firstDeriv_spec (T v) _ _).trans
    (dual_unit_step ((pullback.fst X.hom (SquareZero.toBase k k)).app _).hom
      (AbelianDeformPolarisation.epsilonSection X _) _ _ _
      (unitCocycle_mul_swap g (ij 0) (ij 1) (hab ij) (hba ij)))

#print axioms nonempty_translationCocycle_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation

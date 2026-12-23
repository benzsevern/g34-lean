module

public import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationDefs
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_exists_algEquiv_tensor_sections_pullback_fst_preimage_of_isAffineOpen

/-! # Sections of the split first-order thickening

For a scheme `X` over a field `k`, let `p` be the first projection of `X ×_k Spec k[ε]`. Over the
preimage of an affine open `W` the map `(α, β) ↦ p α + ε p β` is a bijection onto the sections;
over the preimage of any open it is injective; and when `p α + ε p β` is a unit over the preimage
of an affine open, `α` is a unit. These are the computations behind the injectivity of
`c ↦ 1 + ε c` on first-order transition units (Unit 8.6). -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.DualNumberThickening

open HodgeLean.Foundations.Library.Families.AbelianDeformPolarisation (epsilonSection)

universe u

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

local notation "t" => SquareZero.toBase k k

/-- The dual-number generator restricts to the dual-number generator. -/
theorem epsilonSection_res {V W : (pullback X.hom t).Opens} (h : W ≤ V) :
    ((pullback X.hom t).presheaf.map (homOfLE h).op).hom (epsilonSection X V) =
      epsilonSection X W := by
  simp only [epsilonSection]
  exact Scheme.Modules.GlueOfCocycle.rO_rO _ _ _

/-- The square of the dual-number generator vanishes. -/
theorem epsilonSection_mul_self (V : (pullback X.hom t).Opens) :
    epsilonSection X V * epsilonSection X V = 0 := by
  simp only [epsilonSection, ← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]

/-- Restriction carries `p α + ε p β` to the same expression in the restrictions of `α`
and `β`. -/
theorem res_fst_app_add_epsilon_mul {V W : X.left.Opens} (h : W ≤ V) (α β : Γ(X.left, V)) :
    ((pullback X.hom t).presheaf.map (homOfLE ((pullback.fst X.hom t).preimage_mono h)).op).hom
        (((pullback.fst X.hom t).app V).hom α +
          epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ V) * ((pullback.fst X.hom t).app V).hom β) =
      ((pullback.fst X.hom t).app W).hom ((X.left.presheaf.map (homOfLE h).op).hom α) +
        epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ W) *
          ((pullback.fst X.hom t).app W).hom ((X.left.presheaf.map (homOfLE h).op).hom β) := by
  have e : ∀ y : Γ(X.left, V),
      ((pullback X.hom t).presheaf.map (homOfLE ((pullback.fst X.hom t).preimage_mono h)).op).hom
          (((pullback.fst X.hom t).app V).hom y) =
        ((pullback.fst X.hom t).app W).hom ((X.left.presheaf.map (homOfLE h).op).hom y) :=
    fun y => (ConcreteCategory.congr_hom ((pullback.fst X.hom t).naturality (homOfLE h).op) y).symm
  rw [map_add, map_mul, e, e, epsilonSection_res]

/-- Over the preimage of an affine open, every section is `p α + ε p β` for exactly one pair
`(α, β)` of sections of the closed fibre. -/
theorem bijective_fst_app_add_epsilon_mul_of_isAffineOpen {W : X.left.Opens}
    (hW : IsAffineOpen W) :
    Function.Bijective fun αβ : Γ(X.left, W) × Γ(X.left, W) =>
      ((pullback.fst X.hom t).app W).hom αβ.1 +
        epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ W) * ((pullback.fst X.hom t).app W).hom αβ.2 := by
  let := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
  let := Scheme.TwoAffineOpenCover.algebraOfHom
    (pullback.snd X.hom (Scheme.TwoAffineOpenCover.specMap k (TrivSqZeroExt k k)))
    (pullback.fst X.hom (Scheme.TwoAffineOpenCover.specMap k (TrivSqZeroExt k k)) ⁻¹ᵁ W)
  obtain ⟨e, he⟩ :=
    Scheme.exists_algEquiv_tensor_sections_pullback_fst_preimage_of_isAffineOpen X.hom W hW
      (TrivSqZeroExt k k)
  have he' : ∀ s : Γ(X.left, W), e ((1 : TrivSqZeroExt k k) ⊗ₜ[k] s) =
      ((pullback.fst X.hom t).app W).hom s := he
  obtain ⟨e', h1, hε⟩ : ∃ e' : TrivSqZeroExt k k ⊗[k] Γ(X.left, W) ≃+*
      Γ(pullback X.hom t, pullback.fst X.hom t ⁻¹ᵁ W),
      (∀ s : Γ(X.left, W), e' ((1 : TrivSqZeroExt k k) ⊗ₜ[k] s) =
        ((pullback.fst X.hom t).app W).hom s) ∧
      ∀ s : Γ(X.left, W), e' ((TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) ⊗ₜ[k] s) =
        epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ W) * ((pullback.fst X.hom t).app W).hom s := by
    refine ⟨e.toRingEquiv, he', fun s => ?_⟩
    have h2 : ((TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) ⊗ₜ[k] s : TrivSqZeroExt k k ⊗[k] Γ(X.left, W)) =
        (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) • ((1 : TrivSqZeroExt k k) ⊗ₜ[k] s) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change e ((TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) ⊗ₜ[k] s) = _
    rw [h2, map_smul, Algebra.smul_def, he']
    rfl
  have hφ : ∀ αβ : Γ(X.left, W) × Γ(X.left, W),
      ((pullback.fst X.hom t).app W).hom αβ.1 +
          epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ W) * ((pullback.fst X.hom t).app W).hom αβ.2 =
        e' ((1 : TrivSqZeroExt k k) ⊗ₜ[k] αβ.1 + (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) ⊗ₜ[k] αβ.2) := by
    intro αβ
    rw [map_add, h1, hε]
  constructor
  · intro x y hxy
    have h2 := e'.injective ((hφ x).symm.trans (hxy.trans (hφ y)))
    have hfst := congrArg ((TensorProduct.lid k Γ(X.left, W)).toLinearMap ∘ₗ
      TensorProduct.map (TrivSqZeroExt.fstHom k k k).toLinearMap LinearMap.id) h2
    have hsnd := congrArg ((TensorProduct.lid k Γ(X.left, W)).toLinearMap ∘ₗ
      TensorProduct.map (TrivSqZeroExt.sndHom k k) LinearMap.id) h2
    simp only [LinearMap.comp_apply, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, AlgHom.toLinearMap_apply,
      TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.fst_one,
      TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, one_smul, zero_smul,
      add_zero, zero_add] at hfst hsnd
    exact Prod.ext hfst hsnd
  · intro x
    obtain ⟨y, rfl⟩ := e'.surjective x
    induction y using TensorProduct.inductionOn with
    | tmul a s =>
      refine ⟨(a.fst • s, a.snd • s), ?_⟩
      have ht : (a ⊗ₜ[k] s : TrivSqZeroExt k k ⊗[k] Γ(X.left, W)) =
          (1 : TrivSqZeroExt k k) ⊗ₜ[k] (a.fst • s) +
            (TrivSqZeroExt.inr (1 : k) : TrivSqZeroExt k k) ⊗ₜ[k] (a.snd • s) := by
        rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
        congr 1
        ext <;> simp
      rw [ht]
      exact hφ (a.fst • s, a.snd • s)
    | add y z hy hz =>
      obtain ⟨αβ, hαβ⟩ := hy
      obtain ⟨αβ', hαβ'⟩ := hz
      refine ⟨αβ + αβ', ?_⟩
      rw [map_add, ← hαβ, ← hαβ']
      simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]
      abel

/-- Over the preimage of any open, `p α + ε p β = 0` forces `α = 0` and `β = 0`. -/
theorem eq_zero_of_fst_app_add_epsilon_mul_eq_zero {V : X.left.Opens} {α β : Γ(X.left, V)}
    (h : ((pullback.fst X.hom t).app V).hom α +
        epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ V) * ((pullback.fst X.hom t).app V).hom β = 0) :
    α = 0 ∧ β = 0 := by
  have loc : ∀ x ∈ V, ∃ W : X.left.Opens, ∃ hWV : W ≤ V, x ∈ W ∧
      (X.left.presheaf.map (homOfLE hWV).op).hom α = 0 ∧
      (X.left.presheaf.map (homOfLE hWV).op).hom β = 0 := by
    intro x hx
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
      X.left.isBasis_affineOpens.exists_subset_of_mem_open hx V.2
    have hWV' : W ≤ V := hWV
    refine ⟨W, hWV', hxW, ?_⟩
    have h' := congrArg ((pullback X.hom t).presheaf.map
      (homOfLE ((pullback.fst X.hom t).preimage_mono hWV')).op).hom h
    rw [res_fst_app_add_epsilon_mul, map_zero] at h'
    have h0 : ((X.left.presheaf.map (homOfLE hWV').op).hom α,
        (X.left.presheaf.map (homOfLE hWV').op).hom β) = ((0 : Γ(X.left, W)), (0 : Γ(X.left, W))) :=
      (bijective_fst_app_add_epsilon_mul_of_isAffineOpen X hW).1 (by
        show _ + _ * _ = ((pullback.fst X.hom t).app W).hom 0 +
          epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ W) * ((pullback.fst X.hom t).app W).hom 0
        rw [map_zero, mul_zero, add_zero]
        exact h')
    exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
  have key : ∀ s : Γ(X.left, V), (∀ x ∈ V, ∃ W : X.left.Opens, ∃ hWV : W ≤ V, x ∈ W ∧
      (X.left.presheaf.map (homOfLE hWV).op).hom s = 0) → s = 0 := by
    intro s hs
    refine TopCat.Presheaf.section_ext X.left.sheaf V s (0 : Γ(X.left, V)) fun x hx => ?_
    obtain ⟨W, hWV, hxW, hsW⟩ := hs x hx
    have hsW' : X.left.presheaf.map (homOfLE hWV).op s = 0 := hsW
    calc X.left.presheaf.germ V x hx s
        = X.left.presheaf.germ W x hxW (X.left.presheaf.map (homOfLE hWV).op s) :=
          (X.left.presheaf.germ_res_apply (homOfLE hWV) x hxW s).symm
      _ = X.left.presheaf.germ W x hxW 0 := by rw [hsW']
      _ = 0 := map_zero _
      _ = X.left.presheaf.germ V x hx 0 := (map_zero _).symm
  exact ⟨key α fun x hx => (loc x hx).imp fun W ⟨hWV, hxW, hα, _⟩ => ⟨hWV, hxW, hα⟩,
    key β fun x hx => (loc x hx).imp fun W ⟨hWV, hxW, _, hβ⟩ => ⟨hWV, hxW, hβ⟩⟩

/-- Over the preimage of any open, the pair `(α, β)` is determined by `p α + ε p β`. -/
theorem eq_of_fst_app_add_epsilon_mul_eq {V : X.left.Opens} {α β α' β' : Γ(X.left, V)}
    (h : ((pullback.fst X.hom t).app V).hom α +
        epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ V) * ((pullback.fst X.hom t).app V).hom β =
      ((pullback.fst X.hom t).app V).hom α' +
        epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ V) * ((pullback.fst X.hom t).app V).hom β') :
    α = α' ∧ β = β' := by
  have h0 := eq_zero_of_fst_app_add_epsilon_mul_eq_zero X (α := α - α') (β := β - β')
    (by rw [map_sub, map_sub]; linear_combination h)
  exact ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩

/-- Over the preimage of an affine open, if `p α + ε p β` is a unit then so is `α`. -/
theorem isUnit_of_isUnit_fst_app_add_epsilon_mul {W : X.left.Opens} (hW : IsAffineOpen W)
    {α β : Γ(X.left, W)}
    (h : IsUnit (((pullback.fst X.hom t).app W).hom α +
        epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ W) * ((pullback.fst X.hom t).app W).hom β)) :
    IsUnit α := by
  obtain ⟨⟨α', β'⟩, hμ⟩ := (bijective_fst_app_add_epsilon_mul_of_isAffineOpen X hW).2
    (↑h.unit⁻¹ : Γ(pullback X.hom t, pullback.fst X.hom t ⁻¹ᵁ W))
  have hinv := h.unit.inv_mul
  rw [← hμ, IsUnit.unit_spec] at hinv
  dsimp only at hinv
  have hε := epsilonSection_mul_self X (pullback.fst X.hom t ⁻¹ᵁ W)
  have h2 := eq_of_fst_app_add_epsilon_mul_eq X (α := α' * α) (β := α' * β + β' * α)
    (α' := 1) (β' := 0) (by
      simp only [map_mul, map_add, map_one, map_zero, mul_zero, add_zero]
      linear_combination hinv -
        (((pullback.fst X.hom t).app W).hom β' * ((pullback.fst X.hom t).app W).hom β) * hε)
  exact IsUnit.of_mul_eq_one_right α' h2.1

/-- Comparing `(p α₁ + ε p β₁)(1 + ε p a) = (1 + ε p b)(p α₀ + ε p β₀)` with `α₀`, `α₁` invertible
gives `a - b = α₀⁻¹ β₀ - α₁⁻¹ β₁`. -/
theorem sub_eq_of_mul_one_add_epsilon_eq {V : X.left.Opens}
    {α₁ β₁ α₀ β₀ a b v₀ v₁ : Γ(X.left, V)}
    (h : (((pullback.fst X.hom t).app V).hom α₁ +
          epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ V) * ((pullback.fst X.hom t).app V).hom β₁) *
        (1 + epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ V) * ((pullback.fst X.hom t).app V).hom a) =
      (1 + epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ V) * ((pullback.fst X.hom t).app V).hom b) *
        (((pullback.fst X.hom t).app V).hom α₀ +
          epsilonSection X (pullback.fst X.hom t ⁻¹ᵁ V) * ((pullback.fst X.hom t).app V).hom β₀))
    (hv₀ : v₀ * α₀ = 1) (hv₁ : v₁ * α₁ = 1) :
    a - b = v₀ * β₀ - v₁ * β₁ := by
  have hε := epsilonSection_mul_self X (pullback.fst X.hom t ⁻¹ᵁ V)
  obtain ⟨hA, hB⟩ := eq_of_fst_app_add_epsilon_mul_eq X (α := α₁) (β := β₁ + α₁ * a)
    (α' := α₀) (β' := β₀ + b * α₀) (by
      simp only [map_add, map_mul]
      linear_combination h + (((pullback.fst X.hom t).app V).hom b *
          ((pullback.fst X.hom t).app V).hom β₀ -
        ((pullback.fst X.hom t).app V).hom a * ((pullback.fst X.hom t).app V).hom β₁) * hε)
  linear_combination v₁ * hB + (b - a + β₀ * v₀) * hv₁ - (b * v₁ + β₀ * v₀ * v₁) * hA -
    β₀ * v₁ * hv₀

end HodgeLean.Foundations.Library.Families.DualNumberThickening

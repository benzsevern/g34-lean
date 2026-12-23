module

public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportTranslation
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_exists_algEquiv_sections_pullback_fst_preimage_tensor_of_isAffineOpen
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_exists_tangentPoints_equiv_linearMap_cotangentSpace
public import HodgeLean.Ported.Hironaka.Algebra.RegularSmooth.SmoothAt
public import Mathlib.RingTheory.Kaehler.Basic
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportTranslation

/-!
# First-order translation derivatives on affine opens

Support for the affine trivialization of Kähler differentials. On an affine
open `W` with sections `A`, the sections of the split thickening
`X ×_k Spec (k ⊕ V)` over the preimage of `W` are `A ⊗ (k ⊕ V)`; right
translation by a first-order point `p` at the identity then has a first-order
part, a `k`-derivation `A → A ⊗ V`. It is natural in `V` and in `W`, and for
`V = k` it is the translation derivative of the corresponding tangent vector.
The universal point (the identity of the cotangent space) gives the
derivation `A → A ⊗ ω` whose Kähler lift is the linear map of the
trivialization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportAffine

open AbelianDeformInvariantDifferentialsSupportTranslation
open AbelianDeformInvariantDifferentialsSupportPoints (mulRight_tangent_preimage_eq)

universe u

section Algebra

variable {k A A' V : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
  [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]

/-- The `V`-component is natural in the ring. -/
private theorem sndPart_mapLeft (g : A →ₐ[k] A') (x : A ⊗[k] TrivSqZeroExt k V) :
    sndPart (Algebra.TensorProduct.map g (AlgHom.id k (TrivSqZeroExt k V)) x) =
      TensorProduct.map g.toLinearMap LinearMap.id (sndPart x) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, map_add]
  | tmul a h =>
    simp only [sndPart, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, LinearMap.lTensor_tmul,
      TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply]

/-- For dual numbers, the `ε`-component is multiplication by `1 ⊗ ε`. -/
private theorem lTensor_inrHom_eq (y : A ⊗[k] k) :
    LinearMap.lTensor A (TrivSqZeroExt.inrHom k k) y =
      ((1 : A) ⊗ₜ[k] TrivSqZeroExt.inr (1 : k)) *
        (TensorProduct.rid k A y ⊗ₜ[k] (1 : TrivSqZeroExt k k)) := by
  induction y using TensorProduct.inductionOn with
  | add y₁ y₂ h₁ h₂ => rw [map_add, h₁, h₂, map_add, TensorProduct.add_tmul, mul_add]
  | tmul a c =>
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, TensorProduct.smul_tmul]
    congr 1
    ext <;> simp

end Algebra

section Scheme

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (G : GoodReductionJacobian.RelativeGroupLaw k X.hom)
  (V : Type u) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]

/-- Tensor coordinates of the split thickening over affine opens (FLT port). -/
private noncomputable def coord :
    letI : ∀ W : X.left.Opens, Algebra k Γ(X.left, W) := fun W =>
      Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    letI : ∀ W' : (pullback X.hom (SquareZero.toBase k V)).Opens,
        Algebra k Γ(pullback X.hom (SquareZero.toBase k V), W') := fun W' =>
      Scheme.TwoAffineOpenCover.algebraOfHom
        (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom) W'
    ∀ (W : X.left.Opens) (_ : IsAffineOpen W),
      Γ(pullback X.hom (SquareZero.toBase k V), pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
        ≃ₐ[k] Γ(X.left, W) ⊗[k] TrivSqZeroExt k V :=
  Classical.choose (exists_algEquiv_sections_pullback_fst_preimage_tensor_of_isAffineOpen k X.hom
    (TrivSqZeroExt k V))

private theorem coord_fst (W : X.left.Opens) (hW : IsAffineOpen W) (a : Γ(X.left, W)) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    coord X V W hW (((pullback.fst X.hom (SquareZero.toBase k V)).app W).hom a) =
      a ⊗ₜ[k] (1 : TrivSqZeroExt k V) :=
  (Classical.choose_spec (exists_algEquiv_sections_pullback_fst_preimage_tensor_of_isAffineOpen k
    X.hom (TrivSqZeroExt k V))).2.1 W hW a

private theorem coord_snd (W : X.left.Opens) (hW : IsAffineOpen W) (h : TrivSqZeroExt k V) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    coord X V W hW (((pullback.snd X.hom (SquareZero.toBase k V)).appLE ⊤
          (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k V))).inv.hom h)) =
      (1 : Γ(X.left, W)) ⊗ₜ[k] h :=
  (Classical.choose_spec (exists_algEquiv_sections_pullback_fst_preimage_tensor_of_isAffineOpen k
    X.hom (TrivSqZeroExt k V))).2.2.1 W hW h

private theorem coord_restrict (W W' : X.left.Opens) (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (hle : W' ≤ W)
    (s : Γ(pullback X.hom (SquareZero.toBase k V),
      pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W'
    Algebra.TensorProduct.map (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom hle)
        (AlgHom.id k (TrivSqZeroExt k V)) (coord X V W hW s) =
      coord X V W' hW' (((pullback X.hom (SquareZero.toBase k V)).presheaf.map
        (homOfLE ((pullback.fst X.hom (SquareZero.toBase k V)).preimage_mono hle)).op).hom s) :=
  (Classical.choose_spec (exists_algEquiv_sections_pullback_fst_preimage_tensor_of_isAffineOpen k
    X.hom (TrivSqZeroExt k V))).2.2.2 W W' hW hW' hle s

/-- The first-order part of right translation by `p` on an affine open. -/
private noncomputable def transDeriv (p : TangentPoints X.hom (G.one (𝟙 _)).val V)
    (W : X.left.Opens) (hW : IsAffineOpen W) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    Derivation k Γ(X.left, W) (Γ(X.left, W) ⊗[k] V) :=
  letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
  letI := Scheme.TwoAffineOpenCover.algebraOfHom
    (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom)
    (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
  firstOrder ((coord X V W hW).toAlgHom.comp (transAlgHom X G V p W))
    (reduction_transApp X G V p W (coord X V W hW) (coord_fst X V W hW) (coord_snd X V W hW))

private theorem transDeriv_apply (p : TangentPoints X.hom (G.one (𝟙 _)).val V)
    (W : X.left.Opens) (hW : IsAffineOpen W) (a : Γ(X.left, W)) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    transDeriv X G V p W hW a = sndPart (coord X V W hW ((transApp X G V p W).hom a)) :=
  rfl

variable {V} in
/-- The first-order part is natural in the square-zero module. -/
private theorem transDeriv_map {V' : Type u} [AddCommGroup V'] [Module k V'] [Module kᵐᵒᵖ V']
    [IsCentralScalar k V'] (φ : V →ₗ[k] V') (p : TangentPoints X.hom (G.one (𝟙 _)).val V)
    (W : X.left.Opens) (hW : IsAffineOpen W) (a : Γ(X.left, W)) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    transDeriv X G V' (p.map φ) W hW a = LinearMap.lTensor Γ(X.left, W) φ (transDeriv X G V p W hW a) := by
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
  rw [transDeriv_apply, transDeriv_apply,
    eT_transApp_map X G φ p W (coord X V W hW) (coord X V' W hW) (coord_fst X V W hW)
      (coord_snd X V W hW) (coord_fst X V' W hW) (coord_snd X V' W hW), sndPart_map]

/-- The first-order part is natural in the affine open. -/
private theorem transDeriv_restrict (p : TangentPoints X.hom (G.one (𝟙 _)).val V)
    (W W' : X.left.Opens) (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (hle : W' ≤ W)
    (a : Γ(X.left, W)) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W'
    transDeriv X G V p W' hW' (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom hle a) =
      TensorProduct.map (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom hle).toLinearMap
        LinearMap.id (transDeriv X G V p W hW a) := by
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W'
  rw [transDeriv_apply, transDeriv_apply, ← sndPart_mapLeft, coord_restrict X V W W' hW hW' hle]
  exact congrArg (fun s => sndPart (coord X V W' hW' s)) (transApp_restrict X G V p hle a).symm

/-- For a tangent vector, the first-order part of translation by its
dual-number point is its translation derivative. -/
private theorem isTranslationDerivative_transDeriv
    (v : AbelianDeformPolarisation.Lie X G) (W : X.left.Opens) (hW : IsAffineOpen W) :
    AbelianDeformInvariantDifferentials.IsTranslationDerivative X G v W (fun f =>
      letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
      TensorProduct.rid k Γ(X.left, W)
        (transDeriv X G k (AbelianDeformPolarisation.tangentPoint X G v) W hW f)) := by
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
  let p := AbelianDeformPolarisation.tangentPoint X G v
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom
    (pullback.fst X.hom (SquareZero.toBase k k) ≫ X.hom)
    (pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ W)
  refine ⟨(mulRight_tangent_preimage_eq X G p W).le, fun f => ?_⟩
  apply (coord X k W hW).injective
  have hε : coord X k W hW (AbelianDeformPolarisation.epsilonSection X
      ((pullback.fst X.hom (SquareZero.toBase k k)) ⁻¹ᵁ W)) =
      (1 : Γ(X.left, W)) ⊗ₜ[k] TrivSqZeroExt.inr (1 : k) :=
    coord_snd X k W hW (TrivSqZeroExt.inr 1)
  have hx := eq_reduction_add_sndPart (coord X k W hW ((transApp X G k p W).hom f))
  rw [reduction_transApp X G k p W (coord X k W hW) (coord_fst X k W hW) (coord_snd X k W hW),
    lTensor_inrHom_eq] at hx
  refine hx.trans ?_
  rw [map_add, map_mul, coord_fst, coord_fst, hε]
  rfl

set_option maxHeartbeats 400000 in
/-- The linear-map form of the affine trivialization of Kähler differentials:
the Kähler lift of the first-order translation by the universal tangent point
(the identity of the cotangent space at the identity) is natural in the affine
open and, paired with a tangent vector, gives its translation derivative.
Bijectivity of each map is not part of this lemma. -/
private theorem exists_affine_invariant_linearMap :
    letI := AbelianDeformPolarisation.identityStalkAlgebra X G
    ∃ e : ∀ W : X.left.affineOpens,
        letI := X.hom.sectionsAlgebra W.1
        Ω[Γ(X.left, W.1)⁄k] →ₗ[Γ(X.left, W.1)] Γ(X.left, W.1) ⊗[k]
          IsLocalRing.CotangentSpace (X.left.presheaf.stalk
            (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))),
      (∀ (W W' : X.left.affineOpens) (h : W'.1 ≤ W.1) (f : Γ(X.left, W.1)),
        letI := X.hom.sectionsAlgebra W.1
        letI := X.hom.sectionsAlgebra W'.1
        e W' (KaehlerDifferential.D k _ (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f)) =
          TensorProduct.map (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h).toLinearMap
            LinearMap.id (e W (KaehlerDifferential.D k _ f))) ∧
      ∀ (v : AbelianDeformPolarisation.Lie X G) (W : X.left.affineOpens),
        AbelianDeformInvariantDifferentials.IsTranslationDerivative X G v W.1 (fun f =>
          letI := X.hom.sectionsAlgebra W.1
          TensorProduct.rid k Γ(X.left, W.1)
            (TensorProduct.map LinearMap.id v (e W (KaehlerDifferential.D k _ f)))) := by
  let _ := AbelianDeformPolarisation.identityStalkAlgebra X G
  let C := IsLocalRing.CotangentSpace (X.left.presheaf.stalk
    (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k)))
  let _ : Module kᵐᵒᵖ C := Module.compHom C (RingEquiv.toOpposite k).symm.toRingHom
  let _ : IsCentralScalar k C := ⟨fun _ _ ↦ rfl⟩
  have hspec := Classical.choose_spec
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace X.hom ((G.one (𝟙 _)).val)
      (G.one (𝟙 _)).2)
  set γ := Classical.choose
    (Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace X.hom ((G.one (𝟙 _)).val)
      (G.one (𝟙 _)).2)
  let p₀ : TangentPoints X.hom (G.one (𝟙 _)).val C := (γ C).symm LinearMap.id
  have htp : ∀ v : AbelianDeformPolarisation.Lie X G,
      AbelianDeformPolarisation.tangentPoint X G v = p₀.map v := fun v => by
    apply (γ k).injective
    rw [hspec, Equiv.apply_symm_apply, LinearMap.comp_id]
    exact Equiv.apply_symm_apply (γ k) v
  refine ⟨fun W =>
    letI := X.hom.sectionsAlgebra W.1
    (transDeriv X G C p₀ W.1 W.2).liftKaehlerDifferential,
    fun W W' h f => ?_, fun v W => ?_⟩
  · let _ := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W.1
    let _ := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W'.1
    beta_reduce
    rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
    exact transDeriv_restrict X G C p₀ W.1 W'.1 W.2 W'.2 h f
  · let _ := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W.1
    convert isTranslationDerivative_transDeriv X G v W.1 W.2 using 2 with f
    beta_reduce
    rw [Derivation.liftKaehlerDifferential_comp_D, htp v]
    exact congrArg (TensorProduct.rid k Γ(X.left, W.1)) (transDeriv_map X G v p₀ W.1 W.2 f).symm

/-- Two morphisms from an affine scheme that both land in an affine open agree
when their maps on the sections over that open agree. -/
private theorem hom_ext_of_appLE {T Y : Scheme.{u}} [IsAffine T] {f g : T ⟶ Y} {U : Y.Opens}
    (hU : IsAffineOpen U) (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U)
    (h : f.appLE U ⊤ hf = g.appLE U ⊤ hg) : f = g := by
  have h₁ := IsAffineOpen.SpecMap_appLE_fromSpec f hU (isAffineOpen_top T) hf
  have h₂ := IsAffineOpen.SpecMap_appLE_fromSpec g hU (isAffineOpen_top T) hg
  rw [IsAffineOpen.fromSpec_top, h] at h₁
  rw [IsAffineOpen.fromSpec_top] at h₂
  rw [← cancel_epi T.isoSpec.inv]
  exact h₁.symm.trans h₂

/-- Cancellation in the group of points: `x · y = x` forces `y = 1`. -/
private theorem eq_one_of_mul_eq_left {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (x y : NeronModelInfra.SchemeHomOver t X.hom) (h : G.mul t x y = x) : y = G.one t := by
  let _ : Group (NeronModelInfra.SchemeHomOver t X.hom) := G.pointGroup t
  exact mul_eq_left.1 h

set_option maxHeartbeats 400000 in
/-- The affine trivialization of Kähler differentials follows once every family
of linear maps with the translation property is bijective on each affine open:
the family is supplied by `exists_affine_invariant_linearMap`. -/
private theorem kaehlerDifferential_affine_equiv_invariant_of_bijective :
    letI := AbelianDeformPolarisation.identityStalkAlgebra X G
    (∀ e : ∀ W : X.left.affineOpens,
        letI := X.hom.sectionsAlgebra W.1
        Ω[Γ(X.left, W.1)⁄k] →ₗ[Γ(X.left, W.1)] Γ(X.left, W.1) ⊗[k]
          IsLocalRing.CotangentSpace (X.left.presheaf.stalk
            (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))),
      (∀ (v : AbelianDeformPolarisation.Lie X G) (W : X.left.affineOpens),
        AbelianDeformInvariantDifferentials.IsTranslationDerivative X G v W.1 (fun f =>
          letI := X.hom.sectionsAlgebra W.1
          TensorProduct.rid k Γ(X.left, W.1)
            (TensorProduct.map LinearMap.id v (e W (KaehlerDifferential.D k _ f))))) →
      ∀ W, Function.Bijective (e W)) →
    ∃ e : ∀ W : X.left.affineOpens,
        letI := X.hom.sectionsAlgebra W.1
        Ω[Γ(X.left, W.1)⁄k] ≃ₗ[Γ(X.left, W.1)] Γ(X.left, W.1) ⊗[k]
          IsLocalRing.CotangentSpace (X.left.presheaf.stalk
            (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))),
      (∀ (W W' : X.left.affineOpens) (h : W'.1 ≤ W.1) (f : Γ(X.left, W.1)),
        letI := X.hom.sectionsAlgebra W.1
        letI := X.hom.sectionsAlgebra W'.1
        e W' (KaehlerDifferential.D k _ (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f)) =
          TensorProduct.map (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h).toLinearMap
            LinearMap.id (e W (KaehlerDifferential.D k _ f))) ∧
      ∀ (v : AbelianDeformPolarisation.Lie X G) (W : X.left.affineOpens),
        AbelianDeformInvariantDifferentials.IsTranslationDerivative X G v W.1 (fun f =>
          letI := X.hom.sectionsAlgebra W.1
          TensorProduct.rid k Γ(X.left, W.1)
            (TensorProduct.map LinearMap.id v (e W (KaehlerDifferential.D k _ f)))) := by
  intro hbij
  obtain ⟨e, h₁, h₂⟩ := exists_affine_invariant_linearMap X G
  exact ⟨fun W => LinearEquiv.ofBijective (e W) (hbij e h₂ W), h₁, h₂⟩

end Scheme

section Uniqueness

open GoodReductionJacobian

/-- On an affine open, a first-order translation derivative is unique: the
sections of the split thickening over the preimage of an affine open are
`Γ(W) ⊗ (k ⊕ k)`, where multiplication by the dual-number generator is
injective on the pulled-back sections. This is what lets the translation
clause pin down `θ⁻¹` in the translation-coordinate form.
Source: Hartshorne, *Deformation Theory* (GTM 257, Springer 2010), Lemma 4.5
(checked against source); the affine-section tensor form of the FLT port
(FLT port at 6e837e75,
`exists_algEquiv_sections_pullback_fst_preimage_tensor_of_isAffineOpen`). -/
theorem isTranslationDerivative_unique {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (v : AbelianDeformPolarisation.Lie X G) (W : X.left.affineOpens)
    (δ₁ δ₂ : Γ(X.left, W.1) → Γ(X.left, W.1))
    (h₁ : AbelianDeformInvariantDifferentials.IsTranslationDerivative X G v W.1 δ₁)
    (h₂ : AbelianDeformInvariantDifferentials.IsTranslationDerivative X G v W.1 δ₂) :
    δ₁ = δ₂ := by
  obtain ⟨hW₁, hf₁⟩ := h₁
  obtain ⟨hW₂, hf₂⟩ := h₂
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W.1
  have H2 := exists_algEquiv_sections_pullback_fst_preimage_tensor_of_isAffineOpen k X.hom
    (TrivSqZeroExt k k)
  rw [show Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))) =
    SquareZero.toBase k k from rfl] at H2
  obtain ⟨eT, -, hfst, hsnd, -⟩ := H2
  have key : ∀ g : Γ(X.left, W.1),
      eT W.1 W.2 (AbelianDeformPolarisation.epsilonSection X
          ((pullback.fst X.hom (SquareZero.toBase k k)) ⁻¹ᵁ W.1) *
        ((pullback.fst X.hom (SquareZero.toBase k k)).app W.1).hom g) =
        g ⊗ₜ[k] TrivSqZeroExt.inr 1 := by
    intro g
    have h1 : eT W.1 W.2 (((pullback.fst X.hom (SquareZero.toBase k k)).app W.1).hom g) =
        g ⊗ₜ[k] (1 : TrivSqZeroExt k k) := hfst W.1 W.2 g
    have h2 : eT W.1 W.2 (AbelianDeformPolarisation.epsilonSection X
        ((pullback.fst X.hom (SquareZero.toBase k k)) ⁻¹ᵁ W.1)) =
        (1 : Γ(X.left, W.1)) ⊗ₜ[k] TrivSqZeroExt.inr (1 : k) := hsnd W.1 W.2 (TrivSqZeroExt.inr 1)
    rw [map_mul, h1, h2, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  funext f
  have h3 := congrArg (eT W.1 W.2) (add_left_cancel ((hf₁ f).symm.trans (hf₂ f)))
  rw [key, key] at h3
  have h4 := congrArg (fun x => (TensorProduct.rid k Γ(X.left, W.1))
    (LinearMap.lTensor Γ(X.left, W.1) (TrivSqZeroExt.sndHom k k) x)) h3
  simpa only [LinearMap.lTensor_tmul, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_inr,
    TensorProduct.rid_tmul, one_smul] using h4

end Uniqueness

#print axioms exists_affine_invariant_linearMap
#print axioms kaehlerDifferential_affine_equiv_invariant_of_bijective
#print axioms isTranslationDerivative_transDeriv
#print axioms isTranslationDerivative_unique

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportAffine

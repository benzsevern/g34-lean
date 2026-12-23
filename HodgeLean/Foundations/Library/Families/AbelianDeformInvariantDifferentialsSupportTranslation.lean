module

public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportPoints
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# First-order parts of ring maps into `A ⊗ (k ⊕ V)`

Support for the affine trivialization of Kähler differentials: a `k`-algebra
map `T : A → A ⊗ (k ⊕ V)` whose reduction is the identity has a first-order
part `A → A ⊗ V`, which is a `k`-derivation, and the first-order part is
natural in `V`.
-/

@[expose] public section

open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportTranslation

universe u

section Algebra

variable {k A V W : Type u} [Field k] [CommRing A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]
  [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W]

/-- The reduction `A ⊗ (k ⊕ V) → A`. -/
private noncomputable def reduction : A ⊗[k] TrivSqZeroExt k V →ₐ[k] A :=
  (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) (TrivSqZeroExt.fstHom k k V))

private theorem reduction_tmul (a : A) (h : TrivSqZeroExt k V) :
    reduction (a ⊗ₜ[k] h) = h.fst • a := by
  simp [reduction]

/-- The `V`-component `A ⊗ (k ⊕ V) → A ⊗ V`. -/
private noncomputable abbrev sndPart : A ⊗[k] TrivSqZeroExt k V →ₗ[k] A ⊗[k] V :=
  LinearMap.lTensor A (TrivSqZeroExt.sndHom k V)

private theorem sndPart_mul (x y : A ⊗[k] TrivSqZeroExt k V) :
    sndPart (x * y) = reduction x • sndPart y + reduction y • sndPart x := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂, add_smul, smul_add]; abel
  | tmul a h =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, smul_add, add_smul]; abel
    | tmul b h' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, reduction_tmul, reduction_tmul]
      simp only [sndPart, LinearMap.lTensor_tmul, TrivSqZeroExt.sndHom_apply,
        TrivSqZeroExt.snd_mul, op_smul_eq_smul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', smul_eq_mul, smul_mul_assoc, mul_comm b a]

/-- The first-order part of a ring map whose reduction is the identity is a
`k`-derivation. -/
private noncomputable def firstOrder (T : A →ₐ[k] A ⊗[k] TrivSqZeroExt k V)
    (hT : ∀ a, reduction (T a) = a) : Derivation k A (A ⊗[k] V) :=
  Derivation.mk' (sndPart ∘ₗ T.toLinearMap) fun a b => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      sndPart_mul, hT]

private theorem firstOrder_apply (T : A →ₐ[k] A ⊗[k] TrivSqZeroExt k V)
    (hT : ∀ a, reduction (T a) = a) (a : A) :
    firstOrder T hT a = sndPart (T a) := rfl

/-- A map into `A ⊗ (k ⊕ V)` is its reduction plus its `V`-component. -/
private theorem eq_reduction_add_sndPart (x : A ⊗[k] TrivSqZeroExt k V) :
    x = reduction x ⊗ₜ[k] 1 + LinearMap.lTensor A (TrivSqZeroExt.inrHom k V) (sndPart x) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, TensorProduct.add_tmul]
    calc x₁ + x₂ = _ + _ := congrArg₂ (· + ·) h₁ h₂
      _ = _ := by abel
  | tmul a h =>
    rw [reduction_tmul]
    simp only [sndPart, LinearMap.lTensor_tmul, TrivSqZeroExt.sndHom_apply,
      TrivSqZeroExt.inrHom_apply, TensorProduct.smul_tmul, ← TensorProduct.tmul_add]
    congr 1
    ext <;> simp

/-- The first-order part is natural in the square-zero module. -/
private theorem sndPart_map (φ : V →ₗ[k] W) (x : A ⊗[k] TrivSqZeroExt k V) :
    sndPart (Algebra.TensorProduct.map (AlgHom.id k A) (TrivSqZeroExt.map φ) x) =
      LinearMap.lTensor A φ (sndPart x) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, map_add]
  | tmul a h =>
    simp only [sndPart, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      LinearMap.lTensor_tmul, TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_map]

private theorem reduction_map (φ : V →ₗ[k] W) (x : A ⊗[k] TrivSqZeroExt k V) :
    reduction (Algebra.TensorProduct.map (AlgHom.id k A) (TrivSqZeroExt.map φ) x) =
      reduction x := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | tmul a h =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, reduction_tmul,
      TrivSqZeroExt.fst_map]

end Algebra

section Scheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AbelianDeformInvariantDifferentialsSupportPoints (mulRight_tangent_preimage_eq)

/-- Equal morphisms have equal `appLE` maps. -/
private theorem appLE_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens)
    (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst h; rfl

private theorem id_appLE_self {X : Scheme.{u}} (U : X.Opens) (e : U ≤ (𝟙 X) ⁻¹ᵁ U) :
    (𝟙 X : X ⟶ X).appLE U U e = 𝟙 _ :=
  (Scheme.Hom.app_eq_appLE (𝟙 X)).symm.trans (Scheme.Hom.id_app U)

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (G : GoodReductionJacobian.RelativeGroupLaw k X.hom)
  (V : Type u) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V]

/-- The zero section of the split thickening `X ×_k Spec (k ⊕ V)`. -/
private noncomputable abbrev zeroSec : X.left ⟶ pullback X.hom (SquareZero.toBase k V) :=
  SquareZero.zeroSection V X.hom (pullback.fst X.hom _) (pullback.snd X.hom _)
    (IsPullback.of_hasPullback X.hom _)

private theorem zeroSec_fst :
    zeroSec X V ≫ pullback.fst X.hom (SquareZero.toBase k V) = 𝟙 _ :=
  SquareZero.zeroSection_fst V X.hom _ _ _

private theorem zeroSec_snd :
    zeroSec X V ≫ pullback.snd X.hom (SquareZero.toBase k V) =
      X.hom ≫ SquareZero.basePoint k V :=
  SquareZero.zeroSection_snd V X.hom _ _ _

private theorem le_zeroSec_preimage (W : X.left.Opens) :
    W ≤ zeroSec X V ⁻¹ᵁ (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) :=
  (congrArg (fun f : X.left ⟶ X.left => f ⁻¹ᵁ W) (zeroSec_fst X V)).symm.le

/-- Right translation by a first-order point restricts to the identity along
the zero section. -/
private theorem zeroSec_mulRight (p : TangentPoints X.hom (G.one (𝟙 _)).val V) :
    zeroSec X V ≫ G.mulRight (SquareZero.toBase k V) ⟨p.val, p.property.1⟩ = 𝟙 _ := by
  let t := SquareZero.toBase k V
  let q₂ := pullback.snd X.hom t
  let s := zeroSec X V
  have hs₂ : s ≫ q₂ = X.hom ≫ SquareZero.basePoint k V := zeroSec_snd X V
  have hover : s ≫ (q₂ ≫ t) = X.hom := by
    rw [← Category.assoc, hs₂, Category.assoc]
    change X.hom ≫ SquareZero.basePoint k V ≫ SquareZero.toBase k V = X.hom
    rw [SquareZero.basePoint_toBase, Category.comp_id]
  let x : NeronModelInfra.SchemeHomOver t X.hom := ⟨p.val, p.property.1⟩
  have hsecond : GoodReductionJacobian.schemeHomOverComp s hover (G.sndPoint t x) =
      G.one X.hom := by
    rw [← G.one_natural (𝟙 _) X.hom X.hom (Category.comp_id _)]
    apply Subtype.ext
    change s ≫ q₂ ≫ p.val = X.hom ≫ (G.one (𝟙 _)).val
    rw [← Category.assoc, hs₂, Category.assoc, p.property.2]
  have h := G.mul_natural (q₂ ≫ t) X.hom s hover (G.fstPoint t) (G.sndPoint t x)
  rw [hsecond, G.mul_one] at h
  exact (congrArg Subtype.val h).trans (zeroSec_fst X V)

/-- Right translation lies over the base like the first projection. -/
private theorem mulRight_hom (p : TangentPoints X.hom (G.one (𝟙 _)).val V) :
    G.mulRight (SquareZero.toBase k V) ⟨p.val, p.property.1⟩ ≫ X.hom =
      pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom :=
  (G.mul (pullback.snd X.hom _ ≫ SquareZero.toBase k V) (G.fstPoint _)
    (G.sndPoint _ ⟨p.val, p.property.1⟩)).2.trans pullback.condition.symm

/-- Right translation by a first-order point on the sections over an open. -/
private noncomputable abbrev transApp (p : TangentPoints X.hom (G.one (𝟙 _)).val V)
    (W : X.left.Opens) :
    Γ(X.left, W) ⟶ Γ(pullback X.hom (SquareZero.toBase k V),
      pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) :=
  (G.mulRight (SquareZero.toBase k V) ⟨p.val, p.property.1⟩).appLE W _
    (mulRight_tangent_preimage_eq X G p W).le

/-- Translation followed by restriction along the zero section is the
identity. -/
private theorem zeroSec_appLE_transApp (p : TangentPoints X.hom (G.one (𝟙 _)).val V)
    (W : X.left.Opens) (a : Γ(X.left, W)) :
    ((zeroSec X V).appLE _ W (le_zeroSec_preimage X V W)).hom ((transApp X G V p W).hom a) =
      a := by
  have h := Scheme.Hom.appLE_comp_appLE (zeroSec X V)
    (G.mulRight (SquareZero.toBase k V) ⟨p.val, p.property.1⟩) W _ W
    (mulRight_tangent_preimage_eq X G p W).le (le_zeroSec_preimage X V W)
  rw [appLE_eq_of_eq (zeroSec_mulRight X G V p) W W _ le_rfl] at h
  exact congrArg (fun f => f.hom a) (h.trans (id_appLE_self W _))

/-- The first projection followed by restriction along the zero section is the
identity. -/
private theorem zeroSec_appLE_fst (W : X.left.Opens) (a : Γ(X.left, W)) :
    ((zeroSec X V).appLE _ W (le_zeroSec_preimage X V W)).hom
      (((pullback.fst X.hom (SquareZero.toBase k V)).app W).hom a) = a := by
  have h := Scheme.Hom.appLE_comp_appLE (zeroSec X V)
    (pullback.fst X.hom (SquareZero.toBase k V)) W _ W le_rfl (le_zeroSec_preimage X V W)
  rw [appLE_eq_of_eq (zeroSec_fst X V) W W _ le_rfl] at h
  rw [Scheme.Hom.app_eq_appLE]
  exact congrArg (fun f => f.hom a) (h.trans (id_appLE_self W _))

/-- Translation is linear over the base field. -/
private theorem transApp_algebraMap (p : TangentPoints X.hom (G.one (𝟙 _)).val V)
    (W : X.left.Opens) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    letI := Scheme.TwoAffineOpenCover.algebraOfHom
      (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom)
      (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
    ∀ c : k, (transApp X G V p W).hom (algebraMap k Γ(X.left, W) c) = algebraMap k _ c := by
  intro c
  have h := Scheme.Hom.appLE_comp_appLE
    (G.mulRight (SquareZero.toBase k V) ⟨p.val, p.property.1⟩) X.hom ⊤ W _ le_top
    (mulRight_tangent_preimage_eq X G p W).le
  rw [appLE_eq_of_eq (mulRight_hom X G V p) ⊤
    (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) _ le_top] at h
  exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)) h

/-- Translation as a map of `k`-algebras. -/
private noncomputable def transAlgHom (p : TangentPoints X.hom (G.one (𝟙 _)).val V)
    (W : X.left.Opens) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    letI := Scheme.TwoAffineOpenCover.algebraOfHom
      (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom)
      (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
    Γ(X.left, W) →ₐ[k] Γ(pullback X.hom (SquareZero.toBase k V),
      pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) :=
  letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
  letI := Scheme.TwoAffineOpenCover.algebraOfHom
    (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom)
    (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
  { (transApp X G V p W).hom with commutes' := transApp_algebraMap X G V p W }

/-- Under a tensor coordinate system of the thickening over `W`, restriction
along the zero section is the reduction `A ⊗ (k ⊕ V) → A`. -/
private theorem zeroSec_appLE_symm (W : X.left.Opens) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    letI := Scheme.TwoAffineOpenCover.algebraOfHom
      (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom)
      (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
    ∀ (eT : Γ(pullback X.hom (SquareZero.toBase k V),
        pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) ≃ₐ[k]
          Γ(X.left, W) ⊗[k] TrivSqZeroExt k V),
      (∀ a, eT (((pullback.fst X.hom (SquareZero.toBase k V)).app W).hom a) =
        a ⊗ₜ[k] (1 : TrivSqZeroExt k V)) →
      (∀ h : TrivSqZeroExt k V,
        eT (((pullback.snd X.hom (SquareZero.toBase k V)).appLE ⊤
          (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k V))).inv.hom h)) =
          (1 : Γ(X.left, W)) ⊗ₜ[k] h) →
      ∀ x, ((zeroSec X V).appLE _ W (le_zeroSec_preimage X V W)).hom (eT.symm x) =
        reduction x := by
  intro eT hfst hsnd x
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom
    (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom)
    (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
  let σ := ((zeroSec X V).appLE _ W (le_zeroSec_preimage X V W)).hom
  have h₁ : ∀ a : Γ(X.left, W), σ (eT.symm (a ⊗ₜ[k] 1)) = a := fun a => by
    rw [← hfst a, AlgEquiv.symm_apply_apply]
    exact zeroSec_appLE_fst X V W a
  have h₂ : ∀ h : TrivSqZeroExt k V, σ (eT.symm (1 ⊗ₜ[k] h)) =
      algebraMap k Γ(X.left, W) h.fst := fun h => by
    rw [← hsnd h, AlgEquiv.symm_apply_apply]
    have hc := Scheme.Hom.appLE_comp_appLE (zeroSec X V)
      (pullback.snd X.hom (SquareZero.toBase k V)) ⊤ _ W le_top (le_zeroSec_preimage X V W)
    rw [appLE_eq_of_eq (zeroSec_snd X V) ⊤ W _ le_top] at hc
    replace hc := hc.trans (Scheme.Hom.comp_appLE X.hom (SquareZero.basePoint k V) ⊤ W _)
    have hb := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k V).toRingHom)
    have := congrArg (fun f => f.hom ((Scheme.ΓSpecIso (CommRingCat.of
      (TrivSqZeroExt k V))).inv.hom h)) hc
    refine this.trans ?_
    have hb' : (SquareZero.basePoint k V).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k V))).inv.hom h) =
          (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom h.fst :=
      (congrArg (fun f => f.hom h) hb).symm
    exact congrArg (X.hom.appLE _ W _).hom hb'
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul a h =>
    have hm : a ⊗ₜ[k] h = (a ⊗ₜ[k] (1 : TrivSqZeroExt k V)) * ((1 : Γ(X.left, W)) ⊗ₜ[k] h) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hm, map_mul, map_mul, h₁, h₂, map_mul, reduction_tmul, reduction_tmul]
    simp [Algebra.smul_def]

variable {V} in
/-- The map of split thickenings induced by a linear map `V → V'`. -/
private noncomputable abbrev thickMap {V' : Type u} [AddCommGroup V'] [Module k V']
    [Module kᵐᵒᵖ V'] [IsCentralScalar k V'] (φ : V →ₗ[k] V') :
    pullback X.hom (SquareZero.toBase k V') ⟶ pullback X.hom (SquareZero.toBase k V) :=
  pullback.map X.hom (SquareZero.toBase k V') X.hom (SquareZero.toBase k V) (𝟙 _)
    (SquareZero.specMap k φ) (𝟙 _) (by simp) (by simp)

variable {V} in
/-- Translation by the pushed-forward point is translation by the point after
the induced map of thickenings. -/
private theorem mulRight_map {V' : Type u} [AddCommGroup V'] [Module k V'] [Module kᵐᵒᵖ V']
    [IsCentralScalar k V'] (φ : V →ₗ[k] V') (p : TangentPoints X.hom (G.one (𝟙 _)).val V) :
    G.mulRight (SquareZero.toBase k V') ⟨(p.map φ).val, (p.map φ).property.1⟩ =
      thickMap X φ ≫ G.mulRight (SquareZero.toBase k V) ⟨p.val, p.property.1⟩ := by
  have hψ : thickMap X φ ≫ (pullback.snd X.hom (SquareZero.toBase k V) ≫ SquareZero.toBase k V) =
      pullback.snd X.hom (SquareZero.toBase k V') ≫ SquareZero.toBase k V' := by
    simp [thickMap, pullback.map]
  have h := G.mul_natural _ _ (thickMap X φ) hψ (G.fstPoint _) (G.sndPoint _ ⟨p.val, p.property.1⟩)
  have h1 : GoodReductionJacobian.schemeHomOverComp (thickMap X φ) hψ
      (G.fstPoint (SquareZero.toBase k V)) = G.fstPoint (SquareZero.toBase k V') :=
    Subtype.ext (by simp [thickMap, pullback.map])
  have h2 : GoodReductionJacobian.schemeHomOverComp (thickMap X φ) hψ
      (G.sndPoint (SquareZero.toBase k V) ⟨p.val, p.property.1⟩) =
        G.sndPoint (SquareZero.toBase k V') ⟨(p.map φ).val, (p.map φ).property.1⟩ :=
    Subtype.ext (by simp [thickMap, pullback.map])
  rw [h1, h2] at h
  exact (congrArg Subtype.val h).symm

variable {V} in
private theorem thickMap_fst {V' : Type u} [AddCommGroup V'] [Module k V'] [Module kᵐᵒᵖ V']
    [IsCentralScalar k V'] (φ : V →ₗ[k] V') :
    thickMap X φ ≫ pullback.fst X.hom (SquareZero.toBase k V) =
      pullback.fst X.hom (SquareZero.toBase k V') := by
  simp [thickMap, pullback.map]

variable {V} in
private theorem thickMap_snd {V' : Type u} [AddCommGroup V'] [Module k V'] [Module kᵐᵒᵖ V']
    [IsCentralScalar k V'] (φ : V →ₗ[k] V') :
    thickMap X φ ≫ pullback.snd X.hom (SquareZero.toBase k V) =
      pullback.snd X.hom (SquareZero.toBase k V') ≫ SquareZero.specMap k φ := by
  simp [thickMap, pullback.map]

variable {V} in
private theorem le_thickMap_preimage {V' : Type u} [AddCommGroup V'] [Module k V']
    [Module kᵐᵒᵖ V'] [IsCentralScalar k V'] (φ : V →ₗ[k] V') (W : X.left.Opens) :
    pullback.fst X.hom (SquareZero.toBase k V') ⁻¹ᵁ W ≤
      thickMap X φ ⁻¹ᵁ (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) :=
  (congrArg (fun f => f ⁻¹ᵁ W) (thickMap_fst X φ)).symm.le

variable {V} in
/-- Under tensor coordinates, the map of thickenings induced by `φ` is
`id ⊗ (k ⊕ φ)`. -/
private theorem thickMap_appLE_symm {V' : Type u} [AddCommGroup V'] [Module k V']
    [Module kᵐᵒᵖ V'] [IsCentralScalar k V'] (φ : V →ₗ[k] V') (W : X.left.Opens) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    letI := Scheme.TwoAffineOpenCover.algebraOfHom
      (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom)
      (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
    letI := Scheme.TwoAffineOpenCover.algebraOfHom
      (pullback.fst X.hom (SquareZero.toBase k V') ≫ X.hom)
      (pullback.fst X.hom (SquareZero.toBase k V') ⁻¹ᵁ W)
    ∀ (eT : Γ(pullback X.hom (SquareZero.toBase k V),
        pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) ≃ₐ[k]
          Γ(X.left, W) ⊗[k] TrivSqZeroExt k V)
      (eT' : Γ(pullback X.hom (SquareZero.toBase k V'),
        pullback.fst X.hom (SquareZero.toBase k V') ⁻¹ᵁ W) ≃ₐ[k]
          Γ(X.left, W) ⊗[k] TrivSqZeroExt k V'),
      (∀ a, eT (((pullback.fst X.hom (SquareZero.toBase k V)).app W).hom a) =
        a ⊗ₜ[k] (1 : TrivSqZeroExt k V)) →
      (∀ h : TrivSqZeroExt k V,
        eT (((pullback.snd X.hom (SquareZero.toBase k V)).appLE ⊤
          (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k V))).inv.hom h)) =
          (1 : Γ(X.left, W)) ⊗ₜ[k] h) →
      (∀ a, eT' (((pullback.fst X.hom (SquareZero.toBase k V')).app W).hom a) =
        a ⊗ₜ[k] (1 : TrivSqZeroExt k V')) →
      (∀ h : TrivSqZeroExt k V',
        eT' (((pullback.snd X.hom (SquareZero.toBase k V')).appLE ⊤
          (pullback.fst X.hom (SquareZero.toBase k V') ⁻¹ᵁ W) le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k V'))).inv.hom h)) =
          (1 : Γ(X.left, W)) ⊗ₜ[k] h) →
      ∀ x, eT' (((thickMap X φ).appLE _ _ (le_thickMap_preimage X φ W)).hom (eT.symm x)) =
        Algebra.TensorProduct.map (AlgHom.id k Γ(X.left, W)) (TrivSqZeroExt.map φ) x := by
  intro eT eT' hfst hsnd hfst' hsnd' x
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom
    (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom)
    (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom
    (pullback.fst X.hom (SquareZero.toBase k V') ≫ X.hom)
    (pullback.fst X.hom (SquareZero.toBase k V') ⁻¹ᵁ W)
  let ρ := ((thickMap X φ).appLE _ _ (le_thickMap_preimage X φ W)).hom
  have h₁ : ∀ a : Γ(X.left, W), eT' (ρ (eT.symm (a ⊗ₜ[k] 1))) = a ⊗ₜ[k] 1 := fun a => by
    rw [← hfst a, AlgEquiv.symm_apply_apply, ← hfst' a]
    congr 1
    have hc := Scheme.Hom.appLE_comp_appLE (thickMap X φ)
      (pullback.fst X.hom (SquareZero.toBase k V)) W _ _ le_rfl (le_thickMap_preimage X φ W)
    rw [appLE_eq_of_eq (thickMap_fst X φ) W _ _ le_rfl] at hc
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE]
    exact congrArg (fun f => f.hom a) hc
  have h₂ : ∀ h : TrivSqZeroExt k V, eT' (ρ (eT.symm (1 ⊗ₜ[k] h))) =
      1 ⊗ₜ[k] TrivSqZeroExt.map φ h := fun h => by
    rw [← hsnd h, AlgEquiv.symm_apply_apply, ← hsnd' (TrivSqZeroExt.map φ h)]
    congr 1
    have hc := Scheme.Hom.appLE_comp_appLE (thickMap X φ)
      (pullback.snd X.hom (SquareZero.toBase k V)) ⊤ _ _ le_top (le_thickMap_preimage X φ W)
    rw [appLE_eq_of_eq (thickMap_snd X φ) ⊤ _ _ le_top] at hc
    replace hc := hc.trans (Scheme.Hom.comp_appLE (pullback.snd X.hom (SquareZero.toBase k V'))
      (SquareZero.specMap k φ) ⊤ _ _)
    have hb := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (TrivSqZeroExt.map φ).toRingHom)
    have hb' : (SquareZero.specMap k φ).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k V))).inv.hom h) =
          (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k V'))).inv.hom
            (TrivSqZeroExt.map φ h) :=
      (congrArg (fun f => f.hom h) hb).symm
    refine (congrArg (fun f => f.hom ((Scheme.ΓSpecIso (CommRingCat.of
      (TrivSqZeroExt k V))).inv.hom h)) hc).trans ?_
    exact congrArg ((pullback.snd X.hom (SquareZero.toBase k V')).appLE _ _ _).hom hb'
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
  | tmul a h =>
    have hm : a ⊗ₜ[k] h = (a ⊗ₜ[k] (1 : TrivSqZeroExt k V)) * ((1 : Γ(X.left, W)) ⊗ₜ[k] h) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hm, map_mul, map_mul, map_mul, h₁, h₂, map_mul]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

/-- In tensor coordinates, translation by a first-order point reduces to the
identity. -/
private theorem reduction_transApp (p : TangentPoints X.hom (G.one (𝟙 _)).val V)
    (W : X.left.Opens) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    letI := Scheme.TwoAffineOpenCover.algebraOfHom
      (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom)
      (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
    ∀ (eT : Γ(pullback X.hom (SquareZero.toBase k V),
        pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) ≃ₐ[k]
          Γ(X.left, W) ⊗[k] TrivSqZeroExt k V),
      (∀ a, eT (((pullback.fst X.hom (SquareZero.toBase k V)).app W).hom a) =
        a ⊗ₜ[k] (1 : TrivSqZeroExt k V)) →
      (∀ h : TrivSqZeroExt k V,
        eT (((pullback.snd X.hom (SquareZero.toBase k V)).appLE ⊤
          (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k V))).inv.hom h)) =
          (1 : Γ(X.left, W)) ⊗ₜ[k] h) →
      ∀ a, reduction (eT ((transApp X G V p W).hom a)) = a := by
  intro eT hfst hsnd a
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom
    (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom)
    (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
  rw [← zeroSec_appLE_symm X V W eT hfst hsnd, AlgEquiv.symm_apply_apply]
  exact zeroSec_appLE_transApp X G V p W a

variable {V} in
/-- Translation by the pushed-forward point is translation by the point
followed by the induced map of thickenings, on sections. -/
private theorem transApp_map {V' : Type u} [AddCommGroup V'] [Module k V'] [Module kᵐᵒᵖ V']
    [IsCentralScalar k V'] (φ : V →ₗ[k] V') (p : TangentPoints X.hom (G.one (𝟙 _)).val V)
    (W : X.left.Opens) (a : Γ(X.left, W)) :
    ((thickMap X φ).appLE _ _ (le_thickMap_preimage X φ W)).hom ((transApp X G V p W).hom a) =
      (transApp X G V' (p.map φ) W).hom a := by
  have hc := Scheme.Hom.appLE_comp_appLE (thickMap X φ)
    (G.mulRight (SquareZero.toBase k V) ⟨p.val, p.property.1⟩) W _ _
    (mulRight_tangent_preimage_eq X G p W).le (le_thickMap_preimage X φ W)
  exact congrArg (fun f => f.hom a) (hc.trans (appLE_eq_of_eq (mulRight_map X G φ p).symm W _ _
    (mulRight_tangent_preimage_eq X G (p.map φ) W).le))

variable {V} in
/-- In tensor coordinates, translation by the pushed-forward point is
`id ⊗ (k ⊕ φ)` after translation by the point. -/
private theorem eT_transApp_map {V' : Type u} [AddCommGroup V'] [Module k V']
    [Module kᵐᵒᵖ V'] [IsCentralScalar k V'] (φ : V →ₗ[k] V')
    (p : TangentPoints X.hom (G.one (𝟙 _)).val V) (W : X.left.Opens) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    letI := Scheme.TwoAffineOpenCover.algebraOfHom
      (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom)
      (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
    letI := Scheme.TwoAffineOpenCover.algebraOfHom
      (pullback.fst X.hom (SquareZero.toBase k V') ≫ X.hom)
      (pullback.fst X.hom (SquareZero.toBase k V') ⁻¹ᵁ W)
    ∀ (eT : Γ(pullback X.hom (SquareZero.toBase k V),
        pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) ≃ₐ[k]
          Γ(X.left, W) ⊗[k] TrivSqZeroExt k V)
      (eT' : Γ(pullback X.hom (SquareZero.toBase k V'),
        pullback.fst X.hom (SquareZero.toBase k V') ⁻¹ᵁ W) ≃ₐ[k]
          Γ(X.left, W) ⊗[k] TrivSqZeroExt k V'),
      (∀ a, eT (((pullback.fst X.hom (SquareZero.toBase k V)).app W).hom a) =
        a ⊗ₜ[k] (1 : TrivSqZeroExt k V)) →
      (∀ h : TrivSqZeroExt k V,
        eT (((pullback.snd X.hom (SquareZero.toBase k V)).appLE ⊤
          (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k V))).inv.hom h)) =
          (1 : Γ(X.left, W)) ⊗ₜ[k] h) →
      (∀ a, eT' (((pullback.fst X.hom (SquareZero.toBase k V')).app W).hom a) =
        a ⊗ₜ[k] (1 : TrivSqZeroExt k V')) →
      (∀ h : TrivSqZeroExt k V',
        eT' (((pullback.snd X.hom (SquareZero.toBase k V')).appLE ⊤
          (pullback.fst X.hom (SquareZero.toBase k V') ⁻¹ᵁ W) le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k V'))).inv.hom h)) =
          (1 : Γ(X.left, W)) ⊗ₜ[k] h) →
      ∀ a, eT' ((transApp X G V' (p.map φ) W).hom a) =
        Algebra.TensorProduct.map (AlgHom.id k Γ(X.left, W)) (TrivSqZeroExt.map φ)
          (eT ((transApp X G V p W).hom a)) := by
  intro eT eT' hfst hsnd hfst' hsnd' a
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom
    (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom)
    (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom
    (pullback.fst X.hom (SquareZero.toBase k V') ≫ X.hom)
    (pullback.fst X.hom (SquareZero.toBase k V') ⁻¹ᵁ W)
  rw [← thickMap_appLE_symm X φ W eT eT' hfst hsnd hfst' hsnd', AlgEquiv.symm_apply_apply,
    transApp_map]

/-- Translation commutes with restriction to a smaller open. -/
private theorem transApp_restrict (p : TangentPoints X.hom (G.one (𝟙 _)).val V)
    {W W' : X.left.Opens} (h : W' ≤ W) (a : Γ(X.left, W)) :
    ((pullback X.hom (SquareZero.toBase k V)).presheaf.map
      (homOfLE ((pullback.fst X.hom (SquareZero.toBase k V)).preimage_mono h)).op).hom
        ((transApp X G V p W).hom a) =
      (transApp X G V p W').hom ((X.left.presheaf.map (homOfLE h).op).hom a) := by
  have h₁ := Scheme.Hom.appLE_map (G.mulRight (SquareZero.toBase k V) ⟨p.val, p.property.1⟩)
    (mulRight_tangent_preimage_eq X G p W).le
    (homOfLE ((pullback.fst X.hom (SquareZero.toBase k V)).preimage_mono h)).op
  have h₂ := Scheme.Hom.map_appLE (G.mulRight (SquareZero.toBase k V) ⟨p.val, p.property.1⟩)
    (mulRight_tangent_preimage_eq X G p W').le (homOfLE h).op
  exact (congrArg (fun f => f.hom a) h₁).trans (congrArg (fun f => f.hom a) h₂).symm

/-- Under tensor coordinates, the morphism into the split thickening given by
a point `x` of `X` and a point `σ` of `Spec (k ⊕ V)` acts on sections by
`a ⊗ h ↦ x^*(a) · σ^*(h)`. -/
private theorem lift_appLE_symm {T : Scheme.{u}} (x : T ⟶ X.left)
    (σ : T ⟶ Spec (CommRingCat.of (TrivSqZeroExt k V)))
    (hxσ : x ≫ X.hom = σ ≫ SquareZero.toBase k V) (W : X.left.Opens) (U : T.Opens)
    (hU : U ≤ x ⁻¹ᵁ W) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    letI := Scheme.TwoAffineOpenCover.algebraOfHom
      (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom)
      (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
    ∀ (eT : Γ(pullback X.hom (SquareZero.toBase k V),
        pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) ≃ₐ[k]
          Γ(X.left, W) ⊗[k] TrivSqZeroExt k V),
      (∀ a, eT (((pullback.fst X.hom (SquareZero.toBase k V)).app W).hom a) =
        a ⊗ₜ[k] (1 : TrivSqZeroExt k V)) →
      (∀ h : TrivSqZeroExt k V,
        eT (((pullback.snd X.hom (SquareZero.toBase k V)).appLE ⊤
          (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k V))).inv.hom h)) =
          (1 : Γ(X.left, W)) ⊗ₜ[k] h) →
      ∀ (a : Γ(X.left, W)) (h : TrivSqZeroExt k V),
        ((pullback.lift x σ hxσ).appLE (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) U
          (hU.trans
            (congrArg (fun f => f ⁻¹ᵁ W) (pullback.lift_fst x σ hxσ)).symm.le)).hom
          (eT.symm (a ⊗ₜ[k] h)) =
        (x.appLE W U hU).hom a *
          (σ.appLE ⊤ U le_top).hom
            ((Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt k V))).inv.hom h) := by
  intro eT hfst hsnd a h
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
  let _ := Scheme.TwoAffineOpenCover.algebraOfHom
    (pullback.fst X.hom (SquareZero.toBase k V) ≫ X.hom)
    (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W)
  have hle : U ≤ pullback.lift x σ hxσ ⁻¹ᵁ (pullback.fst X.hom (SquareZero.toBase k V) ⁻¹ᵁ W) :=
    hU.trans (congrArg (fun f => f ⁻¹ᵁ W) (pullback.lift_fst x σ hxσ)).symm.le
  have hm : a ⊗ₜ[k] h = (a ⊗ₜ[k] (1 : TrivSqZeroExt k V)) * ((1 : Γ(X.left, W)) ⊗ₜ[k] h) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hm, map_mul, map_mul, ← hfst a, ← hsnd h, AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply]
  congr 1
  · have hc := Scheme.Hom.appLE_comp_appLE (pullback.lift x σ hxσ)
      (pullback.fst X.hom (SquareZero.toBase k V)) W _ U le_rfl hle
    rw [appLE_eq_of_eq (pullback.lift_fst x σ hxσ) W U _ hU] at hc
    rw [Scheme.Hom.app_eq_appLE]
    exact congrArg (fun f => f.hom a) hc
  · have hc := Scheme.Hom.appLE_comp_appLE (pullback.lift x σ hxσ)
      (pullback.snd X.hom (SquareZero.toBase k V)) ⊤ _ U le_top hle
    rw [appLE_eq_of_eq (pullback.lift_snd x σ hxσ) ⊤ U _ le_top] at hc
    exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (CommRingCat.of
      (TrivSqZeroExt k V))).inv.hom h)) hc

end Scheme

#print axioms lift_appLE_symm
#print axioms eT_transApp_map

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportTranslation

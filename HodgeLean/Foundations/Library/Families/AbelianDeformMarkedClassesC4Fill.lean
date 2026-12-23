module

public import HodgeLean.Foundations.Library.Families.AbelianDeformMarkedClassesStepsDefs
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Dimension.Free
import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesDefs
import HodgeLean.Ported.Stacks.StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyPi

/-! # Coefficient comparison proofs for split square-zero extensions -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open scoped TensorProduct BigOperators MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing.AbelianDeformMarkedClassesC4Fill

universe u

local notation "π[" k "," I "]" => AlgHom.toRingHom (TrivSqZeroExt.fstHom k k I)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
variable {I : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]

local notation "S" => TrivSqZeroExt k I
local notation "J" => RingHom.ker π[k, I]
local notation "g" => f ≫ Spec.map (CommRingCat.ofHom π[k, I])

private def idealElement (a : I) : J :=
  ⟨TrivSqZeroExt.inr a, RingHom.mem_ker.mpr (TrivSqZeroExt.fst_inr k a)⟩

private theorem idealElement_snd (j : J) : idealElement ((j : S).snd) = j := by
  apply Subtype.ext
  exact TrivSqZeroExt.ext (RingHom.mem_ker.mp j.property).symm rfl

private theorem ideal_smul_snd (r : S) (j : J) :
    ((r • j : J) : S).snd = r.fst • (j : S).snd := by
  change (r * (j : S)).snd = _
  rw [TrivSqZeroExt.snd_mul, show (j : S).fst = 0 from RingHom.mem_ker.mp j.property,
    MulOpposite.op_zero, zero_smul, add_zero]

private theorem section_algebraMap (W : X.Opens) (r : S) :
    (letI := sectionAlg g W; algebraMap S Γ(X, W) r) =
      (letI := sectionAlg f W; algebraMap k Γ(X, W) r.fst) := by
  let q := CommRingCat.ofHom π[k, I]
  have htop : ⊤ ≤ (Spec.map q) ⁻¹ᵁ ⊤ := (Scheme.Hom.preimage_top _).ge
  have h := Scheme.Hom.appLE_comp_appLE f (Spec.map q) ⊤ ⊤ W htop le_top
  have happ : (Spec.map q).appLE ⊤ ⊤ htop = (Spec.map q).appTop := by
    change (Spec.map q).appLE ⊤ ((Spec.map q) ⁻¹ᵁ ⊤) le_rfl = _
    rw [Scheme.Hom.appLE_eq_app]
  change ((Scheme.ΓSpecIso _).inv ≫ (f ≫ Spec.map q).appLE ⊤ W le_top).hom r =
    ((Scheme.ΓSpecIso _).inv ≫ f.appLE ⊤ W le_top).hom (q.hom r)
  rw [← h, happ, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc] <;> rfl

private abbrev FibreCoeff (W : X.Opens) :=
  letI := sectionAlg f W
  Γ(X, W) ⊗[k] k

private abbrev IdealCoeff (W : X.Opens) :=
  letI := sectionAlg g W
  Γ(X, W) ⊗[S] J

private def coeffIn (W : X.Opens) (a : I) : FibreCoeff f W →ₗ[Γ(X, W)] IdealCoeff f (I := I) W :=
  letI := sectionAlg f W
  letI := sectionAlg g W
  ((AlgebraTensorModule.mk S Γ(X, W) Γ(X, W) J).flip (idealElement a)).comp
    (AlgebraTensorModule.rid k Γ(X, W) Γ(X, W)).toLinearMap

private theorem coeffIn_apply (W : X.Opens) (a : I) (t : FibreCoeff f W) :
    coeffIn f W a t = idealTensorCoeff f I a W t := rfl

private def toSection (W : X.Opens) (ℓ : I →ₗ[k] k) :
    letI := sectionAlg g W
    J →ₗ[S] Γ(X, W) :=
  letI := sectionAlg g W
  letI := sectionAlg f W
  { toFun := fun j => algebraMap k Γ(X, W) (ℓ (j : S).snd)
    map_add' := fun j j' => by
      change algebraMap k Γ(X, W) (ℓ ((j : S).snd + (j' : S).snd)) = _
      rw [map_add, map_add]
    map_smul' := fun r j => by
      change algebraMap k Γ(X, W) (ℓ ((r • j : J) : S).snd) =
        r • algebraMap k Γ(X, W) (ℓ (j : S).snd)
      rw [ideal_smul_snd, map_smul, smul_eq_mul, map_mul, Algebra.smul_def, section_algebraMap] }

private def coeffOut (W : X.Opens) (ℓ : I →ₗ[k] k) :
    IdealCoeff f (I := I) W →ₗ[Γ(X, W)] FibreCoeff f W :=
  letI := sectionAlg f W
  letI := sectionAlg g W
  (AlgebraTensorModule.rid k Γ(X, W) Γ(X, W)).symm.toLinearMap.comp
    (AlgebraTensorModule.lift
      { toFun := fun x => x • toSection f W ℓ
        map_add' := fun x y => add_smul x y _
        map_smul' := fun r x => mul_smul r x _ })

private theorem coeffOut_tmul (W : X.Opens) (ℓ : I →ₗ[k] k) (x : Γ(X, W)) (j : J) :
    (letI := sectionAlg g W; coeffOut f W ℓ (x ⊗ₜ[S] j)) =
      (letI := sectionAlg f W; x ⊗ₜ[k] ℓ (j : S).snd) := by
  letI := sectionAlg f W
  letI := sectionAlg g W
  change (AlgebraTensorModule.rid k Γ(X, W) Γ(X, W)).symm
    (x * algebraMap k Γ(X, W) (ℓ (j : S).snd)) = _
  apply (AlgebraTensorModule.rid k Γ(X, W) Γ(X, W)).injective
  rw [LinearEquiv.apply_symm_apply, AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm]

private theorem coeffOut_coeffIn (W : X.Opens) (ℓ : I →ₗ[k] k) (a : I) (t : FibreCoeff f W) :
    coeffOut f W ℓ (coeffIn f W a t) = ℓ a • t := by
  letI := sectionAlg f W
  letI := sectionAlg g W
  change coeffOut f W ℓ ((TensorProduct.rid k Γ(X, W) t) ⊗ₜ[S] idealElement a) = _
  rw [coeffOut_tmul]
  apply (TensorProduct.rid k Γ(X, W)).injective
  rw [TensorProduct.rid_tmul, map_smul] <;> rfl

private theorem coeffIn_restrict (a : I) {U V : X.Opens} (e : V ≤ U) (t : FibreCoeff f U) :
    restrictIdealCoefficient g J e (coeffIn f U a t) =
      coeffIn f V a (restrictIdealCoefficient f k e t) := by
  letI := sectionAlg f U
  letI := sectionAlg f V
  letI := sectionAlg g U
  letI := sectionAlg g V
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x c =>
    change (sectionRes g e (TensorProduct.rid k Γ(X, U) (x ⊗ₜ[k] c))) ⊗ₜ[S] idealElement a =
      TensorProduct.rid k Γ(X, V) (sectionRes f e x ⊗ₜ[k] c) ⊗ₜ[S] idealElement a
    rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul]
    change sectionRes f e (c • x) ⊗ₜ[S] idealElement a =
      (c • sectionRes f e x) ⊗ₜ[S] idealElement a
    exact congrArg (fun y : Γ(X, V) => y ⊗ₜ[S] idealElement a)
      ((sectionRes f e).toLinearMap.map_smul c x)
  | add t t' ht ht' => simp only [map_add, ht, ht']

private theorem coeffOut_restrict (ℓ : I →ₗ[k] k) {U V : X.Opens} (e : V ≤ U)
    (t : IdealCoeff f (I := I) U) :
    restrictIdealCoefficient f k e (coeffOut f U ℓ t) =
      coeffOut f V ℓ (restrictIdealCoefficient g J e t) := by
  letI := sectionAlg f U
  letI := sectionAlg f V
  letI := sectionAlg g U
  letI := sectionAlg g V
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x j =>
    rw [coeffOut_tmul]
    change (sectionRes f e x) ⊗ₜ[k] ℓ (j : S).snd =
      coeffOut f V ℓ ((sectionRes g e x) ⊗ₜ[S] j)
    rw [coeffOut_tmul] <;> rfl
  | add t t' ht ht' => simp only [map_add, ht, ht']

private theorem sum_coeffIn_coeffOut {ι : Type*} [Fintype ι] (b : Module.Basis ι k I)
    (W : X.Opens) (t : IdealCoeff f (I := I) W) :
    ∑ i, coeffIn f W (b i) (coeffOut f W (b.coord i) t) = t := by
  letI := sectionAlg f W
  letI := sectionAlg g W
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finset.sum_const_zero]
  | tmul x j =>
    have h (c : k) (a : I) : (c • x) ⊗ₜ[S] idealElement (k := k) a =
        x ⊗ₜ[S] idealElement (k := k) (c • a) := by
      let r : S := TrivSqZeroExt.inl c
      have hr : r • x = c • x := by
        rw [← IsScalarTower.algebraMap_smul (R := S) Γ(X, W) r x, section_algebraMap f W r,
          IsScalarTower.algebraMap_smul (R := k) Γ(X, W)] <;> rfl
      have hj : r • idealElement (k := k) a = idealElement (k := k) (c • a) :=
        Subtype.ext (TrivSqZeroExt.inl_mul_inr c a)
      exact (congrArg (fun y : Γ(X, W) => y ⊗ₜ[S] idealElement (k := k) a) hr.symm).trans
        ((TensorProduct.smul_tmul r x _).trans (congrArg (fun y : J => x ⊗ₜ[S] y) hj))
    have hsum : ∑ i, idealElement (b.coord i (j : S).snd • b i) = j := by
      let ins : I →+ J :=
        { toFun := idealElement
          map_zero' := Subtype.ext (by simp [idealElement])
          map_add' := fun a a' => Subtype.ext (TrivSqZeroExt.inr_add k a a') }
      change ∑ i, ins (b.repr (j : S).snd i • b i) = j
      rw [← map_sum, b.sum_repr]
      exact idealElement_snd j
    simp only [coeffOut_tmul, coeffIn, LinearMap.comp_apply, LinearEquiv.coe_coe,
      AlgebraTensorModule.rid_tmul, AlgebraTensorModule.mk_apply, LinearMap.flip_apply]
    change ∑ i, (b.coord i (j : S).snd • x) ⊗ₜ[S] idealElement (k := k) (b i) = x ⊗ₜ[S] j
    simp only [h, ← TensorProduct.tmul_sum, hsum]
  | add t t' ht ht' => simp only [map_add, Finset.sum_add_distrib, ht, ht']

private def derivIn {W : X.Opens} (a : I) (D : derivationsAt f k W) : derivationsAt g J W :=
  letI := sectionAlg f W
  letI := sectionAlg g W
  Derivation.mk'
    { toFun := fun x => coeffIn f W a (D x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by
        change coeffIn f W a (D (r • x)) = r • coeffIn f W a (D x)
        rw [← IsScalarTower.algebraMap_smul (R := S) Γ(X, W) r x, section_algebraMap,
          IsScalarTower.algebraMap_smul (R := k) Γ(X, W), D.map_smul,
          ← IsScalarTower.algebraMap_smul (R := k) Γ(X, W) r.fst, map_smul,
          ← section_algebraMap, IsScalarTower.algebraMap_smul (R := S) Γ(X, W)] }
    (fun x y => by
      change coeffIn f W a (D (x * y)) =
        x • coeffIn f W a (D y) + y • coeffIn f W a (D x)
      rw [D.leibniz x y, (coeffIn f W a).map_add, (coeffIn f W a).map_smul,
        (coeffIn f W a).map_smul])

set_option maxHeartbeats 400000 in
private def derivOut {W : X.Opens} (ℓ : I →ₗ[k] k) (D : derivationsAt g J W) :
    derivationsAt f k W :=
  letI := sectionAlg f W
  letI := sectionAlg g W
  Derivation.mk'
    { toFun := fun x => coeffOut f W ℓ (D x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by
        change coeffOut f W ℓ (D (c • x)) = c • coeffOut f W ℓ (D x)
        let r : S := TrivSqZeroExt.inl c
        have hr : (algebraMap S Γ(X, W) r) = algebraMap k Γ(X, W) c :=
          section_algebraMap f W r
        rw [← IsScalarTower.algebraMap_smul (R := k) Γ(X, W) c x, ← hr,
          IsScalarTower.algebraMap_smul (R := S) Γ(X, W), D.map_smul,
          ← IsScalarTower.algebraMap_smul (R := S) Γ(X, W) r, map_smul, hr,
          IsScalarTower.algebraMap_smul (R := k) Γ(X, W)] }
    (fun x y => by
      change coeffOut f W ℓ (D (x * y)) =
        x • coeffOut f W ℓ (D y) + y • coeffOut f W ℓ (D x)
      rw [D.leibniz x y, (coeffOut f W ℓ).map_add, (coeffOut f W ℓ).map_smul,
        (coeffOut f W ℓ).map_smul])

private def onIn (U : X.Opens) (a : I) (D : derivationsOn f k U) : derivationsOn g J U :=
  ⟨fun W => derivIn f a (D.val W), fun V W e x => by
    change restrictIdealCoefficient g J e (coeffIn f W.val a (D.val W x)) =
      coeffIn f V.val a (D.val V (sectionRes g e x))
    rw [coeffIn_restrict, D.property V W e x]
    rfl⟩

private def onOut (U : X.Opens) (ℓ : I →ₗ[k] k) :
    derivationsOn g J U →+ derivationsOn f k U where
  toFun D := ⟨fun W => derivOut f ℓ (D.val W), fun V W e x => by
    change restrictIdealCoefficient f k e (coeffOut f W.val ℓ (D.val W x)) =
      coeffOut f V.val ℓ (D.val V (sectionRes f e x))
    rw [coeffOut_restrict, D.property V W e x]
    rfl⟩
  map_zero' := by
    apply Subtype.ext
    funext W
    letI := sectionAlg f W.val
    apply Derivation.ext
    intro x
    exact map_zero (coeffOut f W.val ℓ)
  map_add' D E := by
    apply Subtype.ext
    funext W
    letI := sectionAlg f W.val
    apply Derivation.ext
    intro x
    exact map_add (coeffOut f W.val ℓ) (D.val W x) (E.val W x)

private def onCoordinates {ι : Type*} [Fintype ι] (b : Module.Basis ι k I) (U : X.Opens) :
    derivationsOn g J U ≃+ (ι → derivationsOn f k U) :=
  AddEquiv.ofBijective (AddMonoidHom.pi fun i => onOut f U (b.coord i)) (by
    constructor
    · intro D E h
      apply Subtype.ext
      funext W
      letI := sectionAlg g W.val
      apply Derivation.ext
      intro x
      change D.val W x = E.val W x
      rw [← sum_coeffIn_coeffOut f b W.val (D.val W x),
        ← sum_coeffIn_coeffOut f b W.val (E.val W x)]
      exact Finset.sum_congr rfl fun i _ => congrArg (coeffIn f W.val (b i))
        (congrArg (fun v : ι → derivationsOn f k U => (v i).val W x) h)
    · classical
      intro D
      refine ⟨∑ i, onIn f U (b i) (D i), ?_⟩
      funext i
      change onOut f U (b.coord i) (∑ j, onIn f U (b j) (D j)) = D i
      rw [map_sum]
      have h (j : ι) : onOut f U (b.coord i) (onIn f U (b j) (D j)) =
          b.coord i (b j) • D j := by
        apply Subtype.ext
        funext W
        letI := sectionAlg f W.val
        apply Derivation.ext
        intro x
        exact coeffOut_coeffIn f W.val (b.coord i) (b j) ((D j).val W x)
      simp only [h, Module.Basis.coord_apply, Module.Basis.repr_self]
      rw [Finset.sum_eq_single i]
      · rw [Finsupp.single_eq_same, one_smul]
      · intro j _ hj
        have hji : Finsupp.single j (1 : k) i = 0 := Finsupp.single_eq_of_ne (Ne.symm hj)
        rw [hji, zero_smul]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim)

variable [Module.Finite k I]


private def onTensorEquiv (U : X.Opens) :
    derivationsOn f k U ⊗[k] I ≃+ derivationsOn g J U := by
  classical
  let b := Module.finBasis k I
  exact ((TensorProduct.congr (LinearEquiv.refl k (derivationsOn f k U)) b.equivFun).trans
    (TensorProduct.piScalarRight k k (derivationsOn f k U) _)).toAddEquiv.trans
      (onCoordinates f b U).symm

private theorem onTensorEquiv_tmul (U : X.Opens) (D : derivationsOn f k U) (a : I) :
    onTensorEquiv f U (D ⊗ₜ[k] a) = onIn f U a D := by
  classical
  let b := Module.finBasis k I
  apply (onCoordinates f b U).injective
  let N := derivationsOn f k U
  let T := TensorProduct.congr (LinearEquiv.refl k N) b.equivFun
  let P := TensorProduct.piScalarRight k k N (Fin (Module.finrank k I))
  change (onCoordinates f b U) ((onCoordinates f b U).symm
    (P (T (D ⊗ₜ[k] a)))) = _
  refine ((onCoordinates f b U).apply_symm_apply _).trans ?_
  have ht : T (D ⊗ₜ[k] a) = D ⊗ₜ[k] b.equivFun a :=
    TensorProduct.congr_tmul (LinearEquiv.refl k N) b.equivFun D a
  refine (congrArg P ht).trans ?_
  change TensorProduct.piScalarRightHom k k N _ (D ⊗ₜ[k] b.equivFun a) = _
  refine (TensorProduct.piScalarRightHom_tmul k k N _ D (b.equivFun a)).trans ?_
  funext i
  apply Subtype.ext
  funext W
  letI := sectionAlg f W.val
  apply Derivation.ext
  intro x
  change b.equivFun a i • D.val W x = coeffOut f W.val (b.coord i) (coeffIn f W.val a (D.val W x))
  rw [coeffOut_coeffIn] <;> rfl

/-- The local comparison for C4a, obtained by expanding in a finite basis. -/
private theorem localComparison (U : X.Opens) :
    ∃ Θ : derivationsOn f k U ⊗[k] I ≃+ derivationsOn g J U,
      ∀ (D : derivationsOn f k U) (a : I) (W : {W : X.Opens // W ≤ U ∧ IsAffineOpen W})
        (x : Γ(X, W.val)),
        (Θ (D ⊗ₜ[k] a)).val W x = idealTensorCoeff f I a W.val (D.val W x) := by
  refine ⟨onTensorEquiv f U, ?_⟩
  intro D a W x
  rw [onTensorEquiv_tmul]
  exact coeffIn_apply f W.val a (D.val W x)

open AbelianDeformUnpolarized.AbelianDeformTangentCoordinates
  (coefficientFunctor cechMapIso cechIsoOfComponents)

local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local notation "inter" => Stacks.CategoryTheory.CechComplex.inter
local notation "M[" k "," I "]" => coefficientFunctor π[k, I] (ModuleCat.of k I)

private theorem tensorEquiv_smul_of_tmul {A B C T : Type u} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Semiring T] [Module T C]
    (e : A ⊗[k] B ≃+ C) (r : k) (s : T)
    (h : ∀ (a : A) (b : B), e ((r • a) ⊗ₜ[k] b) = s • e (a ⊗ₜ[k] b))
    (v : A ⊗[k] B) : e (r • v) = s • e v := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul a b => exact (congrArg e (TensorProduct.smul_tmul' r a b)).trans (h a b)
  | add v w hv hw => rw [smul_add, e.map_add, e.map_add, smul_add, hv, hw]

private def localIso (U : X.Opens) :
    (M[k, I]).obj ((derivationPresheaf f k).obj (op U)) ≅
      (derivationPresheaf g J).obj (op U) := by
  let N := (M[k, I]).obj ((derivationPresheaf f k).obj (op U))
  let P := (derivationPresheaf g J).obj (op U)
  let e : N ≃+ P := onTensorEquiv f U
  have he (r : S) (t : derivationsOn f k U ⊗[k] I) :
      onTensorEquiv f U (r.fst • t) = r • (onTensorEquiv f U t : P) := by
    refine tensorEquiv_smul_of_tmul (onTensorEquiv f U) r.fst r (fun D a => ?_) t
    have hOn : onIn f U a (r.fst • D) = r • (onIn f U a D : P) := by
      apply Subtype.ext
      funext W
      letI := sectionAlg f W.val
      letI := sectionAlg g W.val
      apply Derivation.ext
      intro x
      change coeffIn f W.val a (r.fst • D.val W x) = r • coeffIn f W.val a (D.val W x)
      rw [← IsScalarTower.algebraMap_smul (R := k) Γ(X, W.val) r.fst,
        (coeffIn f W.val a).map_smul, ← section_algebraMap f W.val r,
        IsScalarTower.algebraMap_smul (R := S) Γ(X, W.val)]
    exact (onTensorEquiv_tmul f U (r.fst • D) a).trans
      (hOn.trans (congrArg (fun v : P => r • v) (onTensorEquiv_tmul f U D a).symm))
  exact LinearEquiv.toModuleIso ({ e with map_smul' := he } : N ≃ₗ[S] P)

private theorem localIso_tmul (U : X.Opens) (D : derivationsOn f k U) (a : I) :
    (localIso f (I := I) U).hom.hom (D ⊗ₜ[k] a) = onIn f U a D := by
  change onTensorEquiv f U (D ⊗ₜ[k] a) = onIn f U a D
  exact onTensorEquiv_tmul f U D a

private theorem localIso_naturality {U V : X.Opens} (e : V ≤ U) :
    (M[k, I]).map ((derivationPresheaf f k).map (homOfLE e).op) ≫ (localIso f (I := I) V).hom =
      (localIso f (I := I) U).hom ≫ (derivationPresheaf g J).map (homOfLE e).op := by
  let F := ((M[k, I]).map ((derivationPresheaf f k).map (homOfLE e).op) ≫
    (localIso f (I := I) V).hom).hom
  let G := ((localIso f (I := I) U).hom ≫ (derivationPresheaf g J).map (homOfLE e).op).hom
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change F t = G t
  induction t using TensorProduct.induction_on with
  | zero => exact (F.map_zero).trans (G.map_zero).symm
  | tmul D a =>
    change (localIso f (I := I) V).hom.hom ((restrictDerivations f k e D) ⊗ₜ[k] a) =
      restrictDerivations g J e ((localIso f (I := I) U).hom.hom (D ⊗ₜ[k] a))
    exact (localIso_tmul f V (restrictDerivations f k e D) a).trans
      (congrArg (restrictDerivations g J e) (localIso_tmul f U D a)).symm
  | add t t' ht ht' =>
    exact (F.map_add t t').trans ((congrArg₂ (· + ·) ht ht').trans (G.map_add t t').symm)

private def cechLocalIso (K : X.OrderedAffineCover) :
    (cechComplexFunctor K.U).obj (derivationPresheaf f k ⋙ M[k, I]) ≅
      derivationCech g J K :=
  cechIsoOfComponents K.U K.U (derivationPresheaf f k ⋙ M[k, I]) (derivationPresheaf g J)
    (fun _ s => localIso f (I := I) (inter K.U s))
    (fun n s i => by
      let e := Stacks.CategoryTheory.CechComplex.interMap K.U s i.succAbove
      have he : homOfLE (leOfHom e) =
          Stacks.CategoryTheory.CechComplex.interMap K.U s i.succAbove := Subsingleton.elim _ _
      simpa only [Functor.comp_map, he] using localIso_naturality f (I := I) (leOfHom e))

private def cechTensorIso (K : X.OrderedAffineCover) :
    ((M[k, I]).mapHomologicalComplex (ComplexShape.up ℕ)).obj (derivationCech f k K) ≅
      derivationCech g J K :=
  cechMapIso (M[k, I]) K.U (derivationPresheaf f k) ≪≫ cechLocalIso f K

private theorem cechTensorIso_comp_π (K : X.OrderedAffineCover) (n : ℕ)
    (s : Fin (n + 1) → K.ι) :
    (cechTensorIso f (I := I) K).hom.f n ≫ cechπ K.U (derivationPresheaf g J) n s =
      (M[k, I]).map (cechπ K.U (derivationPresheaf f k) n s) ≫
        (localIso f (I := I) (inter K.U s)).hom := by
  have h₁ : (cechMapIso (M[k, I]) K.U (derivationPresheaf f k)).hom.f n ≫
      cechπ K.U (derivationPresheaf f k ⋙ M[k, I]) n s =
        (M[k, I]).map (cechπ K.U (derivationPresheaf f k) n s) :=
    piComparison_comp_π _ _ _
  have h₂ : (cechLocalIso f (I := I) K).hom.f n ≫ cechπ K.U (derivationPresheaf g J) n s =
      cechπ K.U (derivationPresheaf f k ⋙ M[k, I]) n s ≫
        (localIso f (I := I) (inter K.U s)).hom :=
    Stacks.CategoryTheory.CechComplex.lift_comp_π _ _ _ _
  rw [cechTensorIso, Iso.trans_hom, HomologicalComplex.comp_f, Category.assoc, h₂,
    ← Category.assoc, h₁]

private instance coefficientFunctor_preservesHomology :
    (M[k, I]).PreservesHomology := by
  let V := ModuleCat.of k I
  haveI : PreservesFiniteColimits (MonoidalCategory.tensorRight V) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)
  haveI : PreservesFiniteColimits (M[k, I]) := comp_preservesFiniteColimits _ _
  exact Functor.preservesHomologyOfExact _

/-- The Čech comparison for C4b, with its action on representatives. -/
private theorem homologyComparison (K : X.OrderedAffineCover) :
    ∃ compare : (derivationCech f k K).homology 1 ⊗[k] I ≃+ (derivationCech g J K).homology 1,
      IsIdealTensorComparison f K I compare := by
  let M := M[k, I]
  let C := derivationCech f k K
  let E := derivationCech g J K
  let C' := (M.mapHomologicalComplex (ComplexShape.up ℕ)).obj C
  let α := cechTensorIso f (I := I) K
  let β : HomologicalComplex.homology C' 1 ≅ M.obj (HomologicalComplex.homology C 1) :=
    (C.sc 1).mapHomologyIso M
  let γ : C'.cycles 1 ≅ M.obj (C.cycles 1) := (C.sc 1).mapCyclesIso M
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (ComplexShape.up ℕ) 1
  refine ⟨(β.symm ≪≫ H.mapIso α).toLinearEquiv.toAddEquiv, ?_⟩
  intro D a D' h
  let y : C'.cycles 1 := γ.inv.hom (D ⊗ₜ[k] a)
  have hy : (C'.iCycles 1).hom y = ((C.iCycles 1).hom D) ⊗ₜ[k] a :=
    ConcreteCategory.congr_hom ((C.sc 1).mapCyclesIso_inv_comp_iCycles M) (D ⊗ₜ[k] a)
  have hi : (HomologicalComplex.cyclesMap α.hom 1).hom y = D' := by
    apply (ModuleCat.mono_iff_injective (E.iCycles 1)).mp inferInstance
    have hi' := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i α.hom 1) y
    change (E.iCycles 1).hom ((HomologicalComplex.cyclesMap α.hom 1).hom y) =
      (α.hom.f 1).hom ((C'.iCycles 1).hom y) at hi'
    rw [hi', hy]
    let l : E.X 1 := (α.hom.f 1).hom (((C.iCycles 1).hom D) ⊗ₜ[k] a)
    let r : E.X 1 := (E.iCycles 1).hom D'
    have hproj (s : Fin 2 → K.ι) :
        (cechπ K.U (derivationPresheaf g J) 1 s).hom l =
          (cechπ K.U (derivationPresheaf g J) 1 s).hom r := by
      let v : derivationsOn f k (inter K.U s) :=
        (cechπ K.U (derivationPresheaf f k) 1 s).hom ((C.iCycles 1).hom D)
      have hp := ConcreteCategory.congr_hom (cechTensorIso_comp_π f (I := I) K 1 s)
        (((C.iCycles 1).hom D) ⊗ₜ[k] a)
      change (cechπ K.U (derivationPresheaf g J) 1 s).hom l =
        (localIso f (I := I) (inter K.U s)).hom.hom (v ⊗ₜ[k] a) at hp
      refine (hp.trans (localIso_tmul f (inter K.U s) v a)).trans ?_
      apply Subtype.ext
      funext W
      letI := sectionAlg g W.val
      apply Derivation.ext
      intro x
      exact (h s W.val W.property.1 W.property.2 x).symm
    let F : ModuleCat.of S S ⟶ E.X 1 := ModuleCat.ofHom (LinearMap.toSpanSingleton S (E.X 1) l)
    let G : ModuleCat.of S S ⟶ E.X 1 := ModuleCat.ofHom (LinearMap.toSpanSingleton S (E.X 1) r)
    have hFG : F = G := by
      apply Stacks.CategoryTheory.CechComplex.hom_ext K.U (derivationPresheaf g J)
      intro s
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      change (cechπ K.U (derivationPresheaf g J) 1 s).hom (c • l) =
        (cechπ K.U (derivationPresheaf g J) 1 s).hom (c • r)
      exact ((cechπ K.U (derivationPresheaf g J) 1 s).hom.map_smul c l).trans
        ((congrArg (c • ·) (hproj s)).trans
          ((cechπ K.U (derivationPresheaf g J) 1 s).hom.map_smul c r).symm)
    have h₁ := ConcreteCategory.congr_hom hFG (1 : S)
    change (1 : S) • l = (1 : S) • r at h₁
    simpa only [one_smul] using h₁
  have hβ : β.inv.hom (((C.homologyπ 1).hom D) ⊗ₜ[k] a) = (C'.homologyπ 1).hom y :=
    ConcreteCategory.congr_hom ((C.sc 1).π_comp_mapHomologyIso_inv M) (D ⊗ₜ[k] a)
  change (HomologicalComplex.homologyMap α.hom 1).hom
    (β.inv.hom (((C.homologyπ 1).hom D) ⊗ₜ[k] a)) = (E.homologyπ 1).hom D'
  rw [hβ]
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality α.hom 1) y).trans
    (congrArg (fun z : E.cycles 1 => (E.homologyπ 1).hom z) hi)

#print axioms localComparison
#print axioms homologyComparison

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing.AbelianDeformMarkedClassesC4Fill

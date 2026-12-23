module

public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsStepsDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportSquareZero
public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
public import HodgeLean.Ported.Hironaka.Algebra.RegularSmooth.SmoothAt
public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Proof targets: gluing derivation coordinates over affine opens (unit U5: steps A3a, A3b) -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials

open AbelianDeformPolarisation (Lie identityStalkAlgebra)
open AbelianDeformInvariantDifferentialsSupportSquareZero (baseIncl)

universe u

/-- Every open is covered by the affine opens below it. -/
private theorem le_iSup_affine_le {X : Scheme.{u}} (U : X.Opens) :
    U ≤ ⨆ W : {W : X.Opens // W ≤ U ∧ IsAffineOpen W}, W.1 := by
  intro x hx
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨W, hWU, hW⟩, hxW⟩

/-- Two sections over an open that agree on every affine open below it are equal. -/
private theorem section_eq_of_affine_restrict {R : Type u} [CommRing R] {X : Scheme.{u}}
    (c : X ⟶ Spec (CommRingCat.of R)) {U : X.Opens} {a b : Γ(X, U)}
    (h : ∀ (W : X.Opens) (hWU : W ≤ U), IsAffineOpen W →
      Scheme.TwoAffineOpenCover.restrictAlgHom c hWU a =
        Scheme.TwoAffineOpenCover.restrictAlgHom c hWU b) : a = b :=
  X.sheaf.eq_of_locally_eq' (fun W : {W : X.Opens // W ≤ U ∧ IsAffineOpen W} => W.1) U
    (fun W => homOfLE W.2.1) (le_iSup_affine_le U) a b fun W => h W.1 W.2.1 W.2.2

/-- Sections over the affine opens below an open, compatible under restriction along
inclusions of affine opens, glue to a section over the open. -/
private theorem exists_section_of_affine_restrict {R : Type u} [CommRing R] {X : Scheme.{u}}
    (c : X ⟶ Spec (CommRingCat.of R)) (U : X.Opens)
    (s : ∀ W : {W : X.Opens // W ≤ U ∧ IsAffineOpen W}, Γ(X, W.1))
    (hs : ∀ (V W : {W : X.Opens // W ≤ U ∧ IsAffineOpen W}) (e : V.1 ≤ W.1),
      Scheme.TwoAffineOpenCover.restrictAlgHom c e (s W) = s V) :
    ∃ a : Γ(X, U), ∀ W : {W : X.Opens // W ≤ U ∧ IsAffineOpen W},
      Scheme.TwoAffineOpenCover.restrictAlgHom c W.2.1 a = s W := by
  obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing'
    (fun W : {W : X.Opens // W ≤ U ∧ IsAffineOpen W} => W.1) U (fun W => homOfLE W.2.1)
    (le_iSup_affine_le U) s (fun V W => by
      beta_reduce
      refine section_eq_of_affine_restrict c fun Z hZ hZa => ?_
      exact ((Scheme.TwoAffineOpenCover.res_res inf_le_left hZ (s V)).trans
        (hs ⟨Z, hZ.trans (inf_le_left.trans V.2.1), hZa⟩ V (hZ.trans inf_le_left))).trans
        ((Scheme.TwoAffineOpenCover.res_res inf_le_right hZ (s W)).trans
        (hs ⟨Z, hZ.trans (inf_le_right.trans W.2.1), hZa⟩ W (hZ.trans inf_le_right))).symm)
  exact ⟨a, ha⟩

/-- The `i`-th basis coordinate of a tensor with a free module commutes with a linear map on
the first factor. -/
private theorem rid_map_coord_map {k A B L : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup L] [Module k L] {ι : Type*}
    (b : Module.Basis ι k L) (φ : A →ₗ[k] B) (i : ι) (x : A ⊗[k] L) :
    TensorProduct.rid k B (TensorProduct.map LinearMap.id (b.coord i)
        (TensorProduct.map φ LinearMap.id x)) =
      φ (TensorProduct.rid k A (TensorProduct.map LinearMap.id (b.coord i) x)) := by
  induction x with
  | tmul a l =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A tensor with a module with a finite basis is the sum of its coordinates tensored with
the basis vectors. -/
private theorem sum_rid_map_coord_tmul {k A L : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup L] [Module k L] {ι : Type*} [Fintype ι] (b : Module.Basis ι k L)
    (x : A ⊗[k] L) :
    ∑ i, TensorProduct.rid k A (TensorProduct.map LinearMap.id (b.coord i) x) ⊗ₜ[k] b i = x := by
  induction x with
  | tmul a l =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]
    simp_rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, Module.Basis.coord_apply,
      b.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]

set_option maxHeartbeats 400000 in
theorem derivation_ext_of_le_affine_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W W' : X.left.Opens}
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (h : W' ≤ W) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W'
    ∀ (M : Type u) [AddCommGroup M] [Module Γ(X.left, W') M] [Module k M]
      [IsScalarTower k Γ(X.left, W') M] (D₁ D₂ : Derivation k Γ(X.left, W') M),
      (∀ f : Γ(X.left, W), D₁ (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f) = D₂ (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f)) → D₁ = D₂ := by
  intro M _ _ _ _ D₁ D₂ hD
  let _ : Algebra k Γ(X.left, W) := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
  let _ : Algebra k Γ(X.left, W') := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W'
  -- The restriction `Γ(W) → Γ(W')` is the `appLE` of the identity, a formally unramified map.
  have hρ : (X.left.presheaf.map (homOfLE h).op).hom.FormallyUnramified := by
    have h₀ := Scheme.Hom.formallyUnramified_appLE (𝟙 X.left) hW hW' h
    have hid : ((𝟙 X.left : X.left ⟶ X.left).appLE W W' h).hom =
        (X.left.presheaf.map (homOfLE h).op).hom := RingHom.ext fun _ => rfl
    rwa [hid] at h₀
  let _ : Algebra Γ(X.left, W) Γ(X.left, W') :=
    (X.left.presheaf.map (homOfLE h).op).hom.toAlgebra
  have _ : Algebra.FormallyUnramified Γ(X.left, W) Γ(X.left, W') :=
    RingHom.formallyUnramified_algebraMap.1 hρ
  let _ : Module Γ(X.left, W) M := Module.compHom M (X.left.presheaf.map (homOfLE h).op).hom
  have _ : IsScalarTower Γ(X.left, W) Γ(X.left, W') M :=
    ⟨fun a c m => mul_smul ((X.left.presheaf.map (homOfLE h).op).hom a) c m⟩
  have hD' : ∀ a : Γ(X.left, W), D₁ ((X.left.presheaf.map (homOfLE h).op).hom a) =
      D₂ ((X.left.presheaf.map (homOfLE h).op).hom a) := hD
  -- The difference `D₁ - D₂` is a `Γ(W)`-derivation, hence zero.
  let D : Derivation Γ(X.left, W) Γ(X.left, W') M :=
    { toFun := fun x => D₁ x - D₂ x
      map_add' := fun x y => by
        simp only [map_add]
        abel
      map_smul' := fun a x => by
        change D₁ ((X.left.presheaf.map (homOfLE h).op).hom a * x) -
            D₂ ((X.left.presheaf.map (homOfLE h).op).hom a * x) =
          (X.left.presheaf.map (homOfLE h).op).hom a • (D₁ x - D₂ x)
        rw [Derivation.leibniz, Derivation.leibniz, hD' a, smul_sub]
        abel
      map_one_eq_zero' := by
        change D₁ 1 - D₂ 1 = 0
        rw [Derivation.map_one_eq_zero, Derivation.map_one_eq_zero, sub_zero]
      leibniz' := fun a c => by
        change D₁ (a * c) - D₂ (a * c) = a • (D₁ c - D₂ c) + c • (D₁ a - D₂ a)
        rw [Derivation.leibniz, Derivation.leibniz, smul_sub, smul_sub]
        abel }
  have _ : Subsingleton (Derivation Γ(X.left, W) Γ(X.left, W') M) :=
    (KaehlerDifferential.linearMapEquivDerivation Γ(X.left, W)
      Γ(X.left, W')).toEquiv.surjective.subsingleton
  refine Derivation.ext fun x => ?_
  have hx : D x = 0 := (DFunLike.congr_fun (Subsingleton.elim D 0) x).trans rfl
  exact sub_eq_zero.1 hx

set_option maxHeartbeats 400000 in
theorem exists_derivationPresheaf_iso_of_affine_aux
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (L : Type u) [AddCommGroup L]
    [Module k L] [FiniteDimensional k L]
    (Φ : ∀ W : X.left.affineOpens,
      letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W.1
      Γ(X.left, W.1) ⊗[k] L ≃ₗ[k] AbelianDeformGluing.derivationsAt X.hom k W.1) :
    (∀ (W W' : X.left.affineOpens) (h : W'.1 ≤ W.1) (f : Γ(X.left, W.1)) (l : L)
        (g : Γ(X.left, W.1)),
      letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W.1
      letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W'.1
      AbelianDeformGluing.restrictIdealCoefficient X.hom k h (Φ W (f ⊗ₜ[k] l) g) =
        Φ W' (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f ⊗ₜ[k] l)
          (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h g)) →
    ∃ θ : AbelianDeformGluing.derivationPresheaf X.hom k ≅
        AbelianDeformCohomology.structureSections X ⋙
          MonoidalCategory.tensorRight (ModuleCat.of k L),
      ∀ (W : X.left.affineOpens),
        letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W.1
        ∀ x : Γ(X.left, W.1) ⊗[k] L,
          ((θ.inv.app (Opposite.op W.1)).hom x).1 ⟨W.1, le_rfl, W.2⟩ = Φ W x := by
  intro hΦ
  let inst : ∀ U : X.left.Opens, Algebra k Γ(X.left, U) := fun U =>
    Scheme.TwoAffineOpenCover.algebraOfHom X.hom U
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (Module.finrank k L)) k L) :=
    ⟨Module.finBasis k L⟩
  -- Restriction of the coefficient `Γ(U) ⊗ L`.
  have hrIC_tmul : ∀ {U V : X.left.Opens} (h : V ≤ U) (f : Γ(X.left, U)) (l : L),
      AbelianDeformGluing.restrictIdealCoefficient X.hom L h (f ⊗ₜ[k] l) =
        Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f ⊗ₜ[k] l := fun _ f l =>
    TensorProduct.map_tmul _ _ f l
  have hres_id : ∀ {U : X.left.Opens} (f : Γ(X.left, U)),
      Scheme.TwoAffineOpenCover.restrictAlgHom X.hom (le_refl U) f = f := fun {U} f =>
    (congrArg (fun φ => CommRingCat.Hom.hom φ f)
      (X.left.presheaf.map_id (Opposite.op U))).trans rfl
  have hcoef_id : ∀ {U : X.left.Opens} (y : Γ(X.left, U) ⊗[k] L),
      AbelianDeformGluing.restrictIdealCoefficient X.hom L (le_refl U) y = y := by
    intro U y
    induction y with
    | tmul f l => rw [hrIC_tmul, hres_id]
    | add y z hy hz => rw [map_add, hy, hz]
  have hcomp : ∀ {U V W : X.left.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (y : Γ(X.left, U) ⊗[k] L),
      AbelianDeformGluing.restrictIdealCoefficient X.hom L h₂
          (AbelianDeformGluing.restrictIdealCoefficient X.hom L h₁ y) =
        AbelianDeformGluing.restrictIdealCoefficient X.hom L (h₂.trans h₁) y := by
    intro U V W h₁ h₂ y
    induction y with
    | tmul f l =>
      rw [hrIC_tmul, hrIC_tmul, hrIC_tmul]
      exact congrArg (· ⊗ₜ[k] l) (Scheme.TwoAffineOpenCover.res_res h₁ h₂ f)
    | add y z hy hz => simp only [map_add, hy, hz]
  -- The compatibility hypothesis extended from pure tensors to all tensors.
  have hΦ' : ∀ {W W' : X.left.Opens} (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
      (h : W' ≤ W) (y : Γ(X.left, W) ⊗[k] L) (g : Γ(X.left, W)),
      AbelianDeformGluing.restrictIdealCoefficient X.hom k h (Φ ⟨W, hW⟩ y g) =
        Φ ⟨W', hW'⟩ (AbelianDeformGluing.restrictIdealCoefficient X.hom L h y)
          (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h g) := by
    intro W W' hW hW' h y g
    induction y with
    | tmul f l =>
      rw [hrIC_tmul]
      exact hΦ ⟨W, hW⟩ ⟨W', hW'⟩ h f l g
    | add y z hy hz => simp only [map_add, _root_.add_apply, hy, hz]
  -- Coordinates along the basis `b`.
  have hcoord_res : ∀ {U V : X.left.Opens} (h : V ≤ U) (i : Fin (Module.finrank k L))
      (y : Γ(X.left, U) ⊗[k] L),
      TensorProduct.rid k Γ(X.left, V) (TensorProduct.map LinearMap.id (b.coord i)
          (AbelianDeformGluing.restrictIdealCoefficient X.hom L h y)) =
        Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h
          (TensorProduct.rid k Γ(X.left, U) (TensorProduct.map LinearMap.id (b.coord i) y)) :=
    fun h i y =>
      rid_map_coord_map b (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h).toLinearMap i y
  have hsum : ∀ {U : X.left.Opens} (y : Γ(X.left, U) ⊗[k] L),
      ∑ i, TensorProduct.rid k Γ(X.left, U) (TensorProduct.map LinearMap.id (b.coord i) y) ⊗ₜ[k]
        b i = y := fun y =>
    sum_rid_map_coord_tmul b y
  have hsep : ∀ {U : X.left.Opens} (y : Γ(X.left, U) ⊗[k] L),
      (∀ (W : X.left.Opens) (hWU : W ≤ U), IsAffineOpen W →
        AbelianDeformGluing.restrictIdealCoefficient X.hom L hWU y = 0) → y = 0 := by
    intro U y hy
    have hc : ∀ i, TensorProduct.rid k Γ(X.left, U)
        (TensorProduct.map LinearMap.id (b.coord i) y) = 0 := by
      intro i
      refine section_eq_of_affine_restrict X.hom fun W hWU hW => ?_
      rw [map_zero, ← hcoord_res, hy W hWU hW, map_zero, map_zero]
    rw [← hsum y]
    simp only [hc, TensorProduct.zero_tmul, Finset.sum_const_zero]
  -- The comparison map `Γ(U) ⊗ L → derivationsOn U`.
  let ψ : ∀ U : X.left.Opens,
      (Γ(X.left, U) ⊗[k] L) →ₗ[k] AbelianDeformGluing.derivationsOn X.hom k U := fun U =>
    LinearMap.codRestrict (AbelianDeformGluing.derivationsOn X.hom k U)
      (LinearMap.pi fun W : {W : X.left.Opens // W ≤ U ∧ IsAffineOpen W} =>
        ((Φ ⟨W.1, W.2.2⟩).toLinearMap ∘ₗ
            AbelianDeformGluing.restrictIdealCoefficient X.hom L W.2.1 :
          Γ(X.left, U) ⊗[k] L →ₗ[k] AbelianDeformGluing.derivationsAt X.hom k W.1))
      (fun y V W e g => by
        show AbelianDeformGluing.restrictIdealCoefficient X.hom k e
            (Φ ⟨W.1, W.2.2⟩ (AbelianDeformGluing.restrictIdealCoefficient X.hom L W.2.1 y) g) =
          Φ ⟨V.1, V.2.2⟩ (AbelianDeformGluing.restrictIdealCoefficient X.hom L V.2.1 y)
            (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom e g)
        rw [hΦ' W.2.2 V.2.2 e, hcomp])
  have hinj : ∀ U : X.left.Opens, Function.Injective (ψ U) := by
    intro U
    refine (injective_iff_map_eq_zero (ψ U)).2 fun y hy => hsep y fun W hWU hW => ?_
    have h0 : Φ ⟨W, hW⟩ (AbelianDeformGluing.restrictIdealCoefficient X.hom L hWU y) = 0 :=
      congrArg (fun D : AbelianDeformGluing.derivationsOn X.hom k U => D.1 ⟨W, hWU, hW⟩) hy
    exact (Φ ⟨W, hW⟩).map_eq_zero_iff.1 h0
  have hsurj : ∀ U : X.left.Opens, Function.Surjective (ψ U) := by
    intro U D
    -- The local preimages are compatible, by A3a.
    have hcompat : ∀ (V W : {W : X.left.Opens // W ≤ U ∧ IsAffineOpen W}) (e : V.1 ≤ W.1),
        AbelianDeformGluing.restrictIdealCoefficient X.hom L e
            ((Φ ⟨W.1, W.2.2⟩).symm (D.1 W)) =
          (Φ ⟨V.1, V.2.2⟩).symm (D.1 V) := by
      intro V W e
      apply (Φ ⟨V.1, V.2.2⟩).injective
      rw [LinearEquiv.apply_symm_apply]
      refine derivation_ext_of_le_affine_aux X W.2.2 V.2.2 e _ _ _ fun g => ?_
      rw [← hΦ' W.2.2 V.2.2 e, LinearEquiv.apply_symm_apply]
      exact D.2 V W e g
    have hglue : ∀ i : Fin (Module.finrank k L), ∃ a : Γ(X.left, U),
        ∀ W : {W : X.left.Opens // W ≤ U ∧ IsAffineOpen W},
          Scheme.TwoAffineOpenCover.restrictAlgHom X.hom W.2.1 a =
            TensorProduct.rid k Γ(X.left, W.1) (TensorProduct.map LinearMap.id (b.coord i)
              ((Φ ⟨W.1, W.2.2⟩).symm (D.1 W))) := fun i =>
      exists_section_of_affine_restrict X.hom U
        (fun W => TensorProduct.rid k Γ(X.left, W.1) (TensorProduct.map LinearMap.id (b.coord i)
          ((Φ ⟨W.1, W.2.2⟩).symm (D.1 W)))) fun V W e => by
        rw [← hcoord_res, hcompat V W e]
    choose a ha using hglue
    refine ⟨∑ i, a i ⊗ₜ[k] b i, Subtype.ext (funext fun W => ?_)⟩
    change Φ ⟨W.1, W.2.2⟩ (AbelianDeformGluing.restrictIdealCoefficient X.hom L W.2.1
      (∑ i, a i ⊗ₜ[k] b i)) = D.1 W
    rw [map_sum]
    simp only [hrIC_tmul, ha]
    rw [hsum, LinearEquiv.apply_symm_apply]
  -- Assemble the isomorphism of presheaves.
  let e : ∀ U : X.left.Opens,
      (Γ(X.left, U) ⊗[k] L) ≃ₗ[k] AbelianDeformGluing.derivationsOn X.hom k U := fun U =>
    LinearEquiv.ofBijective (ψ U) ⟨hinj U, hsurj U⟩
  let θ' : AbelianDeformCohomology.structureSections X ⋙
      MonoidalCategory.tensorRight (ModuleCat.of k L) ≅
        AbelianDeformGluing.derivationPresheaf X.hom k :=
    NatIso.ofComponents (fun U => (e U.unop).toModuleIso) (fun {U V} f => by
      refine ModuleCat.hom_ext (LinearMap.ext fun y => Subtype.ext (funext fun W => ?_))
      change Φ ⟨W.1, W.2.2⟩ (AbelianDeformGluing.restrictIdealCoefficient X.hom L W.2.1
          (AbelianDeformGluing.restrictIdealCoefficient X.hom L (leOfHom f.unop) y)) =
        Φ ⟨W.1, W.2.2⟩ (AbelianDeformGluing.restrictIdealCoefficient X.hom L
          (W.2.1.trans (leOfHom f.unop)) y)
      exact congrArg (Φ ⟨W.1, W.2.2⟩) (hcomp (leOfHom f.unop) W.2.1 y))
  refine ⟨θ'.symm, fun W y => ?_⟩
  change Φ ⟨W.1, W.2⟩ (AbelianDeformGluing.restrictIdealCoefficient X.hom L (le_refl W.1) y) =
    Φ W y
  exact congrArg (Φ ⟨W.1, W.2⟩) (hcoef_id y)

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials

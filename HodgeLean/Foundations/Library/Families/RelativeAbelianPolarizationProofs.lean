module

public import HodgeLean.Foundations.Library.Families.RelativeAbelianPolarizationDefs
import HodgeLean.Foundations.Library.Families.RelativeCubeTrivialization
import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPIDefs
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_tensor_inverse_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_tensorUnit_of_field_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_tensor_monoidalV2
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.PullbackMonoidal

/-! # Relative abelian polarization proof targets -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

universe u

namespace HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization

private theorem cubeTensor_invertible {S : Scheme.{u}} {X T : Over S} {L : X.left.Modules}
    (hL : L.IsInvertible) (a b c d : T ⟶ X) : (cubeTensor L a b c d).IsInvertible :=
  ((hL.pullback a.left).tensor_monoidalV2 (hL.pullback b.left)).tensor_monoidalV2
    ((hL.pullback c.left).tensor_monoidalV2 (hL.pullback d.left))

private def cubeTensor_pullback {S : Scheme.{u}} {X T V : Over S} (L : X.left.Modules)
    (v : V ⟶ T) (a b c d : T ⟶ X) :
    (Scheme.Modules.pullback v.left).obj (cubeTensor L a b c d) ≅
      cubeTensor L (v ≫ a) (v ≫ b) (v ≫ c) (v ≫ d) := by
  let P (x : T ⟶ X) := (Scheme.Modules.pullback x.left).obj L
  let F := Scheme.Modules.pullback v.left
  have pair (x y : T ⟶ X) : F.obj (P x ⊗ P y) ≅
      (Scheme.Modules.pullback (v ≫ x).left).obj L ⊗
        (Scheme.Modules.pullback (v ≫ y).left).obj L :=
    Scheme.Modules.pullbackTensorObjIso v.left (P x) (P y) ≪≫
      tensorIso ((Scheme.Modules.pullbackComp v.left x.left).app L)
        ((Scheme.Modules.pullbackComp v.left y.left).app L)
  exact Scheme.Modules.pullbackTensorObjIso v.left (P a ⊗ P b) (P c ⊗ P d) ≪≫
    tensorIso (pair a b) (pair c d)

set_option maxHeartbeats 400000 in
private theorem cubeTensor_iso_over_field (k : Type u) [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    {L : X.Modules} (hL : L.IsInvertible) {T : Over (Spec (CommRingCat.of k))}
    (a b c : T ⟶ Over.mk t) :
    Nonempty (cubeTensor L ((a * b) * c) a b c ≅ cubeTensor L (a * b) (a * c) (b * c) 1) := by
  let e : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk t := 1
  let P (x : T ⟶ Over.mk t) := (Scheme.Modules.pullback x.left).obj L
  let N := (Scheme.Modules.pullback e.left).obj L
  let v : T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk T.hom (Category.comp_id _)
  obtain ⟨eN⟩ := Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field_monoidalV2 k N
    (hL.pullback e.left)
  have he : v ≫ e = 1 := MonObj.comp_one v
  have he' : (1 : T ⟶ Over.mk t).left = T.hom ≫ e.left :=
    congrArg (fun (x : T ⟶ Over.mk t) ↦ x.left) he.symm
  have hunit : P 1 ≅ 𝟙_ _ :=
    (Scheme.Modules.pullbackCongr he').app L ≪≫
      ((Scheme.Modules.pullbackComp T.hom e.left).app L).symm ≪≫
      (Scheme.Modules.pullback T.hom).mapIso eN ≪≫ Scheme.Modules.pullbackUnitIso T.hom
  obtain ⟨cube⟩ := Scheme.Modules.nonempty_pullback_mul_mul_tensor_iso_monoidalV2
    k t hsm hpr hgc L hL a b c
  have tail : P (b * c) ≅ P (b * c) ⊗ P 1 :=
    (ρ_ (P (b * c))).symm ≪≫ tensorIso (Iso.refl (P (b * c))) hunit.symm
  change P ((a * b) * c) ⊗ P a ⊗ P b ⊗ P c ≅
    P (a * b) ⊗ P (a * c) ⊗ P (b * c) at cube
  exact ⟨α_ (P ((a * b) * c)) (P a) (P b ⊗ P c) ≪≫ cube ≪≫
    (α_ (P (a * b)) (P (a * c)) (P (b * c))).symm ≪≫
    tensorIso (Iso.refl (P (a * b) ⊗ P (a * c))) tail⟩

private def cubeTensor_baseChange {S W : Scheme.{u}} (s : W ⟶ S) {X T : Over S}
    (L : X.left.Modules) (a b c d : T ⟶ X) :
    let F := Over.pullback s
    let L' := (Scheme.Modules.pullback (pullback.fst X.hom s)).obj L
    (Scheme.Modules.pullback (pullback.fst T.hom s)).obj (cubeTensor L a b c d) ≅
      cubeTensor L' (F.map a) (F.map b) (F.map c) (F.map d) := by
  let F := Over.pullback s
  let p := pullback.fst T.hom s
  let q := pullback.fst X.hom s
  let L' := (Scheme.Modules.pullback q).obj L
  let P (x : T ⟶ X) := (Scheme.Modules.pullback x.left).obj L
  have factor (x : T ⟶ X) : (Scheme.Modules.pullback p).obj (P x) ≅
      (Scheme.Modules.pullback (F.map x).left).obj L' := by
    have condition : (p ≫ x.left) ≫ X.hom = pullback.snd T.hom s ≫ s := by
      rw [Category.assoc, Over.w x]
      exact pullback.condition
    have hx : (F.map x).left ≫ q = p ≫ x.left :=
      show pullback.lift (p ≫ x.left) (pullback.snd T.hom s) condition ≫ q = p ≫ x.left from
        pullback.lift_fst _ _ _
    exact (Scheme.Modules.pullbackComp p x.left).app L ≪≫
      (Scheme.Modules.pullbackCongr hx.symm).app L ≪≫
      ((Scheme.Modules.pullbackComp (F.map x).left q).app L).symm
  have pair (x y : T ⟶ X) : (Scheme.Modules.pullback p).obj (P x ⊗ P y) ≅
      (Scheme.Modules.pullback (F.map x).left).obj L' ⊗
        (Scheme.Modules.pullback (F.map y).left).obj L' :=
    Scheme.Modules.pullbackTensorObjIso p (P x) (P y) ≪≫ tensorIso (factor x) (factor y)
  exact Scheme.Modules.pullbackTensorObjIso p (P a ⊗ P b) (P c ⊗ P d) ≪≫
    tensorIso (pair a b) (pair c d)

private theorem cubeTensor_geometric {S : Scheme.{u}} (A : RelativeAbelianScheme S)
    {L : A.total.left.Modules} (hL : L.IsInvertible) {T : Over S} (a b c : T ⟶ A.total)
    (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ S) :
    letI := A.group
    let F := Scheme.Modules.pullback (pullback.fst T.hom s)
    Nonempty (F.obj (cubeTensor L ((a * b) * c) a b c) ≅
      F.obj (cubeTensor L (a * b) (a * c) (b * c) 1)) := by
  letI := A.group
  letI := A.commutative
  let A' := b1_baseChange A s
  let t := pullback.snd A.total.hom s
  letI : GrpObj (Over.mk t) := A'.group
  letI : IsCommMonObj (Over.mk t) := A'.commutative
  let G := Over.pullback s
  let L' := (Scheme.Modules.pullback (pullback.fst A.total.hom s)).obj L
  have hsm : Smooth t := A'.smooth
  have hpr : IsProper t := A'.proper
  haveI : GeometricallyIntegral t := A'.geometricallyIntegral
  have hgc := GeometricallyIrreducible.geometricallyConnected t
  obtain ⟨cube⟩ := cubeTensor_iso_over_field k t hsm hpr hgc
    (L := L') (hL.pullback _) (G.map a) (G.map b) (G.map c)
  let e₁ := cubeTensor_baseChange s L ((a * b) * c) a b c
  let e₂ := cubeTensor_baseChange s L (a * b) (a * c) (b * c) 1
  simp only [G, Functor.map_mul, Functor.map_one] at e₁ e₂
  exact ⟨e₁ ≪≫ cube ≪≫ e₂.symm⟩

private theorem cubeTensor_iso_on_noetherian {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : RelativeAbelianScheme (Spec (CommRingCat.of R))) {L : A.total.left.Modules}
    (hL : L.IsInvertible) :
    letI := A.group
    let U := (A.total ⨯ A.total) ⨯ A.total
    let x : U ⟶ A.total := prod.fst ≫ prod.fst
    let y : U ⟶ A.total := prod.fst ≫ prod.snd
    let z : U ⟶ A.total := prod.snd
    Nonempty (cubeTensor L ((x * y) * z) x y z ≅ cubeTensor L (x * y) (x * z) (y * z) 1) := by
  letI := A.group
  let U := (A.total ⨯ A.total) ⨯ A.total
  let x : U ⟶ A.total := prod.fst ≫ prod.fst
  let y : U ⟶ A.total := prod.fst ≫ prod.snd
  let z : U ⟶ A.total := prod.snd
  let M := cubeTensor L ((x * y) * z) x y z
  let N := cubeTensor L (x * y) (x * z) (y * z) 1
  have hN : N.IsInvertible := cubeTensor_invertible hL (x * y) (x * z) (y * z) 1
  obtain ⟨N', hN', ⟨ev⟩⟩ := hN.exists_tensor_inverse_monoidalV2
  let D := M ⊗ N'
  have hM : M.IsInvertible := cubeTensor_invertible hL ((x * y) * z) x y z
  have hD : D.IsInvertible := hM.tensor_monoidalV2 hN'
  have geometric (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) :
      Nonempty ((Scheme.Modules.pullback (pullback.fst U.hom s)).obj D ≅ 𝟙_ _) := by
    let p := pullback.fst U.hom s
    let F := Scheme.Modules.pullback p
    obtain ⟨cube⟩ := cubeTensor_geometric A hL x y z k s
    exact ⟨Scheme.Modules.pullbackTensorObjIso p M N' ≪≫ tensorIso cube (Iso.refl (F.obj N')) ≪≫
      (Scheme.Modules.pullbackTensorObjIso p N N').symm ≪≫ F.mapIso ev ≪≫
      Scheme.Modules.pullbackUnitIso p⟩
  have restrict (v : A.total ⟶ U) (e :
      cubeTensor L (v ≫ ((x * y) * z)) (v ≫ x) (v ≫ y) (v ≫ z) ≅
        cubeTensor L (v ≫ (x * y)) (v ≫ (x * z)) (v ≫ (y * z)) (v ≫ 1)) :
      Nonempty ((Scheme.Modules.pullback v.left).obj D ≅ 𝟙_ _) := by
    let p := v.left
    let F := Scheme.Modules.pullback p
    have sides : F.obj M ≅ F.obj N :=
      cubeTensor_pullback L v ((x * y) * z) x y z ≪≫ e ≪≫
        (cubeTensor_pullback L v (x * y) (x * z) (y * z) 1).symm
    exact ⟨Scheme.Modules.pullbackTensorObjIso p M N' ≪≫ tensorIso sides (Iso.refl (F.obj N')) ≪≫
      (Scheme.Modules.pullbackTensorObjIso p N N').symm ≪≫ F.mapIso ev ≪≫
      Scheme.Modules.pullbackUnitIso p⟩
  let i₁ : A.total ⟶ U := prod.lift (prod.lift (𝟙 A.total) 1) 1
  let i₂ : A.total ⟶ U := prod.lift (prod.lift 1 (𝟙 A.total)) 1
  let i₃ : A.total ⟶ U := prod.lift (prod.lift 1 1) (𝟙 A.total)
  have axis₁ : Nonempty ((Scheme.Modules.pullback i₁.left).obj D ≅ 𝟙_ _) := by
    apply restrict i₁
    simp only [MonObj.comp_mul, MonObj.comp_one, i₁, x, y, z, Category.assoc,
      prod.lift_fst_assoc, prod.lift_fst, prod.lift_snd, mul_one, one_mul]
    exact Iso.refl _
  have axis₂ : Nonempty ((Scheme.Modules.pullback i₂.left).obj D ≅ 𝟙_ _) := by
    apply restrict i₂
    simp only [MonObj.comp_mul, MonObj.comp_one, i₂, x, y, z, Category.assoc,
      prod.lift_fst_assoc, prod.lift_fst, prod.lift_snd, mul_one, one_mul]
    exact Iso.refl _
  have axis₃ : Nonempty ((Scheme.Modules.pullback i₃.left).obj D ≅ 𝟙_ _) := by
    apply restrict i₃
    simp only [MonObj.comp_mul, MonObj.comp_one, i₃, x, y, z, Category.assoc,
      prod.lift_fst_assoc, prod.lift_fst, prod.lift_snd, mul_one, one_mul, cubeTensor]
    exact β_ _ _
  have reduced := cubeLine_trivial_on_noetherian_reduction A D hD axis₁ geometric
  obtain ⟨trivial⟩ := cubeLine_trivial_of_nilpotent_reduction A D hD ⟨axis₁, axis₂, axis₃⟩
    (nilradical R) (IsNoetherianRing.isNilpotent_nilradical R) reduced
  exact ⟨(ρ_ M).symm ≪≫ tensorIso (Iso.refl M) ev.symm ≪≫
    tensorIso (Iso.refl M) (β_ N N') ≪≫ (α_ M N' N).symm ≪≫
    tensorIso trivial (Iso.refl N) ≪≫ λ_ N⟩

public theorem relative_cube_aux {S : Scheme.{u}} (A : RelativeAbelianScheme S) (L : A.total.left.Modules)
    (hL : L.IsInvertible) (T : Over S) (a b c : T ⟶ A.total) :
    letI := A.group
    let P (x : T ⟶ A.total) := (Scheme.Modules.pullback x.left).obj L
    Nonempty ((((P ((a * b) * c) ⊗ P a) ⊗ (P b ⊗ P c))) ≅
      ((P (a * b) ⊗ P (a * c)) ⊗ (P (b * c) ⊗ P 1))) := by
  letI := A.group
  let U := (A.total ⨯ A.total) ⨯ A.total
  let x : U ⟶ A.total := prod.fst ≫ prod.fst
  let y : U ⟶ A.total := prod.fst ≫ prod.snd
  let z : U ⟶ A.total := prod.snd
  let M := cubeTensor L ((x * y) * z) x y z
  let N := cubeTensor L (x * y) (x * z) (y * z) 1
  have hN : N.IsInvertible := cubeTensor_invertible hL (x * y) (x * z) (y * z) 1
  have hM : M.IsInvertible := cubeTensor_invertible hL ((x * y) * z) x y z
  let B := Over.mk (𝟙 S)
  let e : B ⟶ U := prod.lift (prod.lift 1 1) 1
  have rigid : Nonempty ((Scheme.Modules.pullback e.left).obj M ≅
      (Scheme.Modules.pullback e.left).obj N) := by
    have left := cubeTensor_pullback L e ((x * y) * z) x y z
    have right := cubeTensor_pullback L e (x * y) (x * z) (y * z) 1
    simp only [MonObj.comp_mul, MonObj.comp_one, e, x, y, z, Category.assoc,
      prod.lift_fst_assoc, prod.lift_fst, prod.lift_snd, one_mul] at left right
    exact ⟨left ≪≫ right.symm⟩
  have localIso : Scheme.Modules.LocallyIsoOver U.hom M N := by
    intro s
    obtain ⟨_, ⟨V, hV, rfl⟩, hs, _⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
      (show s ∈ ((⊤ : S.Opens) : Set S) from trivial) (⊤ : S.Opens).isOpen
    obtain ⟨R₀, ring₀, noeth₀, _σ, A₀, L₀, hL₀, p, _hp, ⟨left⟩, ⟨right⟩⟩ :=
      exists_noetherian_cube_model_on_affine A hL V hV
    letI := ring₀
    letI := noeth₀
    obtain ⟨cube₀⟩ := cubeTensor_iso_on_noetherian A₀ hL₀
    exact ⟨V, hs, ⟨left ≪≫ (Scheme.Modules.pullback p).mapIso cube₀ ≪≫ right.symm⟩⟩
  obtain ⟨cube⟩ := cubeLines_iso_of_locallyIsoOver A M N hM hN rigid localIso
  let v : T ⟶ U := prod.lift (prod.lift a b) c
  have hx : v ≫ x = a := by simp [v, x]
  have hy : v ≫ y = b := by simp [v, y]
  have hz : v ≫ z = c := by simp [v, z]
  let e₁ := cubeTensor_pullback L v ((x * y) * z) x y z
  let e₂ := cubeTensor_pullback L v (x * y) (x * z) (y * z) 1
  simp only [MonObj.comp_mul, MonObj.comp_one, hx, hy, hz] at e₁ e₂
  exact ⟨e₁.symm ≪≫ (Scheme.Modules.pullback v.left).mapIso cube ≪≫ e₂⟩

private theorem locallyIso_tensor_pullback {X T : Scheme.{u}} (q : X ⟶ T)
    (M : X.Modules) (N : T.Modules) (hN : N.IsInvertible) :
    Scheme.Modules.LocallyIsoOver q (M ⊗ (Scheme.Modules.pullback q).obj N) M := by
  intro t
  obtain ⟨U, ht, ⟨e⟩⟩ := hN.exists_trivialization t
  let j := (q ⁻¹ᵁ U).ι
  let r := q ∣_ U
  let F := Scheme.Modules.pullback j
  have trivialization : F.obj ((Scheme.Modules.pullback q).obj N) ≅ 𝟙_ _ :=
    (Scheme.Modules.pullbackComp j q).app N ≪≫
      (Scheme.Modules.pullbackCongr (morphismRestrict_ι q U).symm).app N ≪≫
      ((Scheme.Modules.pullbackComp r U.ι).app N).symm ≪≫
      (Scheme.Modules.pullback r).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso r
  exact ⟨U, ht, ⟨Scheme.Modules.pullbackTensorObjIso j M _ ≪≫
    tensorIso (Iso.refl (F.obj M)) trivialization ≪≫ ρ_ (F.obj M)⟩⟩

public theorem relative_square_aux {S : Scheme.{u}} (A : RelativeAbelianScheme S) (L : A.total.left.Modules)
    (hL : L.IsInvertible) (T : Over S) (x y : T ⟶ A.total) :
    letI := A.group
    let E (z : T ⟶ A.total) := (Scheme.Modules.pullback (translateAlong z)).obj L
    let P := (Scheme.Modules.pullback (pullback.fst A.total.hom T.hom)).obj L
    Scheme.Modules.LocallyIsoOver (pullback.snd A.total.hom T.hom) (E (x * y) ⊗ P) (E x ⊗ E y) := by
  letI := A.group
  let q := pullback.snd A.total.hom T.hom
  let V := Over.mk (q ≫ T.hom)
  let v : V ⟶ T := Over.homMk q rfl
  let a : V ⟶ A.total := Over.homMk (pullback.fst A.total.hom T.hom) pullback.condition
  let R (z : V ⟶ A.total) := (Scheme.Modules.pullback z.left).obj L
  let E (z : T ⟶ A.total) := (Scheme.Modules.pullback (translateAlong z)).obj L
  let P := R a
  let B (z : T ⟶ A.total) := R (v ≫ z)
  let N (z : T ⟶ A.total) := (Scheme.Modules.pullback z.left).obj L
  change Scheme.Modules.LocallyIsoOver q (E (x * y) ⊗ P) (E x ⊗ E y)
  obtain ⟨cube⟩ := relative_cube_aux A L hL V a (v ≫ x) (v ≫ y)
  change ((R ((a * (v ≫ x)) * (v ≫ y)) ⊗ P) ⊗ (B x ⊗ B y)) ≅
    ((E x ⊗ E y) ⊗ (R ((v ≫ x) * (v ≫ y)) ⊗ R 1)) at cube
  have hmul : v ≫ (x * y) = (v ≫ x) * (v ≫ y) := MonObj.comp_mul v x y
  have htrans : (a * (v ≫ x)) * (v ≫ y) = a * (v ≫ (x * y)) :=
    (mul_assoc _ _ _).trans (congrArg (a * ·) hmul.symm)
  have hxy : ((E (x * y) ⊗ P) ⊗ (B x ⊗ B y)) ≅
      ((E x ⊗ E y) ⊗ (B (x * y) ⊗ B 1)) := by
    rw [htrans, ← hmul, ← MonObj.comp_one v] at cube
    exact cube
  have drop (M : V.left.Modules) (z w : T ⟶ A.total) :
      Scheme.Modules.LocallyIsoOver q (M ⊗ (B z ⊗ B w)) M := by
    have pair : (Scheme.Modules.pullback q).obj (N z ⊗ N w) ≅ B z ⊗ B w :=
      Scheme.Modules.pullbackTensorObjIso q (N z) (N w) ≪≫
        tensorIso ((Scheme.Modules.pullbackComp q z.left).app L)
          ((Scheme.Modules.pullbackComp q w.left).app L)
    have hN : (N z ⊗ N w).IsInvertible :=
      Scheme.Modules.IsInvertible.tensor_monoidalV2 (hL.pullback z.left) (hL.pullback w.left)
    exact (Scheme.Modules.LocallyIsoOver.of_iso q
      (tensorIso (Iso.refl M) pair.symm)).trans (locallyIso_tensor_pullback q M _ hN)
  exact (drop (E (x * y) ⊗ P) x y).symm.trans
    ((Scheme.Modules.LocallyIsoOver.of_iso q hxy).trans (drop (E x ⊗ E y) (x * y) 1))

#print axioms cubeTensor
#print axioms cubeTensor_invertible
#print axioms cubeTensor_pullback
#print axioms cubeTensor_iso_over_field
#print axioms cubeTensor_baseChange
#print axioms cubeTensor_geometric
#print axioms relative_cube_aux
#print axioms locallyIso_tensor_pullback
#print axioms relative_square_aux

end HodgeLean.Foundations.Library.Families.RelativeAbelianPolarization

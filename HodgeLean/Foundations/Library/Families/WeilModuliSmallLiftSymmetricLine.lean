module

public import HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetricGroup
public import HodgeLean.Foundations.Library.Families.WeilModuliU2LSteps
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_bijective_specIso_inv_comp_appTop_of_isPullback
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_pullback_glueOfCocycle_iso
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_isInvertible_glueOfCocycle
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_mul
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Descent.GlueOfCocycleFrameIso
public import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorFrames

/-! # Symmetrization of the presenting line on a Weil small lift -/

@[expose] public section

open AlgebraicGeometry CategoryTheory GoodReductionJacobian NeronModelInfra
open scoped MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetricLine

private theorem iso_of_locIsoOnLocalBase {R : Type} [CommRing R] [IsLocalRing R]
    {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} {M N : A.Modules}
    (h : Polarisation.LocIsoOnBase f M N) : Nonempty (M ≅ N) := by
  obtain ⟨U, hU, ⟨e⟩⟩ := h (IsLocalRing.closedPoint R)
  have htop : f ⁻¹ᵁ U = ⊤ :=
    (IsLocalRing.closed_point_mem_iff (R := R)).mp hU ▸ (TopologicalSpace.Opens.map_top f.base)
  let j := (f ⁻¹ᵁ U).ι
  let r := A.topIso.inv ≫ (A.isoOfEq htop).inv
  have hr : r ≫ j = 𝟙 A := by
    simp only [r, j, Category.assoc, Scheme.isoOfEq_inv_ι, Scheme.toIso_inv_ι]
  let compare (P : A.Modules) : (Scheme.Modules.pullback r).obj
      ((Scheme.Modules.pullback j).obj P) ≅ P :=
    (Scheme.Modules.pullbackComp r j).app P ≪≫
      (Scheme.Modules.pullbackCongr hr).app P ≪≫ (Scheme.Modules.pullbackId A).app P
  exact ⟨(compare M).symm ≪≫ (Scheme.Modules.pullback r).mapIso e ≪≫ compare N⟩

private theorem negMor_involutive {R : Type} [CommRing R] {A : Scheme.{0}}
    {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f) :
    Polarisation.negMor f L ≫ Polarisation.negMor f L = 𝟙 A := by
  let i := Polarisation.negMor f L
  letI := L.pointGroup f
  let F : SchemeHomOver f f →* SchemeHomOver f f :=
    MonoidHom.mk' (GoodReductionJacobian.schemeHomOverComp i (Polarisation.negMor_over f L))
      (fun a b => L.mul_natural f f i (Polarisation.negMor_over f L) a b)
  have hF : F (Polarisation.idPt f) = (Polarisation.idPt f)⁻¹ := by
    apply Subtype.ext
    change i ≫ 𝟙 A = i
    exact Category.comp_id _
  have hi := map_inv F (Polarisation.idPt f)
  rw [hF, inv_inv] at hi
  exact congrArg Subtype.val hi

private theorem reduction_inversion_iso {g d n : ℕ} {R T : Type}
    [CommRing R] [CommRing T] [IsLocalRing T] (π : R →+* T)
    (X : PolarisedAbelianScheme g d n T) (hsym : Polarisation.IsSymmetric X.f X.L X.pol)
    {Y : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of R)} {c : X.A ⟶ Y}
    (L : RelativeGroupLaw R f) (hgroup : WeilModuli.IsGroupPullback π L X.L c)
    (P : Y.Modules) (e : (Scheme.Modules.pullback c).obj P ≅ X.pol) :
    Nonempty ((Scheme.Modules.pullback c).obj
      ((Scheme.Modules.pullback (Polarisation.negMor f L)).obj P) ≅
        (Scheme.Modules.pullback c).obj P) := by
  let i := Polarisation.negMor f L
  let i₀ := Polarisation.negMor X.f X.L
  have hc : i₀ ≫ c = c ≫ i := WeilModuliU2LSteps.negMor_comp_of_isGroupPullback π L X.L hgroup
  obtain ⟨σ⟩ := iso_of_locIsoOnLocalBase hsym
  exact ⟨(Scheme.Modules.pullbackComp c i).app P ≪≫
    (Scheme.Modules.pullbackCongr hc.symm).app P ≪≫
    ((Scheme.Modules.pullbackComp i₀ c).app P).symm ≪≫
    (Scheme.Modules.pullback i₀).mapIso e ≪≫ σ ≪≫ e.symm⟩

/-- An invertible line whose reduction is fixed by inversion can be symmetrized
using existence and uniqueness up to isomorphism of a tensor-square root with prescribed reduction. -/
theorem exists_symmetric_lift_of_tensor_square_roots {g d n : ℕ} {R T : Type}
    [CommRing R] [CommRing T] [IsLocalRing T] (π : R →+* T)
    (X : PolarisedAbelianScheme g d n T) (hsym : Polarisation.IsSymmetric X.f X.L X.pol)
    {Y : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of R)} {c : X.A ⟶ Y}
    (L : RelativeGroupLaw R f) (hgroup : WeilModuli.IsGroupPullback π L X.L c)
    (P : Y.Modules) (hP : Scheme.Modules.IsInvertible P)
    (hline : Nonempty ((Scheme.Modules.pullback c).obj P ≅ X.pol))
    (liftRoot : ∀ (N : Y.Modules), Scheme.Modules.IsInvertible N →
      Nonempty ((Scheme.Modules.pullback c).obj N ≅ X.pol ⊗ X.pol) →
        ∃ M : Y.Modules, Scheme.Modules.IsInvertible M ∧
          Nonempty ((Scheme.Modules.pullback c).obj M ≅ X.pol) ∧ Nonempty (M ⊗ M ≅ N))
    (uniqueRoot : ∀ (M M' : Y.Modules), Scheme.Modules.IsInvertible M →
      Scheme.Modules.IsInvertible M' →
        Nonempty ((Scheme.Modules.pullback c).obj M ≅ (Scheme.Modules.pullback c).obj M') →
        Nonempty (M ⊗ M ≅ M' ⊗ M') → Nonempty (M ≅ M')) :
    ∃ M : Y.Modules, Scheme.Modules.IsInvertible M ∧ Polarisation.IsSymmetric f L M ∧
      Nonempty ((Scheme.Modules.pullback c).obj M ≅ X.pol) := by
  let i := Polarisation.negMor f L
  let F := Scheme.Modules.pullback i
  let N := P ⊗ F.obj P
  have hi : i ≫ i = 𝟙 Y := negMor_involutive L
  have hN : Scheme.Modules.IsInvertible N := hP.tensor_monoidalV2 (hP.pullback i)
  obtain ⟨e⟩ := hline
  obtain ⟨e'⟩ := reduction_inversion_iso π X hsym L hgroup P e
  have hN₀ : Nonempty ((Scheme.Modules.pullback c).obj N ≅ X.pol ⊗ X.pol) :=
    ⟨Scheme.Modules.pullbackTensorObjIso c P (F.obj P) ≪≫
      MonoidalCategory.tensorIso e (e' ≪≫ e)⟩
  obtain ⟨M, hM, hM₀, ⟨b⟩⟩ := liftRoot N hN hN₀
  have hFF : F.obj (F.obj P) ≅ P :=
    (Scheme.Modules.pullbackComp i i).app P ≪≫ (Scheme.Modules.pullbackCongr hi).app P ≪≫
      (Scheme.Modules.pullbackId Y).app P
  have hFN : F.obj N ≅ N :=
    Scheme.Modules.pullbackTensorObjIso i P (F.obj P) ≪≫
      MonoidalCategory.tensorIso (Iso.refl (F.obj P)) hFF ≪≫ (β_ (F.obj P) P)
  have hMsq : Nonempty (F.obj M ⊗ F.obj M ≅ M ⊗ M) :=
    ⟨(Scheme.Modules.pullbackTensorObjIso i M M).symm ≪≫ F.mapIso b ≪≫ hFN ≪≫ b.symm⟩
  obtain ⟨eM₀⟩ := hM₀
  obtain ⟨s⟩ := uniqueRoot (F.obj M) M (hM.pullback i) hM
    (reduction_inversion_iso π X hsym L hgroup M eM₀) hMsq
  refine ⟨M, hM, ?_, ⟨eM₀⟩⟩
  intro _
  exact ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso s⟩⟩

#print axioms exists_symmetric_lift_of_tensor_square_roots

/-- Global units on the reduction of an abelian scheme lift across the base
extension, since the units on the reduction come from its affine base. -/
theorem globalUnits_surjective_of_base_pullback {R T : Type} [CommRing R] [IsLocalRing R]
    [CommRing T] [Nontrivial T] (π : R →+* T) (hπ : Function.Surjective π)
    {A Y : Scheme.{0}} {f₀ : A ⟶ Spec (CommRingCat.of T)}
    (hA : AbelianSchemePropertyBundle T f₀) {f : Y ⟶ Spec (CommRingCat.of R)}
    {c : A ⟶ Y} (hpb : IsPullback c f₀ f (Spec.map (CommRingCat.ofHom π))) :
    Function.Surjective (Units.map c.appTop.hom.toMonoidHom) := by
  let b₀ := (Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫ f₀.appTop
  let b := (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop
  have hb₀ : Function.Bijective b₀.hom :=
    hA.bijective_specIso_inv_comp_appTop_of_isPullback (RingHom.id T) f₀ (𝟙 A) (by
      rw [CommRingCat.ofHom_id, Spec.map_id]
      exact IsPullback.of_id_fst)
  let e₀ : T ≃+* Γ(A, ⊤) := RingEquiv.ofBijective b₀.hom hb₀
  have hc : b ≫ c.appTop = CommRingCat.ofHom π ≫ b₀ := by
    calc
      b ≫ c.appTop = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (c ≫ f).appTop := by
        rw [Scheme.Hom.comp_appTop]
        exact Category.assoc _ _ _
      _ = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
          ((Spec.map (CommRingCat.ofHom π)).appTop ≫ f₀.appTop) := by
        rw [hpb.w, Scheme.Hom.comp_appTop]
      _ = CommRingCat.ofHom π ≫ b₀ := by
        rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  intro u
  let u₀ : Tˣ := Units.map e₀.symm.toMonoidHom u
  obtain ⟨v, hv⟩ := IsLocalRing.surjective_units_map_of_local_ringHom π hπ
    (IsLocalHom.of_surjective π hπ) u₀
  refine ⟨Units.map b.hom.toMonoidHom v, ?_⟩
  apply Units.ext
  have hv' : π (v : R) = (u₀ : T) := congrArg Units.val hv
  have hh := CategoryTheory.ConcreteCategory.congr_hom hc (v : R)
  rw [CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.ConcreteCategory.comp_apply]
    at hh
  change c.appTop (b (v : R)) = (u : Γ(A, ⊤))
  change c.appTop (b (v : R)) = b₀ (π (v : R)) at hh
  rw [hh, hv']
  exact e₀.apply_symm_apply _

#print axioms globalUnits_surjective_of_base_pullback

/-- A transition cocycle congruent to one across a square-zero immersion has a
square-root cocycle congruent to one across that same immersion.
Source: Stacks Project, Lemma 37.4.1 (Tag 0C6R, checked against source), the
identification of the multiplicative kernel with the additive ideal. -/
theorem exists_cocycle_square_root_of_square_zero {X Y : Scheme.{0}} (c : X ⟶ Y)
    {I : Type} {U : I → Y.Opens} (D : Scheme.Modules.UnitCocycle U)
    (hker : ∀ V : Y.Opens, RingHom.ker (c.app V).hom ^ 2 = ⊥)
    (hhalf : ∃ b : Γ(Y, ⊤), 2 * b = 1)
    (hD : ∀ i j, (c.app (U i ⊓ U j)).hom (D.u i j) = 1) :
    ∃ Q : Scheme.Modules.UnitCocycle U,
      (∀ i j, (c.app (U i ⊓ U j)).hom (Q.u i j) = 1) ∧
        ∀ i j, Q.u i j ^ 2 = D.u i j := by
  classical
  obtain ⟨b, hb⟩ := hhalf
  let r {V W : Y.Opens} (h : V ≤ W) : Γ(Y, W) →+* Γ(Y, V) :=
    (Y.presheaf.map (homOfLE h).op).hom
  let a (V : Y.Opens) : Γ(Y, V) := r (le_top : V ≤ ⊤) b
  let q {V : Y.Opens} (z : Γ(Y, V)) := 1 + a V * (z - 1)
  have ha (V : Y.Opens) : 2 * a V = 1 := by
    simpa only [map_mul, map_ofNat, map_one, a] using congrArg (r (le_top : V ≤ ⊤)) hb
  have hmul (V : Y.Opens) (x y : Γ(Y, V))
      (hx : (c.app V).hom x = 1) (hy : (c.app V).hom y = 1) :
      (x - 1) * (y - 1) = 0 := by
    have hx₀ : x - 1 ∈ RingHom.ker (c.app V).hom := by
      rw [RingHom.mem_ker, map_sub, hx, map_one, sub_self]
    have hy₀ : y - 1 ∈ RingHom.ker (c.app V).hom := by
      rw [RingHom.mem_ker, map_sub, hy, map_one, sub_self]
    have hz := Ideal.mul_mem_mul hx₀ hy₀
    rw [← pow_two, hker V, Submodule.mem_bot] at hz
    exact hz
  have hres {V W : Y.Opens} (h : V ≤ W) (z : Γ(Y, W)) :
      r h (q z) = q (r h z) := by
    have h' : r h (a W) = a V := Scheme.Modules.GlueOfCocycle.rO_rO le_top h b
    simp only [q, map_add, map_one, map_mul, map_sub, h']
  have hred {V W : Y.Opens} (h : V ≤ W) (z : Γ(Y, W))
      (hz : (c.app W).hom z = 1) : (c.app V).hom (r h z) = 1 := by
    have hcomm := CategoryTheory.ConcreteCategory.congr_hom (c.naturality (homOfLE h).op) z
    rw [CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.ConcreteCategory.comp_apply]
      at hcomm
    rw [show (c.app V).hom (r h z) = _ from hcomm, hz, map_one]
  let Q : Scheme.Modules.UnitCocycle U :=
    { u := fun i j => q (D.u i j)
      refl := by
        intro i
        simp only [q, D.refl, sub_self, mul_zero, add_zero]
      cocycle := by
        intro i j k
        let V := U i ⊓ U j ⊓ U k
        let hij : V ≤ U i ⊓ U j := inf_le_left
        let hjk : V ≤ U j ⊓ U k :=
          le_inf (inf_le_left.trans inf_le_right) inf_le_right
        let hik : V ≤ U i ⊓ U k :=
          le_inf (inf_le_left.trans inf_le_left) inf_le_right
        let x := r hij (D.u i j)
        let y := r hjk (D.u j k)
        change r hij (q (D.u i j)) * r hjk (q (D.u j k)) = r hik (q (D.u i k))
        rw [hres, hres, hres, ← D.cocycle_le i j k hij hjk hik]
        change q x * q y = q (x * y)
        have hxy := hmul V x y (hred hij _ (hD i j)) (hred hjk _ (hD j k))
        calc
          q x * q y = q (x * y) + (a V ^ 2 - a V) * ((x - 1) * (y - 1)) := by
            dsimp only [q]
            ring
          _ = q (x * y) := by rw [hxy, mul_zero, add_zero] }
  refine ⟨Q, ?_, ?_⟩
  · intro i j
    simp only [Q, q, map_add, map_one, map_mul, map_sub, hD, sub_self, mul_zero, add_zero]
  · intro i j
    let V := U i ⊓ U j
    let z := D.u i j
    have hzz : (z - 1) ^ 2 = 0 := by
      rw [pow_two]
      exact hmul V z z (hD i j) (hD i j)
    change (1 + a V * (z - 1)) ^ 2 = z
    calc
      _ = 1 + (2 * a V) * (z - 1) + (a V) ^ 2 * (z - 1) ^ 2 := by ring
      _ = z := by
        rw [ha, hzz, mul_zero, add_zero, one_mul]
        ring

#print axioms exists_cocycle_square_root_of_square_zero

/-- The kernel of the scheme reduction in a pullback of a square-zero
surjective ring map is a square-zero ideal sheaf. -/
theorem closedImmersion_and_square_zero_ker {R T : Type} [CommRing R] [CommRing T]
    (π : R →+* T) (hπ : Function.Surjective π) (hk : RingHom.ker π ^ 2 = ⊥)
    {X Y : Scheme.{0}} {f₀ : X ⟶ Spec (CommRingCat.of T)}
    {f : Y ⟶ Spec (CommRingCat.of R)} {c : X ⟶ Y}
    (hpb : IsPullback c f₀ f (Spec.map (CommRingCat.ofHom π))) :
    IsClosedImmersion c ∧ c.ker * c.ker = ⊥ := by
  let σ := Spec.map (CommRingCat.ofHom π)
  letI : IsClosedImmersion σ := IsClosedImmersion.spec_of_surjective _ hπ
  have hc := isHomeomorph_of_isPullback_of_surjective_of_isNilpotent_ker π hπ ⟨2, hk⟩ f f₀ c hpb
  have hσ : σ.ker * σ.ker = ⊥ := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Scheme.IdealSheafData.ideal_bot,
      Pi.bot_apply, Scheme.Hom.ker_apply]
    change RingHom.ker σ.appTop.hom * RingHom.ker σ.appTop.hom = ⊥
    let e := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
    have hmap (x : Γ(Spec (CommRingCat.of R), ⊤))
        (hx : x ∈ RingHom.ker σ.appTop.hom) : e x ∈ RingHom.ker π := by
      have h := CategoryTheory.ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom π)) x
      change (Scheme.ΓSpecIso (CommRingCat.of T)).hom (σ.appTop x) = π (e x) at h
      change π (e x) = 0
      rw [← h, RingHom.mem_ker.mp hx, map_zero]
    refine le_antisymm (Ideal.mul_le.mpr fun x hx y hy ↦ Ideal.mem_bot.mpr ?_) bot_le
    apply e.injective
    rw [map_mul, map_zero]
    have hxy := Ideal.mul_mem_mul (hmap x hx) (hmap y hy)
    rw [← pow_two, hk, Submodule.mem_bot] at hxy
    exact hxy
  have hker : c.ker = σ.ker.comap f := by
    rw [← hpb.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  refine ⟨hc.1, ?_⟩
  rw [hker, ← HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul,
    hσ, Scheme.IdealSheafData.comap_bot]

#print axioms closedImmersion_and_square_zero_ker

/-- Halving a normalized transition cocycle constructs a line with trivial reduction
whose tensor square is the line defined by the original cocycle.
Source: Stacks Project, Lemma 37.4.1 (Tag 0C6R, checked against source). -/
theorem exists_trivial_reduction_tensor_square_root_of_glued_cocycle
    {X Y : Scheme.{0}} (c : X ⟶ Y) {I : Type} {U : I → Y.Opens} (hU : ⨆ i, U i = ⊤)
    (D : Scheme.Modules.UnitCocycle U)
    (hker : ∀ V : Y.Opens, RingHom.ker (c.app V).hom ^ 2 = ⊥)
    (hhalf : ∃ b : Γ(Y, ⊤), 2 * b = 1)
    (hD : ∀ i j, (c.app (U i ⊓ U j)).hom (D.u i j) = 1) :
    ∃ Q : Y.Modules, Scheme.Modules.IsInvertible Q ∧
      Nonempty ((Scheme.Modules.pullback c).obj Q ≅ 𝟙_ X.Modules) ∧
      Nonempty (Q ⊗ Q ≅ Scheme.Modules.glueOfCocycle D) := by
  obtain ⟨Q, hQ, hQsq⟩ := exists_cocycle_square_root_of_square_zero c D hker hhalf hD
  refine ⟨Scheme.Modules.glueOfCocycle Q, Scheme.Modules.isInvertible_glueOfCocycle hU Q, ?_, ?_⟩
  · obtain ⟨p, _⟩ := Scheme.Modules.exists_pullback_glueOfCocycle_iso c hU Q
    obtain ⟨e, _⟩ := Scheme.Modules.exists_iso_glueOfCocycle_app_eq_glueFrame
      (c.iSup_preimage_eq_top hU) (Q.comap c)
      (fun i => Scheme.Modules.unitSection (c ⁻¹ᵁ U i))
      (fun i => Scheme.Modules.isFrameOn_unitSection (c ⁻¹ᵁ U i)) (by
        intro i j
        rw [Scheme.Modules.map_unitSection, Scheme.Modules.map_unitSection,
          show (Q.comap c).u i j = 1 from hQ i j, one_smul])
    exact ⟨p ≪≫ e.symm⟩
  · let s (i : I) := Scheme.Modules.glueFrame Q i
    obtain ⟨e, _⟩ := Scheme.Modules.exists_iso_glueOfCocycle_app_eq_glueFrame hU D
      (fun i => Scheme.Modules.tensorSections (s i) (s i))
      (fun i => (Scheme.Modules.isFrameOn_glueFrame Q i).tensorSections_monoidalV2
        (Scheme.Modules.isFrameOn_glueFrame Q i)) (by
        intro i j
        simp only [s, Scheme.Modules.map_tensorSections, Scheme.Modules.map_glueFrame_eq_smul,
          Scheme.Modules.tensorSections_smul_left, Scheme.Modules.tensorSections_smul_right,
          smul_smul, ← pow_two, hQsq])
    exact ⟨e⟩

#print axioms exists_trivial_reduction_tensor_square_root_of_glued_cocycle

end HodgeLean.Foundations.Library.Families.WeilModuliSmallLiftSymmetricLine

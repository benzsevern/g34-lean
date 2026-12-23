module

public import HodgeLean.Foundations.Library.Families.AbelianDeformRosatiDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformLine
import HodgeLean.Foundations.Library.Families.AbelianDeformLineTensor
import HodgeLean.Foundations.Library.Families.ComplexRosatiSlice
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_exists_iso_glueOfCocycle_app_eq_glueFrame
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsFrameOn_pullbackLocalSection
import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_ev_app_tensorUnit
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.PullbackMonoidal
import HodgeLean.Ported.NYLL.SchemeTheory.Modules.Tensor.TensorFrames
import Mathlib.Tactic.Module

/-! Bodies for the Mumford obstruction comparison and Rosati constraint. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformRosati

open AbelianDeformCohomology (structureCech)
open AbelianDeformLine (IdealCechPullback idealCech)

universe u

open AbelianDeformLine (LiftedTransitions)

section CocycleHelpers

open Scheme.Modules.GlueOfCocycle (rO)

/-- The preimage of a pair of charts contains the intersection of the refining charts. -/
private theorem pullMul_le {X X' : Scheme.{u}} {ι ι' : Type u}
    {W : ι → X.Opens} {V : ι' → X'.Opens} {f₀ : X' ⟶ X} {c : ι' → ι}
    (hVW : ∀ a, V a ≤ f₀ ⁻¹ᵁ W (c a)) (a b : ι') :
    V a ⊓ V b ≤ f₀ ⁻¹ᵁ (W (c a) ⊓ W (c b)) := by
  rw [Scheme.Hom.preimage_inf]
  exact inf_le_inf (hVW a) (hVW b)

/-- Pulled-back transitions on a refining cover, multiplied by a second cocycle. -/
private def pullMul {X X' : Scheme.{u}} {ι ι' : Type u}
    {W : ι → X.Opens} {V : ι' → X'.Opens} (f₀ : X' ⟶ X) (c : ι' → ι)
    (hVW : ∀ a, V a ≤ f₀ ⁻¹ᵁ W (c a))
    (g : Scheme.Modules.UnitCocycle W) (h : Scheme.Modules.UnitCocycle V) :
    Scheme.Modules.UnitCocycle V where
  u a b := (f₀.appLE (W (c a) ⊓ W (c b)) (V a ⊓ V b) (pullMul_le hVW a b)).hom
    (g.u (c a) (c b)) * h.u a b
  refl a := by rw [g.refl, map_one, h.refl, one_mul]
  cocycle a b d := by
    have hTZ : V a ⊓ V b ⊓ V d ≤ f₀ ⁻¹ᵁ (W (c a) ⊓ W (c b) ⊓ W (c d)) := by
      rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf]
      exact inf_le_inf (inf_le_inf (hVW a) (hVW b)) (hVW d)
    have key : ∀ {A : X.Opens} {B : X'.Opens} (eAB : B ≤ f₀ ⁻¹ᵁ A)
        (hZA : W (c a) ⊓ W (c b) ⊓ W (c d) ≤ A) (hTB : V a ⊓ V b ⊓ V d ≤ B) (x : Γ(X, A)),
        rO hTB ((f₀.appLE A B eAB).hom x) =
          (f₀.appLE (W (c a) ⊓ W (c b) ⊓ W (c d)) (V a ⊓ V b ⊓ V d) hTZ).hom (rO hZA x) := by
      intro A B eAB hZA hTB x
      change (f₀.appLE A B eAB ≫ X'.presheaf.map (homOfLE hTB).op).hom x =
        (X.presheaf.map (homOfLE hZA).op ≫
          f₀.appLE (W (c a) ⊓ W (c b) ⊓ W (c d)) (V a ⊓ V b ⊓ V d) hTZ).hom x
      rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    have hab : W (c a) ⊓ W (c b) ⊓ W (c d) ≤ W (c a) ⊓ W (c b) := inf_le_left
    have hbd : W (c a) ⊓ W (c b) ⊓ W (c d) ≤ W (c b) ⊓ W (c d) :=
      le_inf (inf_le_left.trans inf_le_right) inf_le_right
    have had : W (c a) ⊓ W (c b) ⊓ W (c d) ≤ W (c a) ⊓ W (c d) :=
      le_inf (inf_le_left.trans inf_le_left) inf_le_right
    simp only [map_mul]
    rw [key _ hab, key _ hbd, key _ had, mul_mul_mul_comm,
      ← map_mul (f₀.appLE (W (c a) ⊓ W (c b) ⊓ W (c d)) (V a ⊓ V b ⊓ V d) hTZ).hom,
      g.cocycle (c a) (c b) (c d), h.cocycle a b d]

/-- The glued module of the pulled-back product cocycle is the tensor product of the
pullback and the second glued module. -/
private theorem nonempty_glue_pullMul_iso {X X' : Scheme.{u}} {ι ι' : Type u}
    {W : ι → X.Opens} {V : ι' → X'.Opens} (hV : ⨆ a, V a = ⊤) (f₀ : X' ⟶ X) (c : ι' → ι)
    (hVW : ∀ a, V a ≤ f₀ ⁻¹ᵁ W (c a))
    (g : Scheme.Modules.UnitCocycle W) (h : Scheme.Modules.UnitCocycle V) :
    Nonempty (Scheme.Modules.glueOfCocycle (pullMul f₀ c hVW g h) ≅
      (Scheme.Modules.pullback f₀).obj (Scheme.Modules.glueOfCocycle g) ⊗
        Scheme.Modules.glueOfCocycle h) := by
  obtain ⟨φ, -⟩ :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.exists_iso_glueOfCocycle_app_eq_glueFrame
      hV (pullMul f₀ c hVW g h)
      (M := (Scheme.Modules.pullback f₀).obj (Scheme.Modules.glueOfCocycle g) ⊗
        Scheme.Modules.glueOfCocycle h)
      (fun a => Scheme.Modules.tensorSections
        (((Scheme.Modules.pullback f₀).obj (Scheme.Modules.glueOfCocycle g)).presheaf.map
          (homOfLE (hVW a)).op
          (Scheme.Modules.pullbackLocalSection f₀ (Scheme.Modules.glueFrame g (c a))))
        (Scheme.Modules.glueFrame h a))
      (fun a => ((((Scheme.Modules.isFrameOn_glueFrame g (c a)).pullbackLocalSection f₀).map
        (homOfLE (hVW a))).mono (hVW a)).tensorSections (Scheme.Modules.isFrameOn_glueFrame h a))
      (fun a b => AbelianDeformLine.tensorSections_transition _ _ _ _ inf_le_left inf_le_right
        _ _
        (AbelianDeformLine.pullback_glueFrame_transition f₀ g (c a) (c b) (hVW a) (hVW b)
          inf_le_left inf_le_right (pullMul_le hVW a b))
        (Scheme.Modules.map_glueFrame_eq_smul h a b))
  exact ⟨φ.symm⟩

/-- The glued module of the trivial cocycle is the unit module. -/
private theorem nonempty_glue_trivial_iso {X : Scheme.{u}} {ι : Type u} {V : ι → X.Opens}
    (hV : ⨆ a, V a = ⊤) :
    Nonempty (Scheme.Modules.glueOfCocycle (Scheme.Modules.UnitCocycle.trivial V) ≅
      𝟙_ X.Modules) := by
  obtain ⟨φ, -⟩ :=
    HodgeLean.Ported.FLT.AlgebraicGeometry.Scheme.Modules.exists_iso_glueOfCocycle_app_eq_glueFrame
      hV (Scheme.Modules.UnitCocycle.trivial V) (M := 𝟙_ X.Modules)
      (fun a => Scheme.Modules.unitSection (V a))
      (fun a => Scheme.Modules.isFrameOn_unitSection (V a))
      (fun a b => by
        change _ = (1 : Γ(X, V a ⊓ V b)) • _
        rw [one_smul, Scheme.Modules.map_unitSection, Scheme.Modules.map_unitSection])
  exact ⟨φ.symm⟩

/-- Lifts of the trivial cocycle by the unit. -/
private def trivialTransitions {X Y : Scheme.{u}} (i : X ⟶ Y) (K : Y.OrderedAffineCover) :
    LiftedTransitions i K (Scheme.Modules.UnitCocycle.trivial _) where
  unit _ _ := 1
  reduce _ _ := by rw [Units.val_one, map_one]; rfl

/-- The unit lifts of the trivial cocycle have zero defect. -/
private theorem trivialTransitions_represents {X Y : Scheme.{u}} (i : X ⟶ Y)
    (K : Y.OrderedAffineCover) : (trivialTransitions i K).RepresentsDefect 0 := by
  intro s
  simp only [map_zero, trivialTransitions, AbelianDeformLine.unitDefect, map_one, mul_one,
    inv_one, Units.val_one, sub_self]
  rfl

/-- A cocycle on an affine-pair cover of a square-zero thickening has a lifted representative. -/
private theorem exists_representative {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (hI : i.ker * i.ker = ⊥) (K : Y.OrderedAffineCover)
    (hAff : ∀ a b, IsAffineOpen (K.U a ⊓ K.U b))
    (p : Scheme.Modules.UnitCocycle (fun a => i ⁻¹ᵁ K.U a)) :
    ∃ (t : LiftedTransitions i K p) (z : (idealCech i K).cycles 2), t.RepresentsDefect z := by
  obtain ⟨⟨t⟩, H⟩ := AbelianDeformLine.line_lift_obstruction_eq_zero_iff i hI K hAff p _
    ⟨Iso.refl _⟩
  obtain ⟨z, hz, -⟩ := H t
  exact ⟨t, z, hz⟩

/-- The charts of an ideal Čech pullback refine the preimages of the source charts. -/
private theorem chart_le {X Y X' Y' : Scheme.{u}} {i : X ⟶ Y} {i' : X' ⟶ Y'} {fY : Y' ⟶ Y}
    {f₀ : X' ⟶ X} (comm : i' ≫ fY = f₀ ≫ i) {K : Y.OrderedAffineCover}
    {K' : Y'.OrderedAffineCover} (F : IdealCechPullback i i' fY K K') (a : K'.ι) :
    i' ⁻¹ᵁ K'.U a ≤ f₀ ⁻¹ᵁ (i ⁻¹ᵁ K.U (F.chart a)) := by
  rw [← Scheme.Hom.comp_preimage, ← comm, Scheme.Hom.comp_preimage]
  exact fun _ hx => F.mapsTo a hx

/-- Over a local base, modules that are locally isomorphic on the base are isomorphic. -/
private theorem nonempty_iso_of_locIsoOnBase_local {A : Type u} [CommRing A] [IsLocalRing A]
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of A)) {M M' : Z.Modules}
    (h : Polarisation.LocIsoOnBase g M M') : Nonempty (M ≅ M') := by
  obtain ⟨V, hsV, ⟨e⟩⟩ := h (IsLocalRing.closedPoint A)
  have hV : V = ⊤ :=
    eq_top_iff.2 fun t _ => (IsLocalRing.specializes_closedPoint t).mem_open V.2 hsV
  subst hV
  exact ComplexRosatiUnits.nonempty_iso_of_pullback_ι_iso_of_eq_top (g ⁻¹ᵁ ⊤) rfl e

/-- Pulling back a line and its dual by the three maps of the Mumford bundle cancels the two
projection factors. -/
private theorem nonempty_mumford_cancel_iso {Z X : Scheme.{u}} (m p q : Z ⟶ X)
    {L Lg : X.Modules} (hL : Scheme.Modules.IsInvertible L) (eL : Lg ≅ L) {N T : Z.Modules}
    (eN : N ≅ (Scheme.Modules.pullback m).obj L ⊗
      ((Scheme.Modules.pullback p).obj (Scheme.Modules.dual L) ⊗
        (Scheme.Modules.pullback q).obj (Scheme.Modules.dual L)))
    (eT : T ≅ 𝟙_ Z.Modules) :
    Nonempty ((Scheme.Modules.pullback p).obj Lg ⊗ ((Scheme.Modules.pullback q).obj Lg ⊗ N) ≅
      (Scheme.Modules.pullback m).obj Lg ⊗ T) := by
  have := hL.isIso_ev_app_tensorUnit
  let ev : L ⊗ Scheme.Modules.dual L ≅ 𝟙_ X.Modules := asIso ((ihom.ev L).app (𝟙_ X.Modules))
  let cancel (r : Z ⟶ X) : (Scheme.Modules.pullback r).obj L ⊗
      (Scheme.Modules.pullback r).obj (Scheme.Modules.dual L) ≅ 𝟙_ Z.Modules :=
    (Scheme.Modules.pullbackTensorObjIso r L (Scheme.Modules.dual L)).symm ≪≫
      (Scheme.Modules.pullback r).mapIso ev ≪≫ Scheme.Modules.pullbackUnitIso r
  let sw (x y w : Z.Modules) : x ⊗ (y ⊗ w) ≅ y ⊗ (x ⊗ w) :=
    (α_ x y w).symm ≪≫ MonoidalCategory.whiskerRightIso (β_ x y) w ≪≫ α_ y x w
  let a := (Scheme.Modules.pullback p).obj L
  let a' := (Scheme.Modules.pullback p).obj (Scheme.Modules.dual L)
  let b := (Scheme.Modules.pullback q).obj L
  let b' := (Scheme.Modules.pullback q).obj (Scheme.Modules.dual L)
  let mm := (Scheme.Modules.pullback m).obj L
  exact ⟨MonoidalCategory.tensorIso ((Scheme.Modules.pullback p).mapIso eL)
      (MonoidalCategory.tensorIso ((Scheme.Modules.pullback q).mapIso eL) eN) ≪≫
    MonoidalCategory.whiskerLeftIso a (sw b mm (a' ⊗ b')) ≪≫ sw a mm (b ⊗ (a' ⊗ b')) ≪≫
    MonoidalCategory.whiskerLeftIso mm
      (MonoidalCategory.whiskerLeftIso a (sw b a' b') ≪≫ (α_ a a' (b ⊗ b')).symm ≪≫
        MonoidalCategory.tensorIso (cancel p) (cancel q) ≪≫ λ_ (𝟙_ Z.Modules)) ≪≫
    MonoidalCategory.tensorIso ((Scheme.Modules.pullback m).mapIso eL).symm eT.symm⟩

end CocycleHelpers

section WedgeHelpers

variable {k W I : Type u} [Field k] [AddCommGroup W] [Module k W] [AddCommGroup I] [Module k I]

/-- The wedge of two vectors in the exterior algebra is their product. -/
private theorem coe_ιMulti_two (x y : W) :
    ((exteriorPower.ιMulti k 2 ![x, y] : ⋀[k]^2 W) : ExteriorAlgebra k W) =
      ExteriorAlgebra.ι k x * ExteriorAlgebra.ι k y := by
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  simp [List.ofFn_succ]

/-- The wedge of two vectors, as a bilinear map. -/
private def wedgeTwo : W →ₗ[k] W →ₗ[k] ⋀[k]^2 W :=
  LinearMap.mk₂ k (fun x y => exteriorPower.ιMulti k 2 ![x, y])
    (fun x x' y => Subtype.ext (by
      rw [Submodule.coe_add, coe_ιMulti_two, coe_ιMulti_two, coe_ιMulti_two, map_add, add_mul]))
    (fun r x y => Subtype.ext (by
      rw [Submodule.coe_smul, coe_ιMulti_two, coe_ιMulti_two, map_smul, smul_mul_assoc]))
    (fun x y y' => Subtype.ext (by
      rw [Submodule.coe_add, coe_ιMulti_two, coe_ιMulti_two, coe_ιMulti_two, map_add, mul_add]))
    (fun r x y => Subtype.ext (by
      rw [Submodule.coe_smul, coe_ιMulti_two, coe_ιMulti_two, map_smul, mul_smul_comm]))

private theorem wedgeTwo_apply (x y : W) :
    wedgeTwo (k := k) x y = exteriorPower.ιMulti k 2 ![x, y] := rfl

private theorem wedgeTwo_swap (x y : W) : wedgeTwo (k := k) y x = -wedgeTwo x y :=
  Subtype.ext (by
    rw [Submodule.coe_neg, wedgeTwo_apply, wedgeTwo_apply, coe_ιMulti_two, coe_ιMulti_two]
    exact eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap x y))

/-- Half the wedge map on tensors retracts the alternating inclusion. -/
private theorem wedge_retract [CharZero k] (alt : ⋀[k]^2 W →ₗ[k] W ⊗[k] W)
    (halt : ∀ x y, alt (exteriorPower.ιMulti k 2 ![x, y]) =
      AbelianDeformCohomology.alternatingTensor (k := k) x y) :
    ((2 : k)⁻¹ • TensorProduct.lift (wedgeTwo (k := k))) ∘ₗ alt = LinearMap.id := by
  apply exteriorPower.linearMap_ext
  ext v
  obtain ⟨x, y, rfl⟩ : ∃ x y : W, v = ![x, y] := ⟨v 0, v 1, by funext i; fin_cases i <;> rfl⟩
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
    LinearMap.comp_apply, halt, AbelianDeformCohomology.alternatingTensor, LinearMap.smul_apply,
    map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul, wedgeTwo_swap x y, sub_neg_eq_add,
    ← two_smul k, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, wedgeTwo_apply,
    LinearMap.id_apply]

/-- Retracted tensors of one vector of each character lie in the mixed wedge. -/
private theorem retract_pair_mem (U : W →ₗ[k] W) {lam mu : k} (A B : W →ₗ[k] W)
    (hA : ∀ w, U (A w) = lam • A w) (hB : ∀ w, U (B w) = mu • B w)
    (Θ : (W ⊗[k] W) ⊗[k] I) :
    TensorProduct.map ((2 : k)⁻¹ • TensorProduct.lift (wedgeTwo (k := k))) LinearMap.id
        (TensorProduct.map (TensorProduct.map A B) LinearMap.id Θ) ∈ mixedWedge U lam mu ∧
      TensorProduct.map ((2 : k)⁻¹ • TensorProduct.lift (wedgeTwo (k := k))) LinearMap.id
        (TensorProduct.map (TensorProduct.map B A) LinearMap.id Θ) ∈ mixedWedge U lam mu := by
  induction Θ using TensorProduct.inductionOn with
  | tmul z t =>
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.smul_apply,
        TensorProduct.lift.tmul]
      constructor
      · rw [← TensorProduct.smul_tmul']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A x, B y, t, hA x, hB y, rfl⟩)
      · rw [wedgeTwo_swap, smul_neg, TensorProduct.neg_tmul, ← TensorProduct.smul_tmul']
        exact neg_mem (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨A y, B x, t, hA y, hB x, rfl⟩))
    | add z z' hz hz' =>
      simp only [TensorProduct.add_tmul, map_add]
      exact ⟨add_mem hz.1 hz'.1, add_mem hz.2 hz'.2⟩
  | add Θ Θ' h h' =>
    simp only [map_add]
    exact ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩

/-- A tensor in the alternating image whose right `U`-action equals its conjugate left action
lies in the mixed wedge. -/
private theorem mem_mixedWedge_of_conj [CharZero k] (U : W →ₗ[k] W) {lam mu : k}
    (hne : lam ≠ mu) (hquad : ∀ w, U (U w) = (lam + mu) • U w - (lam * mu) • w)
    (alt : ⋀[k]^2 W →ₗ[k] W ⊗[k] W)
    (halt : ∀ x y, alt (exteriorPower.ιMulti k 2 ![x, y]) =
      AbelianDeformCohomology.alternatingTensor (k := k) x y)
    (ω : (⋀[k]^2 W) ⊗[k] I)
    (hω : TensorProduct.map (TensorProduct.map LinearMap.id U) LinearMap.id
        (TensorProduct.map alt LinearMap.id ω) =
      TensorProduct.map (TensorProduct.map ((lam + mu) • LinearMap.id - U) LinearMap.id)
        LinearMap.id (TensorProduct.map alt LinearMap.id ω)) :
    ω ∈ mixedWedge U lam mu := by
  have hd : lam - mu ≠ 0 := sub_ne_zero.2 hne
  set pL : W →ₗ[k] W := (lam - mu)⁻¹ • (U - mu • LinearMap.id) with hpL
  set pM : W →ₗ[k] W := (lam - mu)⁻¹ • (lam • LinearMap.id - U) with hpM
  have hUL : ∀ w, U (pL w) = lam • pL w := fun w => by
    simp only [hpL, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
      map_sub, hquad]
    module
  have hUM : ∀ w, U (pM w) = mu • pM w := fun w => by
    simp only [hpM, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
      map_sub, hquad]
    module
  have hLU : pL ∘ₗ U = lam • pL := LinearMap.ext fun w => by
    simp only [hpL, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hquad]
    module
  have hMU : pM ∘ₗ U = mu • pM := LinearMap.ext fun w => by
    simp only [hpM, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hquad]
    module
  have hLtr : pL ∘ₗ ((lam + mu) • LinearMap.id - U) = mu • pL := LinearMap.ext fun w => by
    simp only [hpL, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, hquad]
    module
  have hMtr : pM ∘ₗ ((lam + mu) • LinearMap.id - U) = lam • pM := LinearMap.ext fun w => by
    simp only [hpM, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, hquad]
    module
  have hsum : pL + pM = LinearMap.id := LinearMap.ext fun w => by
    have e : U w - mu • w + (lam • w - U w) = (lam - mu) • w := by module
    simp only [hpL, hpM, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply]
    rw [← smul_add, e, smul_smul, inv_mul_cancel₀ hd, one_smul]
  set Ω := TensorProduct.map alt LinearMap.id ω with hΩ
  have hLL : TensorProduct.map (TensorProduct.map pL pL) LinearMap.id Ω = 0 := by
    have e := congrArg (TensorProduct.map (TensorProduct.map pL pL) (LinearMap.id : I →ₗ[k] I)) hω
    simp only [TensorProduct.map_map, ← TensorProduct.map_comp, LinearMap.comp_id, hLU, hLtr,
      TensorProduct.map_smul_left, TensorProduct.map_smul_right, LinearMap.smul_apply] at e
    have e' : (lam - mu) • TensorProduct.map (TensorProduct.map pL pL) LinearMap.id Ω = 0 := by
      rw [sub_smul, e, sub_self]
    exact (smul_eq_zero.1 e').resolve_left hd
  have hMM : TensorProduct.map (TensorProduct.map pM pM) LinearMap.id Ω = 0 := by
    have e := congrArg (TensorProduct.map (TensorProduct.map pM pM) (LinearMap.id : I →ₗ[k] I)) hω
    simp only [TensorProduct.map_map, ← TensorProduct.map_comp, LinearMap.comp_id, hMU, hMtr,
      TensorProduct.map_smul_left, TensorProduct.map_smul_right, LinearMap.smul_apply] at e
    have e' : (lam - mu) • TensorProduct.map (TensorProduct.map pM pM) LinearMap.id Ω = 0 := by
      rw [sub_smul, ← e, sub_self]
    exact (smul_eq_zero.1 e').resolve_left hd
  have hdecomp : Ω = TensorProduct.map (TensorProduct.map pL pM) LinearMap.id Ω +
      TensorProduct.map (TensorProduct.map pM pL) LinearMap.id Ω := by
    have e : Ω = TensorProduct.map (TensorProduct.map (pL + pM) (pL + pM))
        (LinearMap.id : I →ₗ[k] I) Ω := by
      rw [hsum, TensorProduct.map_id, TensorProduct.map_id, LinearMap.id_apply]
    rw [TensorProduct.map_add_left, TensorProduct.map_add_right, TensorProduct.map_add_right,
      TensorProduct.map_add_left, TensorProduct.map_add_left, TensorProduct.map_add_left,
      LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, hLL, hMM, zero_add,
      add_zero] at e
    exact e
  have hret : TensorProduct.map ((2 : k)⁻¹ • TensorProduct.lift (wedgeTwo (k := k)))
      (LinearMap.id : I →ₗ[k] I) Ω = ω := by
    rw [hΩ, TensorProduct.map_map, wedge_retract alt halt, LinearMap.comp_id, TensorProduct.map_id,
      LinearMap.id_apply]
  rw [← hret, hdecomp, map_add]
  exact add_mem (retract_pair_mem U pL pM hUL hUM Ω).1 (retract_pair_mem U pL pM hUL hUM Ω).2

end WedgeHelpers

variable {R R' : Type u} [CommRing R] [CommRing R']
variable {X Y : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
  {f' : Y ⟶ Spec (CommRingCat.of R')}
  {G : RelativeGroupLaw R f} {G' : RelativeGroupLaw R' f'}

/-- The marked reduction commutes with applying a reducing endomorphism to the right factor. -/
private theorem productReduction_onRightFactor (S : MumfordThickening f f' G G')
    (j : ReducingEndomorphism S) :
    S.productReduction ≫ onRightFactor f' j.lifted j.lifted_over =
      onRightFactor f j.original j.original_over ≫ S.productReduction := by
  have c1 : S.productReduction ≫ pullback.fst f' f' = pullback.fst f f ≫ S.reduction :=
    pullback.lift_fst _ _ _
  have c2 : S.productReduction ≫ pullback.snd f' f' = pullback.snd f f ≫ S.reduction :=
    pullback.lift_snd _ _ _
  have r1 : onRightFactor f' j.lifted j.lifted_over ≫ pullback.fst f' f' = pullback.fst f' f' :=
    pullback.lift_fst _ _ _
  have r2 : onRightFactor f' j.lifted j.lifted_over ≫ pullback.snd f' f' =
      pullback.snd f' f' ≫ j.lifted := pullback.lift_snd _ _ _
  have s1 : onRightFactor f j.original j.original_over ≫ pullback.fst f f = pullback.fst f f :=
    pullback.lift_fst _ _ _
  have s2 : onRightFactor f j.original j.original_over ≫ pullback.snd f f =
      pullback.snd f f ≫ j.original := pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · calc (S.productReduction ≫ onRightFactor f' j.lifted j.lifted_over) ≫ pullback.fst f' f'
        = S.productReduction ≫ (onRightFactor f' j.lifted j.lifted_over ≫
            pullback.fst f' f') := Category.assoc _ _ _
      _ = S.productReduction ≫ pullback.fst f' f' := by rw [r1]
      _ = pullback.fst f f ≫ S.reduction := c1
      _ = (onRightFactor f j.original j.original_over ≫ pullback.fst f f) ≫ S.reduction := by
          rw [s1]
      _ = onRightFactor f j.original j.original_over ≫ (pullback.fst f f ≫ S.reduction) :=
          Category.assoc _ _ _
      _ = onRightFactor f j.original j.original_over ≫
            (S.productReduction ≫ pullback.fst f' f') := by rw [c1]
      _ = (onRightFactor f j.original j.original_over ≫ S.productReduction) ≫
            pullback.fst f' f' := (Category.assoc _ _ _).symm
  · calc (S.productReduction ≫ onRightFactor f' j.lifted j.lifted_over) ≫ pullback.snd f' f'
        = S.productReduction ≫ (onRightFactor f' j.lifted j.lifted_over ≫
            pullback.snd f' f') := Category.assoc _ _ _
      _ = S.productReduction ≫ (pullback.snd f' f' ≫ j.lifted) := by rw [r2]
      _ = (S.productReduction ≫ pullback.snd f' f') ≫ j.lifted := (Category.assoc _ _ _).symm
      _ = (pullback.snd f f ≫ S.reduction) ≫ j.lifted := by rw [c2]
      _ = pullback.snd f f ≫ (S.reduction ≫ j.lifted) := Category.assoc _ _ _
      _ = pullback.snd f f ≫ (j.original ≫ S.reduction) := by rw [j.reduces]
      _ = (pullback.snd f f ≫ j.original) ≫ S.reduction := (Category.assoc _ _ _).symm
      _ = (onRightFactor f j.original j.original_over ≫ pullback.snd f f) ≫ S.reduction := by
          rw [s2]
      _ = onRightFactor f j.original j.original_over ≫ (pullback.snd f f ≫ S.reduction) :=
          Category.assoc _ _ _
      _ = onRightFactor f j.original j.original_over ≫
            (S.productReduction ≫ pullback.snd f' f') := by rw [c2]
      _ = (onRightFactor f j.original j.original_over ≫ S.productReduction) ≫
            pullback.snd f' f' := (Category.assoc _ _ _).symm

/-- The marked reduction commutes with applying a reducing endomorphism to the left factor. -/
private theorem productReduction_onLeftFactor (S : MumfordThickening f f' G G')
    (j : ReducingEndomorphism S) :
    S.productReduction ≫ onLeftFactor f' j.lifted j.lifted_over =
      onLeftFactor f j.original j.original_over ≫ S.productReduction := by
  have c1 : S.productReduction ≫ pullback.fst f' f' = pullback.fst f f ≫ S.reduction :=
    pullback.lift_fst _ _ _
  have c2 : S.productReduction ≫ pullback.snd f' f' = pullback.snd f f ≫ S.reduction :=
    pullback.lift_snd _ _ _
  have r1 : onLeftFactor f' j.lifted j.lifted_over ≫ pullback.fst f' f' =
      pullback.fst f' f' ≫ j.lifted := pullback.lift_fst _ _ _
  have r2 : onLeftFactor f' j.lifted j.lifted_over ≫ pullback.snd f' f' = pullback.snd f' f' :=
    pullback.lift_snd _ _ _
  have s1 : onLeftFactor f j.original j.original_over ≫ pullback.fst f f =
      pullback.fst f f ≫ j.original := pullback.lift_fst _ _ _
  have s2 : onLeftFactor f j.original j.original_over ≫ pullback.snd f f = pullback.snd f f :=
    pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · calc (S.productReduction ≫ onLeftFactor f' j.lifted j.lifted_over) ≫ pullback.fst f' f'
        = S.productReduction ≫ (onLeftFactor f' j.lifted j.lifted_over ≫
            pullback.fst f' f') := Category.assoc _ _ _
      _ = S.productReduction ≫ (pullback.fst f' f' ≫ j.lifted) := by rw [r1]
      _ = (S.productReduction ≫ pullback.fst f' f') ≫ j.lifted := (Category.assoc _ _ _).symm
      _ = (pullback.fst f f ≫ S.reduction) ≫ j.lifted := by rw [c1]
      _ = pullback.fst f f ≫ (S.reduction ≫ j.lifted) := Category.assoc _ _ _
      _ = pullback.fst f f ≫ (j.original ≫ S.reduction) := by rw [j.reduces]
      _ = (pullback.fst f f ≫ j.original) ≫ S.reduction := (Category.assoc _ _ _).symm
      _ = (onLeftFactor f j.original j.original_over ≫ pullback.fst f f) ≫ S.reduction := by
          rw [s1]
      _ = onLeftFactor f j.original j.original_over ≫ (pullback.fst f f ≫ S.reduction) :=
          Category.assoc _ _ _
      _ = onLeftFactor f j.original j.original_over ≫
            (S.productReduction ≫ pullback.fst f' f') := by rw [c1]
      _ = (onLeftFactor f j.original j.original_over ≫ S.productReduction) ≫
            pullback.fst f' f' := (Category.assoc _ _ _).symm
  · calc (S.productReduction ≫ onLeftFactor f' j.lifted j.lifted_over) ≫ pullback.snd f' f'
        = S.productReduction ≫ (onLeftFactor f' j.lifted j.lifted_over ≫
            pullback.snd f' f') := Category.assoc _ _ _
      _ = S.productReduction ≫ pullback.snd f' f' := by rw [r2]
      _ = pullback.snd f f ≫ S.reduction := c2
      _ = (onLeftFactor f j.original j.original_over ≫ pullback.snd f f) ≫ S.reduction := by
          rw [s2]
      _ = onLeftFactor f j.original j.original_over ≫ (pullback.snd f f ≫ S.reduction) :=
          Category.assoc _ _ _
      _ = onLeftFactor f j.original j.original_over ≫
            (S.productReduction ≫ pullback.snd f' f') := by rw [c2]
      _ = (onLeftFactor f j.original j.original_over ≫ S.productReduction) ≫
            pullback.snd f' f' := (Category.assoc _ _ _).symm

theorem mumford_lift_obstruction_eq_reduced_coproduct_aux
    (S : MumfordThickening f f' G G')
    [IsClosedImmersion S.reduction] [IsClosedImmersion S.productReduction]
    (hI : S.reduction.ker * S.reduction.ker = ⊥)
    (hIP : S.productReduction.ker * S.productReduction.ker = ⊥)
    {K : Y.OrderedAffineCover} {P : (pullback f' f').OrderedAffineCover}
    (hK : ∀ a b, IsAffineOpen (K.U a ⊓ K.U b))
    (D : MumfordCechData S K P) (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (E : LineDefect S.reduction K L)
    (B : LineDefect S.productReduction P (Polarisation.mumfordBundle f G L)) :
    B.obstruction = D.reducedCoproduct E.obstruction := by
  classical
  have hV : ⨆ a, S.productReduction ⁻¹ᵁ P.U a = ⊤ :=
    Scheme.Hom.iSup_preimage_eq_top S.productReduction P.iSup_eq_top
  have c1 : S.productReduction ≫ pullback.fst f' f' = pullback.fst f f ≫ S.reduction :=
    pullback.lift_fst _ _ _
  have c2 : S.productReduction ≫ pullback.snd f' f' = pullback.snd f f ≫ S.reduction :=
    pullback.lift_snd _ _ _
  let triv := Scheme.Modules.UnitCocycle.trivial (fun a => S.productReduction ⁻¹ᵁ P.U a)
  let Q₁ := pullMul (W := fun b => S.reduction ⁻¹ᵁ K.U b)
    (V := fun a => S.productReduction ⁻¹ᵁ P.U a) (pullback.snd f f)
    D.secondProjection.chart (chart_le c2 D.secondProjection) E.cocycle B.cocycle
  let Q₂ := pullMul (W := fun b => S.reduction ⁻¹ᵁ K.U b)
    (V := fun a => S.productReduction ⁻¹ᵁ P.U a) (pullback.fst f f)
    D.firstProjection.chart (chart_le c1 D.firstProjection) E.cocycle Q₁
  obtain ⟨φ₁⟩ := nonempty_glue_pullMul_iso (W := fun b => S.reduction ⁻¹ᵁ K.U b) hV
    (pullback.snd f f) D.secondProjection.chart (chart_le c2 D.secondProjection)
    E.cocycle B.cocycle
  obtain ⟨φ₂⟩ := nonempty_glue_pullMul_iso (W := fun b => S.reduction ⁻¹ᵁ K.U b) hV
    (pullback.fst f f) D.firstProjection.chart (chart_le c1 D.firstProjection) E.cocycle Q₁
  obtain ⟨eE⟩ := E.presentsLine
  obtain ⟨eB⟩ := B.presentsLine
  obtain ⟨eT⟩ := nonempty_glue_trivial_iso hV
  obtain ⟨ψ⟩ := nonempty_mumford_cancel_iso (Polarisation.addMor f G) (pullback.fst f f)
    (pullback.snd f f) hL eE eB eT
  obtain ⟨t₁, z₁, h₁⟩ := exists_representative S.productReduction hIP P D.affinePairs Q₁
  obtain ⟨t₂, z₂, h₂⟩ := exists_representative S.productReduction hIP P D.affinePairs Q₂
  have e₁ : ((idealCech S.productReduction P).homologyπ 2).hom z₁ =
      D.secondProjection.onH 2 E.obstruction + B.obstruction :=
    AbelianDeformLine.line_lift_obstruction_pullback_tensor S.reduction S.productReduction hIP
      (pullback.snd f' f') (pullback.snd f f) c2 K P D.affinePairs D.secondProjection
      E.cocycle B.cocycle Q₁ ⟨φ₁⟩ E.transitions B.transitions t₁ E.cycle B.cycle z₁
      E.represents B.represents h₁
  have e₂ : ((idealCech S.productReduction P).homologyπ 2).hom z₂ =
      D.firstProjection.onH 2 E.obstruction +
        ((idealCech S.productReduction P).homologyπ 2).hom z₁ :=
    AbelianDeformLine.line_lift_obstruction_pullback_tensor S.reduction S.productReduction hIP
      (pullback.fst f' f') (pullback.fst f f) c1 K P D.affinePairs D.firstProjection
      E.cocycle Q₁ Q₂ ⟨φ₂⟩ E.transitions t₁ t₂ E.cycle z₁ z₂ E.represents h₁ h₂
  have e₃ : ((idealCech S.productReduction P).homologyπ 2).hom z₂ =
      D.addition.onH 2 E.obstruction + ((idealCech S.productReduction P).homologyπ 2).hom 0 :=
    AbelianDeformLine.line_lift_obstruction_pullback_tensor S.reduction S.productReduction hIP
      (Polarisation.addMor f' G') (Polarisation.addMor f G) S.add_commutes K P D.affinePairs
      D.addition E.cocycle triv Q₂ ⟨φ₂ ≪≫ MonoidalCategory.whiskerLeftIso _ φ₁ ≪≫ ψ⟩
      E.transitions (trivialTransitions _ _) t₂ E.cycle 0 z₂ E.represents
      (trivialTransitions_represents _ _) h₂
  rw [map_zero, add_zero] at e₃
  rw [MumfordCechData.reducedCoproduct, LinearMap.sub_apply, LinearMap.sub_apply, ← e₃, e₂, e₁]
  abel

theorem line_lift_obstruction_mem_mixedWedge_aux
    [IsLocalRing R] [IsArtinianRing R]
    {k I : Type u} [Field k] [CharZero k] [AddCommGroup I] [Module k I]
    (A₀ : Over (Spec (CommRingCat.of k))) (K₀ : A₀.left.OrderedAffineCover)
    (S : MumfordThickening f f' G G')
    [IsClosedImmersion S.reduction] [IsClosedImmersion S.productReduction]
    (hI : S.reduction.ker * S.reduction.ker = ⊥)
    (hIP : S.productReduction.ker * S.productReduction.ker = ⊥)
    {K : Y.OrderedAffineCover} {P : (pullback f' f').OrderedAffineCover}
    (hK : ∀ a b, IsAffineOpen (K.U a ⊓ K.U b))
    (D : MumfordCechData S K P) (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (E : LineDefect S.reduction K L)
    (B : LineDefect S.productReduction P (Polarisation.mumfordBundle f G L))
    {Q : (pullback f' f').OrderedAffineCover}
    (hQ : ∀ a b, IsAffineOpen (Q.U a ⊓ Q.U b))
    (j jConj : ReducingEndomorphism S)
    (hRosati : Polarisation.LocIsoOnBase (pullback.fst f f ≫ f)
      ((Scheme.Modules.pullback (onRightFactor f j.original j.original_over)).obj
        (Polarisation.mumfordBundle f G L))
      ((Scheme.Modules.pullback (onLeftFactor f jConj.original jConj.original_over)).obj
        (Polarisation.mumfordBundle f G L)))
    (F : IdealCechPullback S.productReduction S.productReduction
      (onRightFactor f' j.lifted j.lifted_over) P Q)
    (FConj : IdealCechPullback S.productReduction S.productReduction
      (onLeftFactor f' jConj.lifted jConj.lifted_over) P Q)
    (U : (structureCech A₀ K₀).homology 1 →ₗ[k] (structureCech A₀ K₀).homology 1)
    (leftRoot rightRoot : k) (hne : leftRoot ≠ rightRoot)
    (hquad : ∀ w, U (U w) = (leftRoot + rightRoot) • U w - (leftRoot * rightRoot) • w)
    (T : RosatiCechCoordinates (I := I) (C := (idealCech S.reduction K).homology 2)
      (P := (idealCech S.productReduction P).homology 2)
      (Q := (idealCech S.productReduction Q).homology 2)
      U (leftRoot + rightRoot) D.reducedCoproduct (F.onH 2) (FConj.onH 2)) :
    T.line E.obstruction ∈ mixedWedge U leftRoot rightRoot := by
  classical
  have hcop := mumford_lift_obstruction_eq_reduced_coproduct_aux S hI hIP hK D L hL E B
  have hVQ : ⨆ a, S.productReduction ⁻¹ᵁ Q.U a = ⊤ :=
    Scheme.Hom.iSup_preimage_eq_top S.productReduction Q.iSup_eq_top
  have cR := productReduction_onRightFactor S j
  have cL := productReduction_onLeftFactor S jConj
  let trivQ := Scheme.Modules.UnitCocycle.trivial (fun a => S.productReduction ⁻¹ᵁ Q.U a)
  let Rc := pullMul (W := fun b => S.productReduction ⁻¹ᵁ P.U b)
    (V := fun a => S.productReduction ⁻¹ᵁ Q.U a) (onRightFactor f j.original j.original_over)
    F.chart (chart_le cR F) B.cocycle trivQ
  obtain ⟨φR⟩ := nonempty_glue_pullMul_iso (W := fun b => S.productReduction ⁻¹ᵁ P.U b) hVQ
    (onRightFactor f j.original j.original_over) F.chart (chart_le cR F) B.cocycle trivQ
  obtain ⟨eB⟩ := B.presentsLine
  obtain ⟨ρ⟩ := nonempty_iso_of_locIsoOnBase_local _ hRosati
  let σ : (Scheme.Modules.pullback (onRightFactor f j.original j.original_over)).obj
        (Scheme.Modules.glueOfCocycle B.cocycle) ≅
      (Scheme.Modules.pullback (onLeftFactor f jConj.original jConj.original_over)).obj
        (Scheme.Modules.glueOfCocycle B.cocycle) :=
    (Scheme.Modules.pullback _).mapIso eB ≪≫ ρ ≪≫ ((Scheme.Modules.pullback _).mapIso eB).symm
  obtain ⟨t, z, ht⟩ := exists_representative S.productReduction hIP Q hQ Rc
  have eR : ((idealCech S.productReduction Q).homologyπ 2).hom z =
      F.onH 2 B.obstruction + ((idealCech S.productReduction Q).homologyπ 2).hom 0 :=
    AbelianDeformLine.line_lift_obstruction_pullback_tensor S.productReduction
      S.productReduction hIP (onRightFactor f' j.lifted j.lifted_over)
      (onRightFactor f j.original j.original_over) cR P Q hQ F B.cocycle trivQ Rc ⟨φR⟩
      B.transitions (trivialTransitions _ _) t B.cycle 0 z B.represents
      (trivialTransitions_represents _ _) ht
  have eL : ((idealCech S.productReduction Q).homologyπ 2).hom z =
      FConj.onH 2 B.obstruction + ((idealCech S.productReduction Q).homologyπ 2).hom 0 :=
    AbelianDeformLine.line_lift_obstruction_pullback_tensor S.productReduction
      S.productReduction hIP (onLeftFactor f' jConj.lifted jConj.lifted_over)
      (onLeftFactor f jConj.original jConj.original_over) cL P Q hQ FConj B.cocycle trivQ Rc
      ⟨φR ≪≫ MonoidalCategory.whiskerRightIso σ _⟩
      B.transitions (trivialTransitions _ _) t B.cycle 0 z B.represents
      (trivialTransitions_represents _ _) ht
  rw [map_zero, add_zero] at eR eL
  have hFF : F.onH 2 B.obstruction = FConj.onH 2 B.obstruction := eR.symm.trans eL
  have h1 := T.right_commutes B.obstruction
  rw [hFF, T.left_commutes, hcop, T.coproduct_commutes] at h1
  exact mem_mixedWedge_of_conj U hne hquad T.alternating T.alternating_on_wedge _ h1.symm

#print axioms mumford_lift_obstruction_eq_reduced_coproduct_aux
#print axioms line_lift_obstruction_mem_mixedWedge_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformRosati

module

public import HodgeLean.Foundations.Program.PrymVariationLatticeSaturation
public import HodgeLean.Foundations.Program.PrymFamilyPositivityDefs
public import HodgeLean.Foundations.Program.RelativeTorusVHSDefs
public import Mathlib.Topology.LocallyConstant.Basic
import HodgeLean.Foundations.Program.RelativeTorusVHS
import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory HodgeLean.RealDefs
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program

private theorem sigmaAddCongr {B : Type*} {A : B → Type} [∀ b, AddCommGroup (A b)]
    {b c : B} {x y : A b} {x' y' : A c}
    (hx : Sigma.mk b x = Sigma.mk c x') (hy : Sigma.mk b y = Sigma.mk c y') :
    Sigma.mk b (x + y) = Sigma.mk c (x' + y') := by
  obtain ⟨h, hx'⟩ := Sigma.mk.inj_iff.mp hx
  subst c
  rw [eq_of_heq hx', eq_of_heq (Sigma.mk.inj_iff.mp hy).2]

set_option maxHeartbeats 400000 in
theorem latticeLocalSystem_of_productCharts_aux
    {B I : Type*} [TopologicalSpace B] (U : I → TopologicalSpace.Opens B)
    (hcover : ∀ b : B, ∃ i, b ∈ U i)
    (A : B → Type) [∀ b, AddCommGroup (A b)]
    (W : I → Type) [∀ i, AddCommGroup (W i)]
    [∀ i, Module.Free ℤ (W i)] [∀ i, Module.Finite ℤ (W i)]
    (chart : ∀ i (b : U i), A b ≃+ W i)
    (hoverlap : ∀ i j, IsLocallyConstant
      (fun b : {b : B // b ∈ U i ∧ b ∈ U j} ↦
        (chart i ⟨b, b.2.1⟩).symm.trans (chart j ⟨b, b.2.2⟩))) :
    ∃ (L : b2_LatticeLocalSystem B) (e : ∀ b, A b ≃+ L.fiber b),
      ∀ i {b c : U i} (path : Path.Homotopic.Quotient b c) (x : A b),
        L.transport (path.map ⟨Subtype.val, continuous_subtype_val⟩) (e b x) =
          e c ((chart i c).symm (chart i b x)) := by
  classical
  let E := Σ b, A b
  let proj : E → B := Sigma.fst
  let sheet (i : I) (w : W i) (b : U i) : E := ⟨b, (chart i b).symm w⟩
  letI : TopologicalSpace E := ⨆ (i : I) (w : W i), .coinduced (sheet i w) inferInstance
  have sheetContinuous (i : I) (w : W i) : Continuous (sheet i w) :=
    continuous_iff_coinduced_le.mpr
      ((le_iSup (fun v ↦ TopologicalSpace.coinduced (sheet i v) inferInstance) w).trans
        (le_iSup (fun j ↦ ⨆ v, TopologicalSpace.coinduced (sheet j v) inferInstance) i))
  have projContinuous : Continuous proj :=
    continuous_iSup_dom.mpr fun i ↦ continuous_iSup_dom.mpr fun w ↦
      continuous_coinduced_dom.mpr continuous_subtype_val
  have sheetOpen (i : I) (w : W i) : IsOpenMap (sheet i w) := by
    intro s hs
    apply isOpen_iSup_iff.mpr
    intro j
    apply isOpen_iSup_iff.mpr
    intro v
    apply isOpen_coinduced.mpr
    let T := {b : B // b ∈ U j ∧ b ∈ U i}
    let toJ (b : T) : U j := ⟨b, b.property.1⟩
    let toI (b : T) : U i := ⟨b, b.property.2⟩
    have openJ : IsOpenMap toJ := by
      let H : T ≃ₜ {b : U j // (b : B) ∈ U i} :=
        { toFun := fun b ↦ ⟨toJ b, b.property.2⟩
          invFun := fun b ↦ ⟨b.val, b.val.property, b.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
          continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
      exact ((U i).isOpen.preimage continuous_subtype_val).isOpenMap_subtype_val.comp H.isOpenMap
    let transition (b : T) := (chart i (toI b)) ((chart j (toJ b)).symm v)
    have ht : IsLocallyConstant transition := (hoverlap j i).comp (fun e ↦ e v)
    have hopen : IsOpen (toI ⁻¹' s ∩ {b : T | transition b = w}) :=
      (hs.preimage (continuous_subtype_val.subtype_mk _)).inter (ht.isOpen_fiber w)
    have hset : sheet j v ⁻¹' (sheet i w '' s) =
        toJ '' (toI ⁻¹' s ∩ {b : T | transition b = w}) := by
      ext b
      constructor
      · rintro ⟨c, hc, heq⟩
        have hbase : (c : B) = b := congrArg proj heq
        let t : T := ⟨b, b.property, hbase ▸ c.property⟩
        have hci : toI t = c := Subtype.ext hbase.symm
        refine ⟨t, ⟨show toI t ∈ s by rwa [hci], ?_⟩, rfl⟩
        change chart i (toI t) ((chart j b).symm v) = w
        rw [← (chart i (toI t)).apply_symm_apply w]
        apply congrArg (chart i (toI t))
        have heq' : sheet i w (toI t) = sheet j v b := by rw [hci]; exact heq
        exact (Sigma.mk.inj_iff.mp heq').2.eq.symm
      · rintro ⟨t, ⟨hs', ht'⟩, rfl⟩
        refine ⟨toI t, hs', ?_⟩
        change transition t = w at ht'
        change Sigma.mk t.val ((chart i (toI t)).symm w) =
          Sigma.mk t.val ((chart j (toJ t)).symm v)
        rw [← ht', show (chart i (toI t)).symm (transition t) =
          (chart j (toJ t)).symm v from (chart i (toI t)).symm_apply_apply _]
    rw [hset]
    exact openJ _ hopen
  letI (i : I) : TopologicalSpace (W i) := ⊥
  letI (i : I) : DiscreteTopology (W i) := ⟨rfl⟩
  have cov : IsCoveringMap proj := by
    intro b
    obtain ⟨i, hi⟩ := hcover b
    let inv : U i × W i → proj ⁻¹' (U i : Set B) :=
      fun p ↦ ⟨sheet i p.2 p.1, p.1.property⟩
    let forward : proj ⁻¹' (U i : Set B) → U i × W i :=
      fun z ↦ (⟨z.val.1, z.property⟩, chart i ⟨z.val.1, z.property⟩ z.val.2)
    let e : U i × W i ≃ proj ⁻¹' (U i : Set B) :=
      { toFun := inv
        invFun := forward
        left_inv := fun p ↦ Prod.ext rfl ((chart i p.1).apply_symm_apply p.2)
        right_inv := fun ⟨⟨c, x⟩, h⟩ ↦ Subtype.ext
          (congrArg (Sigma.mk c) ((chart i ⟨c, h⟩).symm_apply_apply x)) }
    have hcont : Continuous inv := continuous_prod_of_discrete_right.mpr
      fun w ↦ (sheetContinuous i w).subtype_mk _
    have hopen : IsOpenMap inv := by
      intro s hs
      have himage : inv '' s = ⋃ w : W i, (fun b : U i ↦ inv (b, w)) ''
          ((fun b : U i ↦ (b, w)) ⁻¹' s) := by
        ext z
        constructor
        · rintro ⟨⟨c, w⟩, hc, rfl⟩
          exact Set.mem_iUnion.mpr ⟨w, c, hc, rfl⟩
        · intro hz
          obtain ⟨w, c, hc, rfl⟩ := Set.mem_iUnion.mp hz
          exact ⟨(c, w), hc, rfl⟩
      rw [himage]
      apply isOpen_iUnion
      intro w
      apply ((U i).isOpen.preimage projContinuous).isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr
      rw [Set.image_image]
      exact sheetOpen i w _ (hs.preimage (continuous_id.prodMk continuous_const))
    let H := e.toHomeomorphOfContinuousOpen hcont hopen
    exact (show IsEvenlyCovered proj b (W i) from
      ⟨inferInstance, U i, hi, (U i).isOpen, (U i).isOpen.preimage projContinuous,
        H.symm, fun _ ↦ rfl⟩).to_isEvenlyCovered_preimage
  let fiberEquiv (b : B) : A b ≃ proj ⁻¹' {b} :=
    { toFun := fun x ↦ ⟨⟨b, x⟩, rfl⟩
      invFun := fun z ↦ (show z.val.1 = b from z.property) ▸ z.val.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨c, x⟩, h⟩ ↦ by
        change c = b at h
        subst c
        rfl }
  let transport {b c : B} (p : Path.Homotopic.Quotient b c) (x : A b) : A c :=
    (fiberEquiv c).symm (cov.monodromy p (fiberEquiv b x))
  have transportChart (i : I) {b c : U i} (p : Path.Homotopic.Quotient b c) (x : A b) :
      transport (p.map ⟨Subtype.val, continuous_subtype_val⟩) x =
        (chart i c).symm (chart i b x) := by
    let w := chart i b x
    let f : C(U i, E) := ⟨sheet i w, sheetContinuous i w⟩
    have h := cov.monodromy_map (p.map f)
    rw [← Path.Homotopic.Quotient.map_comp] at h
    change cov.monodromy (p.map ⟨Subtype.val, continuous_subtype_val⟩)
      (⟨f b, rfl⟩ : proj ⁻¹' {(b : B)}) = ⟨f c, rfl⟩ at h
    have hb : (⟨f b, rfl⟩ : proj ⁻¹' {(b : B)}) = fiberEquiv b x :=
      Subtype.ext (congrArg (Sigma.mk b.val) ((chart i b).symm_apply_apply x))
    rw [hb] at h
    exact (congrArg (fiberEquiv c).symm h).trans ((fiberEquiv c).symm_apply_apply _)
  have transportAdd {b c : B} (p : Path.Homotopic.Quotient b c) (x y : A b) :
      transport p (x + y) = transport p x + transport p y := by
    obtain ⟨p⟩ := p
    let lift (u : A b) := cov.liftPath p.toContinuousMap ⟨b, u⟩ p.source
    have liftBase (u : A b) (t : unitInterval) : proj (lift u t) = p t :=
      congrFun (cov.liftPath_lifts p.toContinuousMap ⟨b, u⟩ p.source) t
    let value (u : A b) (t : unitInterval) : A (p t) :=
      (fiberEquiv (p t)).symm ⟨lift u t, liftBase u t⟩
    have valueLift (u : A b) (t : unitInterval) : Sigma.mk (p t) (value u t) = lift u t :=
      congrArg Subtype.val ((fiberEquiv (p t)).apply_symm_apply ⟨lift u t, liftBase u t⟩)
    let sumLift (t : unitInterval) : E := ⟨p t, value x t + value y t⟩
    have continuousSum : Continuous sumLift := by
      rw [continuous_iff_continuousAt]
      intro t
      obtain ⟨i, hi⟩ := hcover (p t)
      let atT : U i := ⟨p t, hi⟩
      let wx := chart i atT (value x t)
      let wy := chart i atT (value y t)
      let D := (lift x) ⁻¹' Set.range (sheet i wx) ∩ (lift y) ⁻¹' Set.range (sheet i wy)
      have hD : IsOpen D :=
        ((sheetOpen i wx).isOpen_range.preimage (lift x).continuous).inter
          ((sheetOpen i wy).isOpen_range.preimage (lift y).continuous)
      have ht : t ∈ D := ⟨⟨atT, (congrArg (Sigma.mk (p t))
        ((chart i atT).symm_apply_apply _)).trans (valueLift x t)⟩,
        ⟨atT, (congrArg (Sigma.mk (p t))
          ((chart i atT).symm_apply_apply _)).trans (valueLift y t)⟩⟩
      have inChart (s : D) : p s.val ∈ U i := by
        obtain ⟨d, hd⟩ := s.property.1
        rw [← liftBase x s.val, ← hd]
        exact d.property
      have hsum (s : D) : sumLift s.val = sheet i (wx + wy) ⟨p s.val, inChart s⟩ := by
        have coord (u : A b) (w : W i) (hs : lift u s.val ∈ Set.range (sheet i w)) :
            value u s.val = (chart i ⟨p s.val, inChart s⟩).symm w := by
          obtain ⟨d, hd⟩ := hs
          have hd' : d = ⟨p s.val, inChart s⟩ :=
            Subtype.ext ((congrArg proj hd).trans (liftBase u s.val))
          subst d
          exact (Sigma.mk.inj_iff.mp ((valueLift u s.val).trans hd.symm)).2.eq
        change Sigma.mk (p s.val) (value x s.val + value y s.val) =
          Sigma.mk (p s.val) ((chart i ⟨p s.val, inChart s⟩).symm (wx + wy))
        rw [coord x wx s.property.1, coord y wy s.property.2, map_add]
      apply ContinuousOn.continuousAt _ (hD.mem_nhds ht)
      apply continuousOn_iff_continuous_restrict.mpr
      change Continuous (fun s : D ↦ sumLift s.val)
      simp only [hsum]
      exact (sheetContinuous i (wx + wy)).comp
        ((p.continuous.comp continuous_subtype_val).subtype_mk _)
    have startValue (u : A b) :
        Sigma.mk (p 0) (value u 0) = Sigma.mk b u :=
      (valueLift u 0).trans (cov.liftPath_zero p.toContinuousMap ⟨b, u⟩ p.source)
    have hstart : sumLift 0 = Sigma.mk b (x + y) :=
      sigmaAddCongr (startValue x) (startValue y)
    have hsum := (cov.eq_liftPath_iff (γ_0 := p.source)).mpr
      ⟨continuousSum, rfl, hstart⟩
    have hend (u : A b) : Sigma.mk c (transport (.mk p) u) = lift u 1 :=
      (congrArg Subtype.val ((fiberEquiv c).apply_symm_apply
        (cov.monodromy (.mk p) (fiberEquiv b u)))).trans (cov.coe_monodromy_mk p _)
    have hxyz := (congrFun hsum 1).trans (hend (x + y)).symm
    have hx := (valueLift x 1).trans (hend x).symm
    have hy := (valueLift y 1).trans (hend y).symm
    exact eq_of_heq (Sigma.mk.inj_iff.mp (hxyz.symm.trans (sigmaAddCongr hx hy))).2
  let F : FundamentalGroupoid B ⥤ AddCommGrpCat := {
    obj b := AddCommGrpCat.of (A b.as)
    map {b c} p := AddCommGrpCat.ofHom
      { toFun := transport p
        map_add' := transportAdd p
        map_zero' := by
          have h := transportAdd p 0 0
          rw [zero_add] at h
          exact add_left_cancel (h.symm.trans (add_zero _).symm) }
    map_id b := by
      ext x
      change transport (.refl b.as) x = x
      unfold transport
      rw [cov.monodromy_refl]
      exact (fiberEquiv b.as).symm_apply_apply x
    map_comp {b c d} p q := by
      ext x
      change transport (p.trans q) x = transport q (transport p x)
      unfold transport
      rw [cov.monodromy_trans_apply, Equiv.apply_symm_apply] }
  let L : b2_LatticeLocalSystem B :=
    { functor := F
      free b := Module.Free.of_equiv
        (chart (hcover b.as).choose ⟨b.as, (hcover b.as).choose_spec⟩).symm.toIntLinearEquiv
      finite b := Module.Finite.of_surjective
        (chart (hcover b.as).choose
          ⟨b.as, (hcover b.as).choose_spec⟩).symm.toIntLinearEquiv.toLinearMap
        (chart (hcover b.as).choose ⟨b.as, (hcover b.as).choose_spec⟩).symm.surjective }
  exact ⟨L, fun b ↦ AddEquiv.refl (A b), transportChart⟩

theorem latticeLocalSystem_saturatedImage_aux
    {B : Type*} [TopologicalSpace B] (L : b2_LatticeLocalSystem B)
    (a : ∀ b, Module.End ℤ (L.fiber b))
    (hflat : ∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
      L.transport path (a b x) = a c (L.transport path x)) :
    ∃ (K : b2_LatticeLocalSystem B)
      (e : ∀ b, K.fiber b ≃+ b63l_saturation (LinearMap.range (a b))),
      ∀ {b c} (path : Path.Homotopic.Quotient b c) (x : K.fiber b),
        (e c (K.transport path x) : L.fiber c) = L.transport path (e b x : L.fiber b) := by
  let S (b : B) := b63l_saturation (LinearMap.range (a b))
  have restricts {b c : B} (path : Path.Homotopic.Quotient b c) {x : L.fiber b}
      (hx : x ∈ S b) : L.transport path x ∈ S c := by
    obtain ⟨n, hn, y, hy⟩ := hx
    refine ⟨n, hn, L.transport path y, ?_⟩
    rw [← hflat path y, hy, map_zsmul]
  let F : FundamentalGroupoid B ⥤ AddCommGrpCat := {
    obj b := AddCommGrpCat.of (S b.as)
    map {b c} path := AddCommGrpCat.ofHom
      (((L.functor.map path).hom.comp (S b.as).toAddSubgroup.subtype).codRestrict
        (S c.as).toAddSubgroup (fun x ↦ restricts path x.property))
    map_id b := by
      ext x
      exact congrArg (fun f ↦ f.hom (x : L.fiber b.as)) (L.functor.map_id b)
    map_comp {b c d} path following := by
      ext x
      exact congrArg (fun f ↦ f.hom (x : L.fiber b.as)) (L.functor.map_comp path following) }
  let K : b2_LatticeLocalSystem B :=
    { functor := F
      free b := inferInstanceAs (Module.Free ℤ (S b.as))
      finite b := inferInstanceAs (Module.Finite ℤ (S b.as)) }
  exact ⟨K, fun b ↦ AddEquiv.refl (S b), fun _ _ ↦ rfl⟩

theorem torus_integralCharacters_flat_aux
    {B : Type*} [TopologicalSpace B] (L : b2_LatticeLocalSystem B)
    {C : Type*} (point : C → B) (X : C → Over (Spec ↧ℂ)) [∀ b, GrpObj (X b)]
    [∀ b, IsIntegral (X b).left] [∀ b, Smooth (X b).hom]
    [∀ b, IsProjective (X b).hom]
    (periods : ∀ b, L.fiber (point b) ≃+ b2_abelianLattice (X b)) :
    let V := b2b_dualLocalSystem L
    ∃ (compare : ∀ b, V.fiber (point b) ≃ₗ[ℚ] HQ (X b) 1)
      (Λ : ∀ b, Submodule ℤ (V.fiber b)),
      (∀ b (x : b2b_dual (L.fiber (point b))) l,
        b63g4_periodEval (X b) (periods b l) (compare b x) = x l) ∧
      (∀ b, (Λ b).FG) ∧
      (∀ b, Submodule.span ℚ (Λ b : Set (V.fiber b)) = ⊤) ∧
      (∀ b c (path : Path.Homotopic.Quotient b c) x, x ∈ Λ b → V.transport path x ∈ Λ c) ∧
      (∀ b (x : b2b_dual (L.fiber b)),
        x ∈ Λ b ↔ ∀ l : L.fiber b, ∃ m : ℤ, x l = (m : ℚ)) ∧
      (∀ b x, x ∈ Λ (point b) ↔ ∀ l, ∃ m : ℤ, b63g4_periodEval (X b) l (compare b x) = (m : ℚ)) := by
  classical
  dsimp only
  let compare (b : C) : b2b_dual (L.fiber (point b)) ≃ₗ[ℚ] HQ (X b) 1 :=
    ({ toFun := fun x ↦ x.toAddMonoidHom.comp (periods b).symm.toAddMonoidHom
       invFun := fun y ↦ (y.comp (periods b).toAddMonoidHom).toIntLinearMap
       left_inv := fun x ↦ LinearMap.ext fun l ↦ congrArg x ((periods b).symm_apply_apply l)
       right_inv := fun y ↦ AddMonoidHom.ext fun l ↦ congrArg y ((periods b).apply_symm_apply l)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      b2b_dual (L.fiber (point b)) ≃ₗ[ℚ] (b2_abelianLattice (X b) →+ ℚ)).trans
      (HodgeLean.Adapters.abelianPeriodEquiv (X b)).symm
  have heval (b : C) (x : b2b_dual (L.fiber (point b))) (l : L.fiber (point b)) :
      b63g4_periodEval (X b) (periods b l) (compare b x) = x l := by
    change (HodgeLean.Adapters.abelianPeriodEquiv (X b))
      ((HodgeLean.Adapters.abelianPeriodEquiv (X b)).symm
        (x.toAddMonoidHom.comp (periods b).symm.toAddMonoidHom)) (periods b l) = x l
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg x ((periods b).symm_apply_apply l)
  let castCharacter (b : B) : (L.fiber b →ₗ[ℤ] ℤ) →ₗ[ℤ] b2b_dual (L.fiber b) :=
    { toFun := fun y ↦ (Algebra.linearMap ℤ ℚ).comp y
      map_add' := fun y z ↦ LinearMap.ext fun l ↦ (Algebra.linearMap ℤ ℚ).map_add (y l) (z l)
      map_smul' := fun n y ↦ LinearMap.ext fun l ↦ (Algebra.linearMap ℤ ℚ).map_smul n (y l) }
  let Λ (b : B) := LinearMap.range (castCharacter b)
  have hint (b : B) (x : b2b_dual (L.fiber b)) :
      x ∈ Λ b ↔ ∀ l : L.fiber b, ∃ m : ℤ, x l = (m : ℚ) := by
    constructor
    · rintro ⟨y, rfl⟩ l
      exact ⟨y l, rfl⟩
    · intro hx
      let y : L.fiber b →ₗ[ℤ] ℤ :=
        { toFun := fun l ↦ (hx l).choose
          map_add' := fun l k ↦ by
            apply (Int.cast_injective (α := ℚ))
            rw [Int.cast_add, ← (hx (l + k)).choose_spec, ← (hx l).choose_spec,
              ← (hx k).choose_spec, map_add]
          map_smul' := fun n l ↦ by
            apply (Int.cast_injective (α := ℚ))
            change ((hx (n • l)).choose : ℚ) = ((n * (hx l).choose : ℤ) : ℚ)
            rw [Int.cast_mul, ← (hx (n • l)).choose_spec, ← (hx l).choose_spec, map_smul]
            rfl }
      exact ⟨y, LinearMap.ext fun l ↦ (hx l).choose_spec.symm⟩
  refine ⟨compare, Λ, heval, ?_, ?_, ?_, hint, ?_⟩
  · intro b
    let basis := Module.Free.chooseBasis ℤ (L.fiber b)
    letI : Module.Finite ℤ (L.fiber b →ₗ[ℤ] ℤ) :=
      Module.Finite.of_surjective (basis.constr ℤ).toLinearMap (basis.constr ℤ).surjective
    exact Submodule.fg_range (castCharacter b)
  · intro b
    let basis := Module.Free.chooseBasis ℤ (L.fiber b)
    apply top_unique
    intro x _
    let χ : b2b_dual (L.fiber b) := x
    have hsum : χ = ∑ i, χ (basis i) • castCharacter b (basis.coord i) := by
      apply basis.ext
      intro j
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        castCharacter, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self]
      simp [Finsupp.single_apply]
    change χ ∈ Submodule.span ℚ (Λ b : Set (b2b_dual (L.fiber b)))
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (show castCharacter b (basis.coord i) ∈ Λ b from ⟨_, rfl⟩))
  · intro b c path x hx
    apply (hint c _).mpr
    intro l
    obtain ⟨m, hm⟩ := (hint b x).mp hx ((L.transport path).symm l)
    refine ⟨m, ?_⟩
    exact (congrArg (fun f : b2b_dual (L.fiber c) ↦ f l)
      (b2b_dualTransport_apply L path x)).trans hm
  · intro b x
    constructor
    · intro hx l
      obtain ⟨k, rfl⟩ := (periods b).surjective l
      obtain ⟨m, hm⟩ := (hint (point b) x).mp hx k
      exact ⟨m, (heval b x k).trans hm⟩
    · intro hx
      apply (hint (point b) x).mpr
      intro l
      obtain ⟨m, hm⟩ := hx (periods b l)
      exact ⟨m, (heval b x l).symm.trans hm⟩

#print axioms latticeLocalSystem_of_productCharts_aux
#print axioms latticeLocalSystem_saturatedImage_aux
#print axioms torus_integralCharacters_flat_aux

end HodgeLean.Foundations.Program

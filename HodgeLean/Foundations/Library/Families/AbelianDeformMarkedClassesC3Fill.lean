module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGluingDescentProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformAtlas
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! # Helpers for the marked-class steps C3b–C3d

Private helpers for the bodies of `exists_markedIso_of_realizes_aux`,
`homologyπ_eq_iff_realizes_aux` and `homologyπ_eq_of_realizes_two_atlases_aux` in
`AbelianDeformMarkedClassesStepsProofs`, which reaches them through `import all`.

* Two realizations of one marked lift, on two atlases of the same cover, give ring maps
  between the chart sections that reduce to the identity, respect the base and restriction,
  and intertwine the two overlap transitions (`exists_sectionMap_of_realizes`).
* Two such families of ring maps differ chartwise by derivations, and the change cycles of the
  corresponding transitions then have the same class (`homologyπ_eq_of_sectionMaps`).
-/

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing.MarkedClassesC3Fill

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom

section Points

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}

/-- With a surjective base map whose kernel squares to zero, the reduction of every marked
lift is surjective on points. -/
private theorem surjective_reduction (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) {T : Scheme.{u}}
    {f' : T ⟶ Spec (CommRingCat.of R)} (M : MarkedSmoothLift f' π) :
    Function.Surjective M.reduction := by
  have hsurj : Surjective σ[π] := by
    refine ⟨Set.range_eq_univ.1 ?_⟩
    change Set.range (PrimeSpectrum.comap π) = Set.univ
    rw [_root_.range_comap_of_surjective _ _ hπ, PrimeSpectrum.zeroLocus_eq_univ_iff]
    intro x hx
    refine mem_nilradical.2 ⟨2, ?_⟩
    have hxx : x * x ∈ RingHom.ker π * RingHom.ker π := Ideal.mul_mem_mul hx hx
    rw [hI, Ideal.mem_bot] at hxx
    rw [pow_two]
    exact hxx
  have : Surjective M.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective)
      M.pullback.flip hsurj
  exact M.reduction.surjective

variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}

/-- The image of a lifted open under a chart embedding compatible with the reductions is the
image of the open under the reduction of the global lift. -/
private theorem mem_image_liftOpen {U : X.Opens} {C : ChartLift f π U}
    {L : MarkedSmoothLift f π} (hs : Function.Surjective C.lift.reduction)
    (j : C.lift.Y ⟶ L.Y) [IsOpenImmersion j]
    (hred : C.lift.reduction ≫ j = U.ι ≫ L.reduction) {W : X.Opens} (h : W ≤ U) (y : L.Y) :
    y ∈ j ''ᵁ C.liftOpen ⟨W, h⟩ ↔ ∃ x ∈ W, L.reduction x = y := by
  have hpt : ∀ z, j (C.lift.reduction z) = L.reduction (U.ι z) := fun z => by
    simpa only [Scheme.Hom.comp_apply] using congrArg (fun φ : U.toScheme ⟶ L.Y => φ z) hred
  rw [← SetLike.mem_coe, Scheme.Hom.coe_image, Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨z, rfl⟩ := hs t
    have hz : z ∈ C.lift.reduction ⁻¹ᵁ C.liftOpen ⟨W, h⟩ := (Scheme.Hom.mem_preimage _).2 ht
    rw [C.liftOpen_reduce] at hz
    exact ⟨U.ι z, hz, (hpt z).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hz : (⟨x, h hx⟩ : U) ∈ C.lift.reduction ⁻¹ᵁ C.liftOpen ⟨W, h⟩ := by
      rw [C.liftOpen_reduce]
      exact hx
    exact ⟨C.lift.reduction ⟨x, h hx⟩, hz, hpt _⟩

end Points

private theorem appLE_eq_of_eq {X Y : Scheme.{u}} {g g' : X ⟶ Y} (h : g = g') {U : Y.Opens}
    {V : X.Opens} (e : V ≤ g ⁻¹ᵁ U) (e' : V ≤ g' ⁻¹ᵁ U) : g.appLE U V e = g'.appLE U V e' := by
  subst h
  rfl

private theorem appLE_comp_appLE_of_eq {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (hfg : f ≫ g = h) {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (e₃ : W ≤ h ⁻¹ᵁ U) :
    g.appLE U V e₁ ≫ f.appLE V W e₂ = h.appLE U W e₃ := by
  subst hfg
  exact Scheme.Hom.appLE_comp_appLE f g U V W e₁ e₂

private theorem isIso_appLE_image {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    {U : Y.Opens} {V : X.Opens} (hU : U = g ''ᵁ V) (e : V ≤ g ⁻¹ᵁ U) :
    IsIso (g.appLE U V e) := by
  subst hU
  rw [← Scheme.Hom.appIso_hom']
  infer_instance

section SectionMaps

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}

/-- Ring maps from the chart sections of `A'` to those of `A`, reducing to the identity and
compatible with the base and with restriction. -/
private structure SectionMap (A A' : LiftAtlas π f K) where
  map : ∀ i {W : X.Opens} (hi : W ≤ K.U i), A'.ring i hi ⟶ A.ring i hi
  map_reduce : ∀ i {W : X.Opens} (hi : W ≤ K.U i),
    map i hi ≫ (A.chart i).reduce hi = (A'.chart i).reduce hi
  map_overBase : ∀ i {W : X.Opens} (hi : W ≤ K.U i),
    (A'.chart i).lift.g.appLE ⊤ ((A'.chart i).liftOpen ⟨W, hi⟩) le_top ≫ map i hi =
      (A.chart i).lift.g.appLE ⊤ ((A.chart i).liftOpen ⟨W, hi⟩) le_top
  map_res : ∀ i {V W : X.Opens} (l : V ≤ W) (hi : W ≤ K.U i),
    map i hi ≫ A.res i l hi = A'.res i l hi ≫ map i (l.trans hi)

/-- The section maps carry the transitions `e'` of `A'` to the transitions `e` of `A`. -/
private def SectionMap.Intertwines {A A' : LiftAtlas π f K} (P : SectionMap A A')
    (e : A.Transitions) (e' : A'.Transitions) : Prop :=
  ∀ i k (W : X.Opens) (hi : W ≤ K.U i) (hk : W ≤ K.U k),
    P.map k hk ≫ (e.app i k W hi hk).hom = (e'.app i k W hi hk).hom ≫ P.map i hi

private def SectionMap.id (A : LiftAtlas π f K) : SectionMap A A where
  map _ _ _ := 𝟙 _
  map_reduce _ _ _ := Category.id_comp _
  map_overBase _ _ _ := Category.comp_id _
  map_res _ _ _ _ _ := by rw [Category.id_comp, Category.comp_id]

private theorem SectionMap.id_intertwines (A : LiftAtlas π f K) (e : A.Transitions) :
    (SectionMap.id A).Intertwines e e := fun _ _ _ _ _ => by
  change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- Two realizations of one marked lift on two atlases of the same cover give intertwining
section maps: the chart embeddings have the same images, so each chart of `A` maps into the
corresponding chart of `A'` over the global lift. -/
private theorem exists_sectionMap_of_realizes (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) {A A' : LiftAtlas π f K} {e : A.Transitions}
    {e' : A'.Transitions} {L : MarkedSmoothLift f π} (h : e.Realizes L) (h' : e'.Realizes L) :
    ∃ P : SectionMap A A', P.Intertwines e e' := by
  obtain ⟨j, hj, hbase, hred, hcomp⟩ := h
  obtain ⟨j', hj', hbase', hred', hcomp'⟩ := h'
  have hs : ∀ i, Function.Surjective (A.chart i).lift.reduction := fun i =>
    surjective_reduction hπ hI _
  have hs' : ∀ i, Function.Surjective (A'.chart i).lift.reduction := fun i =>
    surjective_reduction hπ hI _
  have hpt : ∀ i z, j i ((A.chart i).lift.reduction z) = L.reduction ((K.U i).ι z) :=
    fun i z => by
      simpa only [Scheme.Hom.comp_apply] using
        congrArg (fun φ : (K.U i).toScheme ⟶ L.Y => φ z) (hred i)
  have hpt' : ∀ i z, j' i ((A'.chart i).lift.reduction z) = L.reduction ((K.U i).ι z) :=
    fun i z => by
      simpa only [Scheme.Hom.comp_apply] using
        congrArg (fun φ : (K.U i).toScheme ⟶ L.Y => φ z) (hred' i)
  have hrange : ∀ i, Set.range (j i) ⊆ Set.range (j' i) := by
    rintro i y ⟨t, rfl⟩
    obtain ⟨z, rfl⟩ := hs i t
    exact ⟨(A'.chart i).lift.reduction z, by rw [hpt' i z, hpt i z]⟩
  let ψ : ∀ i, (A.chart i).lift.Y ⟶ (A'.chart i).lift.Y := fun i =>
    haveI := hj' i
    IsOpenImmersion.lift (j' i) (j i) (hrange i)
  have hfac : ∀ i, ψ i ≫ j' i = j i := fun i => by
    have := hj' i
    exact IsOpenImmersion.lift_fac _ _ _
  have hψred : ∀ i, (A.chart i).lift.reduction ≫ ψ i = (A'.chart i).lift.reduction :=
    fun i => by
      have := hj' i
      rw [← cancel_mono (j' i), Category.assoc, hfac, hred, hred']
  have hψg : ∀ i, ψ i ≫ (A'.chart i).lift.g = (A.chart i).lift.g := fun i => by
    rw [← hbase' i, ← Category.assoc, hfac, hbase]
  have hle : ∀ i {W : X.Opens} (hi : W ≤ K.U i),
      (A.chart i).liftOpen ⟨W, hi⟩ ≤ ψ i ⁻¹ᵁ (A'.chart i).liftOpen ⟨W, hi⟩ := by
    intro i W hi t ht
    obtain ⟨z, rfl⟩ := hs i t
    have hz : z ∈ (A.chart i).lift.reduction ⁻¹ᵁ (A.chart i).liftOpen ⟨W, hi⟩ :=
      (Scheme.Hom.mem_preimage _).2 ht
    rw [(A.chart i).liftOpen_reduce] at hz
    have hz' : z ∈ (A'.chart i).lift.reduction ⁻¹ᵁ (A'.chart i).liftOpen ⟨W, hi⟩ := by
      rw [(A'.chart i).liftOpen_reduce]
      exact hz
    rw [Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hψred]
    exact (Scheme.Hom.mem_preimage _).1 hz'
  have himg : ∀ i {W : X.Opens} (hi : W ≤ K.U i),
      (haveI := hj i; j i ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩) =
        (haveI := hj' i; j' i ''ᵁ (A'.chart i).liftOpen ⟨W, hi⟩) := fun i W hi => by
    have := hj i
    have := hj' i
    refine SetLike.ext fun y => ?_
    rw [mem_image_liftOpen (hs i) (j i) (hred i) hi,
      mem_image_liftOpen (hs' i) (j' i) (hred' i) hi]
  refine ⟨⟨fun i {W} hi => (ψ i).appLE _ _ (hle i hi), fun i {W} hi => ?_, fun i {W} hi => ?_,
    fun i {V W} l hi => ?_⟩, ?_⟩
  · show (ψ i).appLE _ _ (hle i hi) ≫ (A.chart i).reduce hi = (A'.chart i).reduce hi
    unfold ChartLift.reduce
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ X.restrictFunctorΓ.hom.app (op W))
      (appLE_comp_appLE_of_eq (by rw [Category.assoc, hψred]) _ _ _)
  · show _ ≫ (ψ i).appLE _ _ (hle i hi) = _
    exact appLE_comp_appLE_of_eq (hψg i) _ _ _
  · show (ψ i).appLE _ _ (hle i hi) ≫ A.res i l hi =
      A'.res i l hi ≫ (ψ i).appLE _ _ (hle i (l.trans hi))
    unfold LiftAtlas.res
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  · intro i k W hi hk
    have := hj i
    have := hj k
    have := hj' i
    have := hj' k
    obtain ⟨h₁, hc⟩ := hcomp i k W hi hk
    obtain ⟨h₁', hc'⟩ := hcomp' i k W hi hk
    have key : ∀ (V : L.Y.Opens) (_ : V = j i ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩)
        (p₁ : (A.chart k).liftOpen ⟨W, hk⟩ ≤ j k ⁻¹ᵁ V)
        (p₂ : (A.chart i).liftOpen ⟨W, hi⟩ ≤ j i ⁻¹ᵁ V),
        (j k).appLE V _ p₁ ≫ (e.app i k W hi hk).hom = (j i).appLE V _ p₂ := by
      rintro V rfl p₁ p₂
      exact hc
    have pf : (A'.chart k).liftOpen ⟨W, hk⟩ ≤
        j' k ⁻¹ᵁ (j' i ''ᵁ (A'.chart i).liftOpen ⟨W, hi⟩) := by
      rw [h₁', Scheme.Hom.preimage_image_eq]
    have p₁ : (A.chart k).liftOpen ⟨W, hk⟩ ≤
        j k ⁻¹ᵁ (j' i ''ᵁ (A'.chart i).liftOpen ⟨W, hi⟩) := by
      rw [← himg i hi, h₁, Scheme.Hom.preimage_image_eq]
    have p₂ : (A.chart i).liftOpen ⟨W, hi⟩ ≤
        j i ⁻¹ᵁ (j' i ''ᵁ (A'.chart i).liftOpen ⟨W, hi⟩) := by
      rw [← himg i hi, Scheme.Hom.preimage_image_eq]
    have p₃ : (A'.chart i).liftOpen ⟨W, hi⟩ ≤
        j' i ⁻¹ᵁ (j' i ''ᵁ (A'.chart i).liftOpen ⟨W, hi⟩) := by
      rw [Scheme.Hom.preimage_image_eq]
    have := isIso_appLE_image (j' k) h₁' pf
    change (ψ k).appLE _ _ (hle k hk) ≫ _ = _ ≫ (ψ i).appLE _ _ (hle i hi)
    rw [← cancel_epi ((j' k).appLE _ _ pf)]
    calc (j' k).appLE _ _ pf ≫ (ψ k).appLE _ _ (hle k hk) ≫ (e.app i k W hi hk).hom
        = (j k).appLE _ _ p₁ ≫ (e.app i k W hi hk).hom :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (e.app i k W hi hk).hom)
            (appLE_comp_appLE_of_eq (hfac k) pf (hle k hk) p₁))
      _ = (j i).appLE _ _ p₂ := key _ (himg i hi).symm p₁ p₂
      _ = (j' i).appLE _ _ p₃ ≫ (ψ i).appLE _ _ (hle i hi) :=
          (appLE_comp_appLE_of_eq (hfac i) p₃ (hle i hi) p₂).symm
      _ = (j' k).appLE _ _ pf ≫ (e'.app i k W hi hk).hom ≫ (ψ i).appLE _ _ (hle i hi) :=
          (congrArg (· ≫ (ψ i).appLE _ _ (hle i hi)) hc').symm.trans (Category.assoc _ _ _)

end SectionMaps

section Classes

open Stacks.CategoryTheory.CechComplex

variable {R' : Type u} [CommRing R'] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of R'))
variable (I : Type u) [AddCommGroup I] [Module R' I] {K : X.OrderedAffineCover}

private theorem derivationsOn_sub_apply {U : X.Opens} (x y : derivationsOn p I U)
    (W : {W : X.Opens // W ≤ U ∧ IsAffineOpen W}) (u : Γ(X, W.val)) :
    (x - y).val W u = x.val W u - y.val W u := by
  let _ := sectionAlg p W.val
  rw [Submodule.coe_sub, Pi.sub_apply, sub_apply]

private theorem derivationPresheaf_map_map {U₁ U₂ U₃ : X.Opens} (f₁ : U₂ ⟶ U₁) (f₂ : U₃ ⟶ U₂)
    (f₃ : U₃ ⟶ U₁) (s : (derivationPresheaf p I).obj (op U₁)) :
    ((derivationPresheaf p I).map f₂.op).hom (((derivationPresheaf p I).map f₁.op).hom s) =
      ((derivationPresheaf p I).map f₃.op).hom s :=
  Subtype.ext rfl

private theorem derivationPresheaf_map_val {U V : X.Opens} (g : V ⟶ U)
    (x : (derivationPresheaf p I).obj (op U)) (W : {W : X.Opens // W ≤ V ∧ IsAffineOpen W}) :
    (((derivationPresheaf p I).map g.op).hom x).val W =
      x.val ⟨W.val, W.2.1.trans (leOfHom g), W.2.2⟩ :=
  rfl

private theorem cech_d_zero (c : (derivationCech p I K).X 0)
    (γ : ∀ i, derivationsOn p I (K.U i))
    (hc : ∀ x : Fin 1 → K.ι, (π K.U (derivationPresheaf p I) 0 x).hom c =
      ((derivationPresheaf p I).map (interπ K.U x 0).op).hom (-(γ (x 0))))
    (y : Fin 2 → K.ι) :
    (π K.U (derivationPresheaf p I) 1 y).hom (((derivationCech p I K).d 0 1).hom c) =
      ((derivationPresheaf p I).map (interπ K.U y 0).op).hom (γ (y 0)) -
        ((derivationPresheaf p I).map (interπ K.U y 1).op).hom (γ (y 1)) := by
  have e1 : (π K.U (derivationPresheaf p I) 1 y).hom (((derivationCech p I K).d 0 1).hom c) =
      ((derivationPresheaf p I).map (interMap K.U y fun _ ↦ 1).op).hom
          ((π K.U (derivationPresheaf p I) 0 (fun _ ↦ y 1)).hom c) -
        ((derivationPresheaf p I).map (interMap K.U y fun _ ↦ 0).op).hom
          ((π K.U (derivationPresheaf p I) 0 (fun _ ↦ y 0)).hom c) :=
    ConcreteCategory.congr_hom (d_zero_comp_π K.U (derivationPresheaf p I) y) c
  rw [e1, hc, hc]
  refine (congrArg₂ (fun a b => a - b)
    (derivationPresheaf_map_map p I _ _ (interπ K.U y 1) (-(γ (y 1))))
    (derivationPresheaf_map_map p I _ _ (interπ K.U y 0) (-(γ (y 0))))).trans ?_
  exact (congrArg₂ (fun a b => a - b)
    (map_neg ((derivationPresheaf p I).map (interπ K.U y 1).op).hom (γ (y 1)))
    (map_neg ((derivationPresheaf p I).map (interπ K.U y 0).op).hom (γ (y 0)))).trans
    (neg_sub_neg _ _)

private theorem components_sub_eq {U : X.Opens} (x y x' y' : derivationsOn p I U)
    (h : ∀ (W : X.Opens) (hs : W ≤ U) (hW : IsAffineOpen W) (u : Γ(X, W)),
      x.val ⟨W, hs, hW⟩ u - y.val ⟨W, hs, hW⟩ u = x'.val ⟨W, hs, hW⟩ u - y'.val ⟨W, hs, hW⟩ u) :
    x - y = x' - y' := by
  refine Subtype.ext (funext fun W => ?_)
  let _ := sectionAlg p W.val
  refine Derivation.ext fun u => ?_
  rw [derivationsOn_sub_apply p I x y W u, derivationsOn_sub_apply p I x' y' W u]
  exact h W.val W.2.1 W.2.2 u

private theorem homologyπ_eq_of_sub_eq_d {C : CochainComplex (ModuleCat.{u} R') ℕ}
    (a b : C.cycles 1) (c : C.X 0)
    (h : (C.iCycles 1).hom a - (C.iCycles 1).hom b = (C.d 0 1).hom c) :
    (C.homologyπ 1).hom a = (C.homologyπ 1).hom b := by
  have hz : a - b = (C.toCycles 0 1).hom c := by
    apply (ModuleCat.mono_iff_injective (C.iCycles 1)).mp inferInstance
    have he : (C.iCycles 1).hom ((C.toCycles 0 1).hom c) = (C.d 0 1).hom c :=
      ConcreteCategory.congr_hom (C.toCycles_i 0 1) c
    rw [map_sub, he, h]
  have hu : (C.homologyπ 1).hom ((C.toCycles 0 1).hom c) = 0 :=
    ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ (i := 0) (j := 1)) c
  rw [← sub_eq_zero, ← map_sub, hz, hu]

private theorem cech_ext_one {v w : (derivationCech p I K).X 1}
    (h : ∀ s : Fin 2 → K.ι, (π K.U (derivationPresheaf p I) 1 s).hom v =
      (π K.U (derivationPresheaf p I) 1 s).hom w) : v = w := by
  have he : ModuleCat.ofHom (LinearMap.toSpanSingleton R' _ v) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R' _ w) := by
    apply hom_ext K.U (derivationPresheaf p I)
    intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (π K.U (derivationPresheaf p I) 1 s).hom (r • v) =
      (π K.U (derivationPresheaf p I) 1 s).hom (r • w)
    rw [map_smul, map_smul, h s]
  exact (LinearMap.toSpanSingleton_apply_one R' _ _).symm.trans
    ((ConcreteCategory.congr_hom he (1 : R')).trans (LinearMap.toSpanSingleton_apply_one R' _ _))

private theorem exists_cochain_zero (γ : ∀ i, derivationsOn p I (K.U i)) :
    ∃ c : (derivationCech p I K).X 0, ∀ x : Fin 1 → K.ι,
      (π K.U (derivationPresheaf p I) 0 x).hom c =
        ((derivationPresheaf p I).map (interπ K.U x 0).op).hom (-(γ (x 0))) := by
  let g : ∀ x : Fin 1 → K.ι,
      ModuleCat.of R' R' ⟶ (derivationPresheaf p I).obj (op (inter K.U x)) := fun x =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton R' (derivationsOn p I (inter K.U x))
      (((derivationPresheaf p I).map (interπ K.U x 0).op).hom (-(γ (x 0)))))
  refine ⟨(lift K.U (derivationPresheaf p I) g).hom 1, fun x => ?_⟩
  have h1 : (lift K.U (derivationPresheaf p I) g ≫ π K.U (derivationPresheaf p I) 0 x).hom 1 =
      (g x).hom 1 := by
    rw [lift_comp_π]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  refine h1.trans ?_
  exact LinearMap.toSpanSingleton_apply_one R' (derivationsOn p I (inter K.U x)) _

/-- Two degree-one cycles of the derivation Čech complex whose components differ, on every
affine open of every ordered overlap, by `γ (s 0) - γ (s 1)` have the same class. -/
private theorem homologyπ_eq_of_components (a b : (derivationCech p I K).cycles 1)
    (γ : ∀ i, derivationsOn p I (K.U i))
    (h : ∀ (s : Fin 2 → K.ι) (W : X.Opens) (hs : W ≤ inter K.U s) (hW : IsAffineOpen W)
      (u : Γ(X, W)),
      ((π K.U (derivationPresheaf p I) 1 s).hom
          (((derivationCech p I K).iCycles 1).hom a)).val ⟨W, hs, hW⟩ u -
        ((π K.U (derivationPresheaf p I) 1 s).hom
          (((derivationCech p I K).iCycles 1).hom b)).val ⟨W, hs, hW⟩ u =
      (((derivationPresheaf p I).map (interπ K.U s 0).op).hom (γ (s 0))).val ⟨W, hs, hW⟩ u -
        (((derivationPresheaf p I).map (interπ K.U s 1).op).hom (γ (s 1))).val ⟨W, hs, hW⟩ u) :
    ((derivationCech p I K).homologyπ 1).hom a = ((derivationCech p I K).homologyπ 1).hom b := by
  obtain ⟨c, hc⟩ := exists_cochain_zero p I γ
  refine homologyπ_eq_of_sub_eq_d a b c (cech_ext_one p I fun s => ?_)
  rw [map_sub, cech_d_zero p I c γ hc s]
  exact components_sub_eq p I _ _ _ _ fun W hs hW u => h s W hs hW u


/-- Two degree-one cycles of the derivation Čech complex with the same class have components
differing, on every affine open of every ordered overlap, by `γ (s 0) - γ (s 1)` for some
chartwise derivations `γ`. -/
private theorem exists_components_of_homologyπ_eq (a b : (derivationCech p I K).cycles 1)
    (h : ((derivationCech p I K).homologyπ 1).hom a =
      ((derivationCech p I K).homologyπ 1).hom b) :
    ∃ γ : ∀ i, derivationsOn p I (K.U i), ∀ (s : Fin 2 → K.ι) (W : X.Opens)
      (hs : W ≤ inter K.U s) (hW : IsAffineOpen W) (u : Γ(X, W)),
      ((π K.U (derivationPresheaf p I) 1 s).hom
          (((derivationCech p I K).iCycles 1).hom a)).val ⟨W, hs, hW⟩ u -
        ((π K.U (derivationPresheaf p I) 1 s).hom
          (((derivationCech p I K).iCycles 1).hom b)).val ⟨W, hs, hW⟩ u =
      (((derivationPresheaf p I).map (interπ K.U s 0).op).hom (γ (s 0))).val ⟨W, hs, hW⟩ u -
        (((derivationPresheaf p I).map (interπ K.U s 1).op).hom (γ (s 1))).val ⟨W, hs, hW⟩ u := by
  let C := derivationCech p I K
  have hz : (C.homologyπ 1).hom (a - b) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.2 h
  have hex : (ShortComplex.mk (C.toCycles 0 1) (C.homologyπ 1)
      (C.toCycles_comp_homologyπ 0 1)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      (C.homologyIsCokernel 0 1 (CochainComplex.prev_nat_succ 0))
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex (a - b) hz
  have hd : (C.d 0 1).hom c = (C.iCycles 1).hom a - (C.iCycles 1).hom b := by
    rw [← map_sub]
    change (C.d 0 1).hom c = (C.iCycles 1).hom (a - b)
    rw [← hc, ← C.toCycles_i 0 1]
    rfl
  let γ : ∀ i, derivationsOn p I (K.U i) := fun i =>
    -(((derivationPresheaf p I).map (homOfLE (inter_eq_single K.U (fun _ : Fin 1 => i)).ge).op).hom
      ((π K.U (derivationPresheaf p I) 0 (fun _ => i)).hom c))
  have hc' : ∀ x : Fin 1 → K.ι, (π K.U (derivationPresheaf p I) 0 x).hom c =
      ((derivationPresheaf p I).map (interπ K.U x 0).op).hom (-(γ (x 0))) := by
    intro x
    obtain ⟨i, rfl⟩ : ∃ i, x = fun _ => i := ⟨x 0, funext fun j => congrArg x (Subsingleton.elim j 0)⟩
    have hneg : (-(γ i) : ↑((derivationPresheaf p I).obj (op (K.U i)))) =
        ((derivationPresheaf p I).map
          (homOfLE (inter_eq_single K.U (fun _ : Fin 1 => i)).ge).op).hom
          ((π K.U (derivationPresheaf p I) 0 (fun _ => i)).hom c) :=
      neg_neg _
    refine Eq.trans ?_ (congrArg (fun z => ((derivationPresheaf p I).map
      (interπ K.U (fun _ : Fin 1 => i) 0).op).hom z) hneg).symm
    exact Subtype.ext rfl
  refine ⟨γ, fun s W hs hW u => ?_⟩
  have he : (π K.U (derivationPresheaf p I) 1 s).hom ((C.iCycles 1).hom a) -
      (π K.U (derivationPresheaf p I) 1 s).hom ((C.iCycles 1).hom b) =
      ((derivationPresheaf p I).map (interπ K.U s 0).op).hom (γ (s 0)) -
        ((derivationPresheaf p I).map (interπ K.U s 1).op).hom (γ (s 1)) := by
    rw [← map_sub, ← hd]
    exact cech_d_zero p I c γ hc' s
  have h1 := congrArg (fun x => x.val ⟨W, hs, hW⟩ u) he
  exact (derivationsOn_sub_apply p I _ _ _ _).symm.trans
    (h1.trans (derivationsOn_sub_apply p I _ _ _ _))

end Classes

section Compare

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
variable {A A' : LiftAtlas π f K}

/-- A section map as a map of algebras over the larger base. -/
private def SectionMap.algHom (P : SectionMap A A') (i : K.ι) {W : X.Opens} (hi : W ≤ K.U i) :
    letI := sectionAlg (A'.chart i).lift.g ((A'.chart i).liftOpen ⟨W, hi⟩)
    letI := sectionAlg (A.chart i).lift.g ((A.chart i).liftOpen ⟨W, hi⟩)
    A'.ring i hi →ₐ[R'] A.ring i hi :=
  letI := sectionAlg (A'.chart i).lift.g ((A'.chart i).liftOpen ⟨W, hi⟩)
  letI := sectionAlg (A.chart i).lift.g ((A.chart i).liftOpen ⟨W, hi⟩)
  { __ := (P.map i hi).hom
    commutes' := fun r => congrArg
      (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom r)) (P.map_overBase i hi) }

/-- A section map fixes the ideal sections. -/
private theorem SectionMap.map_coeff (P : SectionMap A A') (i : K.ι) {W : X.Opens}
    (hi : W ≤ K.U i) (hW : IsAffineOpen W)
    (v : letI := sectionAlg (f ≫ σ[π]) W; Γ(X, W) ⊗[R'] RingHom.ker π) :
    (P.map i hi).hom ((A'.idealSections i W hi hW).coeff v) =
      (A.idealSections i W hi hW).coeff v := by
  let _ := sectionAlg (f ≫ σ[π]) W
  let _ := sectionAlg (A.chart i).lift.g ((A.chart i).liftOpen ⟨W, hi⟩)
  let _ := sectionAlg (A'.chart i).lift.g ((A'.chart i).liftOpen ⟨W, hi⟩)
  let M := A'.idealSections i W hi hW
  let N := A.idealSections i W hi hW
  have h := Support.map_coefficient (q := ((A'.chart i).reduce hi).hom)
    (q' := ((A.chart i).reduce hi).hom)
    (hq := M.surj) (c := M.coeff) (c' := N.coeff) (hc := M.coeff_tmul) (hc' := N.coeff_tmul)
    (P.algHom i hi) (AlgHom.id R' Γ(X, W))
    (fun x => (congrArg (fun m : A'.ring i hi ⟶ Γ(X, W) => m.hom x) (P.map_reduce i hi)).symm) v
  change (P.map i hi).hom (M.coeff v) =
    N.coeff (TensorProduct.map (LinearMap.id : Γ(X, W) →ₗ[R'] Γ(X, W)) LinearMap.id v) at h
  simpa only [TensorProduct.map_id, LinearMap.id_apply] using h

/-- Two section maps differ by a derivation on each affine open of a chart. -/
private theorem exists_derivation_sub (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (P P₀ : SectionMap A A') (i : K.ι) {W : X.Opens}
    (hi : W ≤ K.U i) (hW : IsAffineOpen W) :
    ∃ D : derivationsAt (f ≫ σ[π]) (RingHom.ker π) W, ∀ y : A'.ring i hi,
      (A.idealSections i W hi hW).coeff (D (((A'.chart i).reduce hi).hom y)) =
        (P.map i hi).hom y - (P₀.map i hi).hom y := by
  let _ := sectionAlg (f ≫ σ[π]) W
  let _ := sectionAlg (A.chart i).lift.g ((A.chart i).liftOpen ⟨W, hi⟩)
  let _ := sectionAlg (A'.chart i).lift.g ((A'.chart i).liftOpen ⟨W, hi⟩)
  let M := A'.idealSections i W hi hW
  let N := A.idealSections i W hi hW
  exact Support.exists_differenceDerivation
    (q := Support.reductionAlgHom (A := A') hi
      (AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero (A'.chart i) hi hπ hI hW))
    (q' := Support.reductionAlgHom (A := A) hi
      (AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero (A.chart i) hi hπ hI hW))
    M.surj N.surj M.coeff N.coeff M.coeff_tmul N.coeff_tmul M.range_eq_ker N.range_eq_ker
    N.injective (P.algHom i hi) (P₀.algHom i hi)
    (fun x => congrArg (fun m : A'.ring i hi ⟶ Γ(X, W) => m.hom x) (P.map_reduce i hi))
    (fun x => congrArg (fun m : A'.ring i hi ⟶ Γ(X, W) => m.hom x) (P₀.map_reduce i hi))

open Stacks.CategoryTheory.CechComplex (inter interπ) in
/-- Intertwining section maps for `(e, e')` and `(e₀, e₀')` give the change cycles from `e₀`
to `e` and from `e₀'` to `e'` the same class. -/
private theorem homologyπ_eq_of_sectionMaps (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) {e₀ e : A.Transitions} {e₀' e' : A'.Transitions}
    (P P₀ : SectionMap A A') (hP : P.Intertwines e e') (hP₀ : P₀.Intertwines e₀ e₀')
    (z z' : (derivationCech (f ≫ σ[π]) (RingHom.ker π) K).cycles 1)
    (hz : e₀.ChangesBy e z) (hz' : e₀'.ChangesBy e' z') :
    ((derivationCech (f ≫ σ[π]) (RingHom.ker π) K).homologyπ 1).hom z =
      ((derivationCech (f ≫ σ[π]) (RingHom.ker π) K).homologyπ 1).hom z' := by
  choose D hD using fun i (W : X.Opens) (hi : W ≤ K.U i) (hW : IsAffineOpen W) =>
    exists_derivation_sub hπ hI P P₀ i hi hW
  obtain ⟨γ, hγ⟩ : ∃ γ : ∀ i, derivationsOn (f ≫ σ[π]) (RingHom.ker π) (K.U i),
      ∀ (s : Fin 2 → K.ι) (a : Fin 2) (W : X.Opens) (hs : W ≤ inter K.U s)
        (hW : IsAffineOpen W),
        (((derivationPresheaf (f ≫ σ[π]) (RingHom.ker π)).map (interπ K.U s a).op).hom
          (γ (s a))).val ⟨W, hs, hW⟩ = D (s a) W (hs.trans (leOfHom (interπ K.U s a))) hW := by
    refine ⟨fun i => ⟨fun W => D i W.val W.2.1 W.2.2, ?_⟩, fun _ _ _ _ _ => rfl⟩
    intro V W l x
    obtain ⟨y, rfl⟩ := (A'.idealSections i W.val W.2.1 W.2.2).surj x
    apply (A.idealSections i V.val V.2.1 V.2.2).injective
    have hr : (sectionRes (f ≫ σ[π]) l) (((A'.chart i).reduce W.2.1).hom y) =
        ((A'.chart i).reduce V.2.1).hom ((A'.res i l W.2.1).hom y) :=
      (congrArg (fun m => m.hom y) (Support.chartReduce_res (A := A') l W.2.1)).symm
    have h1 : (A.res i l W.2.1).hom ((P.map i W.2.1).hom y) =
        (P.map i V.2.1).hom ((A'.res i l W.2.1).hom y) :=
      congrArg (fun m => m.hom y) (P.map_res i l W.2.1)
    have h2 : (A.res i l W.2.1).hom ((P₀.map i W.2.1).hom y) =
        (P₀.map i V.2.1).hom ((A'.res i l W.2.1).hom y) :=
      congrArg (fun m => m.hom y) (P₀.map_res i l W.2.1)
    change (A.idealSections i V.val V.2.1 V.2.2).coeff
        (restrictIdealCoefficient (f ≫ σ[π]) (RingHom.ker π) l
          (D i W.val W.2.1 W.2.2 (((A'.chart i).reduce W.2.1).hom y))) =
      (A.idealSections i V.val V.2.1 V.2.2).coeff
        (D i V.val V.2.1 V.2.2 ((sectionRes (f ≫ σ[π]) l) (((A'.chart i).reduce W.2.1).hom y)))
    rw [← Support.res_idealCoefficient (A := A) l W.2.1 V.2.2 W.2.2, hD, hr, hD, map_sub, h1, h2]
  refine homologyπ_eq_of_components _ _ z z' γ ?_
  intro s W hs hW u
  have hi : W ≤ K.U (s 0) := hs.trans (leOfHom (interπ K.U s 0))
  have hk : W ≤ K.U (s 1) := hs.trans (leOfHom (interπ K.U s 1))
  obtain ⟨y, rfl⟩ := (A'.idealSections (s 1) W hk hW).surj u
  apply (A.idealSections (s 0) W hi hW).injective
  rw [hγ s 0 W hs hW, hγ s 1 W hs hW, map_sub, map_sub]
  have h1 := hz s W hs hW hi hk ((P₀.map (s 1) hk).hom y)
  have h2 := hz' s W hs hW hi hk y
  dsimp only at h1 h2
  have hred0 : ((A.chart (s 1)).reduce hk).hom ((P₀.map (s 1) hk).hom y) =
      ((A'.chart (s 1)).reduce hk).hom y :=
    congrArg (fun m => m.hom y) (P₀.map_reduce (s 1) hk)
  rw [hred0] at h1
  have E2 : (A.idealSections (s 0) W hi hW).coeff
      (((Stacks.CategoryTheory.CechComplex.π K.U
        (derivationPresheaf (f ≫ σ[π]) (RingHom.ker π)) 1 s).hom
        (((derivationCech (f ≫ σ[π]) (RingHom.ker π) K).iCycles 1).hom z')).val ⟨W, hs, hW⟩
          (((A'.chart (s 1)).reduce hk).hom y)) =
      (P.map (s 0) hi).hom ((e'.app (s 0) (s 1) W hi hk).hom y) -
        (P.map (s 0) hi).hom ((e₀'.app (s 0) (s 1) W hi hk).hom y) := by
    rw [← P.map_coeff (s 0) hi hW, ← h2, map_sub]
  have E3 : (A.idealSections (s 0) W hi hW).coeff
      (D (s 0) W hi hW (((A'.chart (s 1)).reduce hk).hom y)) =
      (P.map (s 0) hi).hom ((e₀'.app (s 0) (s 1) W hi hk).hom y) -
        (P₀.map (s 0) hi).hom ((e₀'.app (s 0) (s 1) W hi hk).hom y) := by
    rw [← Support.transition_app_reduce e₀' hi hk y]
    exact hD (s 0) W hi hW _
  have E4 : (A.idealSections (s 0) W hi hW).coeff
      (D (s 1) W hk hW (((A'.chart (s 1)).reduce hk).hom y)) =
      (e.app (s 0) (s 1) W hi hk).hom ((P.map (s 1) hk).hom y) -
        (e.app (s 0) (s 1) W hi hk).hom ((P₀.map (s 1) hk).hom y) := by
    rw [← Support.app_coefficient e hi hk hW, hD, map_sub]
  have E5 : (e.app (s 0) (s 1) W hi hk).hom ((P.map (s 1) hk).hom y) =
      (P.map (s 0) hi).hom ((e'.app (s 0) (s 1) W hi hk).hom y) :=
    congrArg (fun m => m.hom y) (hP (s 0) (s 1) W hi hk)
  have E6 : (e₀.app (s 0) (s 1) W hi hk).hom ((P₀.map (s 1) hk).hom y) =
      (P₀.map (s 0) hi).hom ((e₀'.app (s 0) (s 1) W hi hk).hom y) :=
    congrArg (fun m => m.hom y) (hP₀ (s 0) (s 1) W hi hk)
  rw [← h1, E2, E3, E4, E5, E6]
  ring

end Compare


section Twist

open Stacks.CategoryTheory.CechComplex (inter interπ inter_eq_inf)

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}

/-- Restriction from an affine open to a smaller affine open is an epimorphism of rings. -/
private theorem eq_of_presheaf_map_comp {Y : Scheme.{u}} {U V : Y.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (l : V ≤ U) {T : CommRingCat.{u}} {a b : Γ(Y, V) ⟶ T}
    (h : Y.presheaf.map (homOfLE l).op ≫ a = Y.presheaf.map (homOfLE l).op ≫ b) : a = b := by
  have hm : Spec.map (Y.presheaf.map (homOfLE l).op) ≫ hU.fromSpec = hV.fromSpec :=
    hU.map_fromSpec hV (homOfLE l).op
  have : Mono (Spec.map (Y.presheaf.map (homOfLE l).op)) := mono_of_mono_fac hm
  apply Spec.map_injective
  rw [← cancel_mono (Spec.map (Y.presheaf.map (homOfLE l).op)), ← Spec.map_comp,
    ← Spec.map_comp, h]

/-- Ring maps into the sections of a lifted open agree once they agree on all affine
subopens. -/
private theorem eq_of_res_affine (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (A : LiftAtlas π f K) (i : K.ι) {W : X.Opens}
    (hi : W ≤ K.U i) {T : CommRingCat.{u}} {a b : T ⟶ A.ring i hi}
    (h : ∀ (V : X.Opens) (l : V ≤ W), IsAffineOpen V → a ≫ A.res i l hi = b ≫ A.res i l hi) :
    a = b := by
  let C := A.chart i
  ext t
  refine TopCat.Sheaf.eq_of_locally_eq' C.lift.Y.sheaf
    (fun V : {V : X.Opens // V ≤ W ∧ IsAffineOpen V} => C.liftOpen ⟨V.1, V.2.1.trans hi⟩)
    (C.liftOpen ⟨W, hi⟩) (fun V => homOfLE (C.liftOpen.monotone V.2.1)) ?_ _ _
    (fun V => congrArg (fun m => m.hom t) (h V.1 V.2.1 V.2.2))
  intro y hy
  obtain ⟨x, rfl⟩ := surjective_reduction hπ hI C.lift y
  have hx : x ∈ C.lift.reduction ⁻¹ᵁ C.liftOpen ⟨W, hi⟩ := (Scheme.Hom.mem_preimage _).2 hy
  rw [C.liftOpen_reduce] at hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW : V ≤ W⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open ((Scheme.Hom.mem_preimage _).1 hx) W.2
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V, hVW, hV⟩, ?_⟩
  have hx' : x ∈ C.lift.reduction ⁻¹ᵁ C.liftOpen ⟨V, hVW.trans hi⟩ := by
    rw [C.liftOpen_reduce]
    exact (Scheme.Hom.mem_preimage _).2 hxV
  exact (Scheme.Hom.mem_preimage _).1 hx'

/-- Ideal sections reduce to zero. -/
private theorem reduce_coeff (A : LiftAtlas π f K) (i : K.ι) {W : X.Opens} (hi : W ≤ K.U i)
    (hW : IsAffineOpen W) (v : letI := sectionAlg (f ≫ σ[π]) W; Γ(X, W) ⊗[R'] RingHom.ker π) :
    ((A.chart i).reduce hi).hom ((A.idealSections i W hi hW).coeff v) = 0 :=
  RingHom.mem_ker.mp (show (A.idealSections i W hi hW).coeff v ∈
      (RingHom.ker ((A.chart i).reduce hi).hom : Set (A.ring i hi)) by
    rw [← (A.idealSections i W hi hW).range_eq_ker]
    exact Set.mem_range_self v)

/-- Translation of the sections of a lifted affine open by a derivation. -/
private noncomputable def twistIso (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (A : LiftAtlas π f K) (i : K.ι) {W : X.Opens} (hi : W ≤ K.U i) (hW : IsAffineOpen W)
    (D : derivationsAt (f ≫ σ[π]) (RingHom.ker π) W) : A.ring i hi ≅ A.ring i hi :=
  letI := sectionAlg (f ≫ σ[π]) W
  letI := sectionAlg (A.chart i).lift.g ((A.chart i).liftOpen ⟨W, hi⟩)
  (Support.translation (Support.reductionAlgHom (A := A) hi
      (AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero (A.chart i) hi hπ hI hW))
    (A.idealSections i W hi hW).surj (A.idealSections i W hi hW).coeff
    (A.idealSections i W hi hW).coeff_tmul D hI
    (A.idealSections i W hi hW).range_eq_ker).toRingEquiv.toCommRingCatIso

private theorem twistIso_hom_apply (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (A : LiftAtlas π f K) (i : K.ι) {W : X.Opens}
    (hi : W ≤ K.U i) (hW : IsAffineOpen W) (D : derivationsAt (f ≫ σ[π]) (RingHom.ker π) W)
    (x : A.ring i hi) :
    (twistIso hπ hI A i hi hW D).hom x =
      x + (A.idealSections i W hi hW).coeff (D (((A.chart i).reduce hi).hom x)) :=
  rfl

/-- The translation fixes the sections coming from the base. -/
private theorem twistIso_overBase (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (A : LiftAtlas π f K) (i : K.ι) {W : X.Opens}
    (hi : W ≤ K.U i) (hW : IsAffineOpen W) (D : derivationsAt (f ≫ σ[π]) (RingHom.ker π) W) :
    (A.chart i).lift.g.appLE ⊤ ((A.chart i).liftOpen ⟨W, hi⟩) le_top ≫
        (twistIso hπ hI A i hi hW D).hom =
      (A.chart i).lift.g.appLE ⊤ ((A.chart i).liftOpen ⟨W, hi⟩) le_top := by
  let _ := sectionAlg (f ≫ σ[π]) W
  let _ := sectionAlg (A.chart i).lift.g ((A.chart i).liftOpen ⟨W, hi⟩)
  ext t
  obtain ⟨r, rfl⟩ : ∃ r, (Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom r = t :=
    ⟨(Scheme.ΓSpecIso (CommRingCat.of R')).hom.hom t, by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]⟩
  change (twistIso hπ hI A i hi hW D).hom (algebraMap R' (A.ring i hi) r) =
    algebraMap R' (A.ring i hi) r
  have hr : ((A.chart i).reduce hi).hom (algebraMap R' (A.ring i hi) r) =
      algebraMap R' Γ(X, W) r :=
    (Support.reductionAlgHom (A := A) hi
      (AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero (A.chart i) hi hπ hI hW)).commutes r
  rw [twistIso_hom_apply, hr, D.map_algebraMap, map_zero, add_zero]

/-- The translations on two affine opens are compatible with restriction. -/
private theorem twistIso_res (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (A : LiftAtlas π f K) (i : K.ι)
    {V W : X.Opens} (l : V ≤ W) (hi : W ≤ K.U i) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (δ : derivationsOn (f ≫ σ[π]) (RingHom.ker π) (K.U i)) :
    (twistIso hπ hI A i hi hW (δ.val ⟨W, hi, hW⟩)).hom ≫ A.res i l hi =
      A.res i l hi ≫ (twistIso hπ hI A i (l.trans hi) hV (δ.val ⟨V, l.trans hi, hV⟩)).hom := by
  ext x
  have hr : (sectionRes (f ≫ σ[π]) l) (((A.chart i).reduce hi).hom x) =
      ((A.chart i).reduce (l.trans hi)).hom ((A.res i l hi).hom x) :=
    (congrArg (fun m => m.hom x) (Support.chartReduce_res (A := A) l hi)).symm
  change (A.res i l hi).hom ((twistIso hπ hI A i hi hW (δ.val ⟨W, hi, hW⟩)).hom x) =
    (twistIso hπ hI A i (l.trans hi) hV (δ.val ⟨V, l.trans hi, hV⟩)).hom ((A.res i l hi).hom x)
  rw [twistIso_hom_apply, twistIso_hom_apply, map_add,
    Support.res_idealCoefficient (A := A) l hi hV hW,
    δ.property ⟨V, l.trans hi, hV⟩ ⟨W, hi, hW⟩ l, hr]

/-- The automorphism of an affine scheme with given ring map on global sections. -/
private noncomputable def twistSpec {Y : Scheme.{u}} [IsAffine Y] (φ : Γ(Y, ⊤) ≅ Γ(Y, ⊤)) : Y ≅ Y :=
  Y.isoSpec ≪≫ Scheme.Spec.mapIso φ.op ≪≫ Y.isoSpec.symm

private theorem twistSpec_appTop {Y : Scheme.{u}} [IsAffine Y] (φ : Γ(Y, ⊤) ≅ Γ(Y, ⊤)) :
    (twistSpec φ).hom.appTop = φ.hom := by
  have h1 : Y.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).hom := Y.toSpecΓ_appTop
  have h2 : Y.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv := by
    rw [← cancel_epi (Scheme.ΓSpecIso Γ(Y, ⊤)).hom, Iso.hom_inv_id, ← h1,
      ← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
    rfl
  change (Y.isoSpec.hom ≫ Spec.map φ.hom ≫ Y.isoSpec.inv).appTop = φ.hom
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, h1, h2, Category.assoc,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-- On an open equal to the whole scheme, `appLE` is `appTop` up to the restriction iso. -/
private theorem appLE_eq_of_eq_top {Y : Scheme.{u}} (g : Y ⟶ Y) {V : Y.Opens} (hV : V = ⊤)
    (p : V ≤ g ⁻¹ᵁ V) :
    (Y.presheaf.mapIso (eqToIso hV).op).hom ≫ g.appLE V V p =
      g.appTop ≫ (Y.presheaf.mapIso (eqToIso hV).op).hom := by
  subst hV
  rw [Functor.mapIso_hom, Scheme.Hom.map_appLE, Scheme.Hom.appLE]
  rfl

/-- Global sections of a chart are the sections of its top lifted open. -/
private def chartTop (A : LiftAtlas π f K) (i : K.ι) :
    Γ((A.chart i).lift.Y, ⊤) ≅ A.ring i le_rfl :=
  (A.chart i).lift.Y.presheaf.mapIso (eqToIso (A.chart i).liftOpen_top).op

/-- The automorphism of a chart translating its sections by a derivation. -/
private noncomputable def chartTwist (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (A : LiftAtlas π f K) (i : K.ι) (δ : derivationsOn (f ≫ σ[π]) (RingHom.ker π) (K.U i)) :
    (A.chart i).lift.Y ≅ (A.chart i).lift.Y :=
  letI := (A.chart i).affine
  twistSpec (chartTop A i ≪≫
    twistIso hπ hI A i le_rfl (K.isAffineOpen i) (δ.val ⟨K.U i, le_rfl, K.isAffineOpen i⟩) ≪≫
      (chartTop A i).symm)

private theorem chartTwist_appTop (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (A : LiftAtlas π f K) (i : K.ι)
    (δ : derivationsOn (f ≫ σ[π]) (RingHom.ker π) (K.U i)) :
    (chartTwist hπ hI A i δ).hom.appTop = (chartTop A i).hom ≫
      (twistIso hπ hI A i le_rfl (K.isAffineOpen i) (δ.val ⟨K.U i, le_rfl, K.isAffineOpen i⟩)).hom ≫
        (chartTop A i).inv :=
  letI := (A.chart i).affine
  twistSpec_appTop _

private theorem chartTwist_g (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (A : LiftAtlas π f K) (i : K.ι)
    (δ : derivationsOn (f ≫ σ[π]) (RingHom.ker π) (K.U i)) :
    (chartTwist hπ hI A i δ).hom ≫ (A.chart i).lift.g = (A.chart i).lift.g := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, chartTwist_appTop]
  have h : (A.chart i).lift.g.appTop ≫ (chartTop A i).hom =
      (A.chart i).lift.g.appLE ⊤ ((A.chart i).liftOpen ⟨K.U i, le_rfl⟩) le_top :=
    rfl
  rw [← Category.assoc, h, ← Category.assoc, twistIso_overBase, ← h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private theorem reduction_chartTwist (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (A : LiftAtlas π f K) (i : K.ι)
    (δ : derivationsOn (f ≫ σ[π]) (RingHom.ker π) (K.U i)) :
    (A.chart i).lift.reduction ≫ (chartTwist hπ hI A i δ).hom = (A.chart i).lift.reduction := by
  have := (A.chart i).affine
  let red := (A.chart i).lift.reduction
  let τ := twistIso hπ hI A i le_rfl (K.isAffineOpen i) (δ.val ⟨K.U i, le_rfl, K.isAffineOpen i⟩)
  let ι := X.restrictFunctorΓ.hom.app (op (K.U i))
  have hh : X.homOfLE (le_refl (K.U i)) ≫ red = red := by
    rw [Scheme.homOfLE_rfl, Category.id_comp]
  have P' : (⊤ : (K.U i : Scheme.{u}).Opens) ≤ red ⁻¹ᵁ (A.chart i).liftOpen ⟨K.U i, le_rfl⟩ := by
    rw [(A.chart i).liftOpen_reduce, Scheme.Opens.ι_preimage_self]
  have hred : (A.chart i).reduce le_rfl = (chartTop A i).inv ≫ red.app ⊤ ≫ ι := by
    refine (congrArg (· ≫ ι) (appLE_eq_of_eq hh _ P')).trans ?_
    rw [chartTop, Functor.mapIso_inv, Scheme.Hom.app_eq_appLE]
    exact (congrArg (· ≫ ι) (Scheme.Hom.map_appLE red _ _)).symm.trans (Category.assoc _ _ _)
  have hτ : τ.hom ≫ (A.chart i).reduce le_rfl = (A.chart i).reduce le_rfl := by
    ext x
    change ((A.chart i).reduce le_rfl).hom (τ.hom x) = ((A.chart i).reduce le_rfl).hom x
    rw [twistIso_hom_apply, map_add, reduce_coeff, add_zero]
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, chartTwist_appTop]
  refine (cancel_mono ι).1 ?_
  calc (((chartTop A i).hom ≫ τ.hom ≫ (chartTop A i).inv) ≫ red.app ⊤) ≫ ι
      = (chartTop A i).hom ≫ τ.hom ≫ ((chartTop A i).inv ≫ red.app ⊤ ≫ ι) := by
        simp only [Category.assoc]
        exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
    _ = (chartTop A i).hom ≫ (A.chart i).reduce le_rfl := by rw [← hred, hτ]
    _ = red.app ⊤ ≫ ι := by rw [hred, Iso.hom_inv_id_assoc]

/-- A map fixing the reduction of a marked lift is the identity on points. -/
private theorem apply_eq_of_reduction_comp (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) {T : Scheme.{u}}
    {f' : T ⟶ Spec (CommRingCat.of R)} (M : MarkedSmoothLift f' π) (g : M.Y ⟶ M.Y)
    (hg : M.reduction ≫ g = M.reduction) (y : M.Y) : g y = y := by
  obtain ⟨x, rfl⟩ := surjective_reduction hπ hI M y
  simpa only [Scheme.Hom.comp_apply] using congrArg (fun φ : T ⟶ M.Y => φ x) hg

private theorem preimage_eq_of_reduction_comp (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) {T : Scheme.{u}}
    {f' : T ⟶ Spec (CommRingCat.of R)} (M : MarkedSmoothLift f' π) (g : M.Y ⟶ M.Y)
    (hg : M.reduction ≫ g = M.reduction) (O : M.Y.Opens) : g ⁻¹ᵁ O = O := by
  ext y
  change y ∈ g ⁻¹ᵁ O ↔ y ∈ O
  rw [Scheme.Hom.mem_preimage, apply_eq_of_reduction_comp hπ hI M g hg y]

private theorem image_eq_of_reduction_comp (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) {T : Scheme.{u}}
    {f' : T ⟶ Spec (CommRingCat.of R)} (M : MarkedSmoothLift f' π) (g : M.Y ⟶ M.Y)
    [IsOpenImmersion g] (hg : M.reduction ≫ g = M.reduction) (O : M.Y.Opens) :
    g ''ᵁ O = O := by
  ext y
  rw [Scheme.Hom.coe_image, Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (congrArg (· ∈ (O : Set M.Y)) (apply_eq_of_reduction_comp hπ hI M g hg t)).mpr ht
  · intro hy
    exact ⟨y, hy, apply_eq_of_reduction_comp hπ hI M g hg y⟩

/-- `appLE` of a chart endomorphism on a lifted open commutes with restriction. -/
private theorem appLE_res (A : LiftAtlas π f K) (i : K.ι)
    (g : (A.chart i).lift.Y ⟶ (A.chart i).lift.Y) {V W : X.Opens} (l : V ≤ W) (hi : W ≤ K.U i)
    (p : (A.chart i).liftOpen ⟨W, hi⟩ ≤ g ⁻¹ᵁ (A.chart i).liftOpen ⟨W, hi⟩)
    (p' : (A.chart i).liftOpen ⟨V, l.trans hi⟩ ≤ g ⁻¹ᵁ (A.chart i).liftOpen ⟨V, l.trans hi⟩) :
    g.appLE _ _ p ≫ A.res i l hi = A.res i l hi ≫ g.appLE _ _ p' := by
  unfold LiftAtlas.res
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

private theorem chartTwist_appLE_top (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (A : LiftAtlas π f K) (i : K.ι)
    (δ : derivationsOn (f ≫ σ[π]) (RingHom.ker π) (K.U i))
    (p : (A.chart i).liftOpen ⟨K.U i, le_rfl⟩ ≤
      (chartTwist hπ hI A i δ).hom ⁻¹ᵁ (A.chart i).liftOpen ⟨K.U i, le_rfl⟩) :
    (chartTwist hπ hI A i δ).hom.appLE _ _ p =
      (twistIso hπ hI A i le_rfl (K.isAffineOpen i) (δ.val ⟨K.U i, le_rfl, K.isAffineOpen i⟩)).hom := by
  have h1 := appLE_eq_of_eq_top (chartTwist hπ hI A i δ).hom (A.chart i).liftOpen_top p
  rw [← cancel_epi (chartTop A i).hom]
  refine h1.trans ?_
  rw [chartTwist_appTop]
  change ((chartTop A i).hom ≫ _ ≫ (chartTop A i).inv) ≫ (chartTop A i).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- On an affine open, the chart automorphism acts on sections by the translation. -/
private theorem chartTwist_appLE (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (A : LiftAtlas π f K) (i : K.ι)
    (δ : derivationsOn (f ≫ σ[π]) (RingHom.ker π) (K.U i)) {W : X.Opens} (hi : W ≤ K.U i)
    (hW : IsAffineOpen W)
    (p : (A.chart i).liftOpen ⟨W, hi⟩ ≤
      (chartTwist hπ hI A i δ).hom ⁻¹ᵁ (A.chart i).liftOpen ⟨W, hi⟩) :
    (chartTwist hπ hI A i δ).hom.appLE _ _ p =
      (twistIso hπ hI A i hi hW (δ.val ⟨W, hi, hW⟩)).hom := by
  have pU : (A.chart i).liftOpen ⟨K.U i, le_rfl⟩ ≤
      (chartTwist hπ hI A i δ).hom ⁻¹ᵁ (A.chart i).liftOpen ⟨K.U i, le_rfl⟩ :=
    (preimage_eq_of_reduction_comp hπ hI (A.chart i).lift _
      (reduction_chartTwist hπ hI A i δ) _).ge
  refine eq_of_presheaf_map_comp
    (AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero (A.chart i) le_rfl hπ hI
      (K.isAffineOpen i))
    (AbelianDeformAtlas.isAffineOpen_liftOpen_of_squareZero (A.chart i) hi hπ hI hW)
    ((A.chart i).liftOpen.monotone hi) ?_
  change A.res i hi le_rfl ≫ _ = A.res i hi le_rfl ≫ _
  rw [← appLE_res A i _ hi le_rfl pU p, chartTwist_appLE_top,
    twistIso_res hπ hI A i hi le_rfl hW (K.isAffineOpen i) δ]

/-- Chart automorphisms fixing the base and the reduction and intertwining two transition
families move a realization of one family to a realization of the other. -/
private theorem realizes_of_twist (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) {A : LiftAtlas π f K} {e₁ e₂ : A.Transitions}
    {L : MarkedSmoothLift f π} (hL : e₁.Realizes L)
    (β : ∀ i, (A.chart i).lift.Y ≅ (A.chart i).lift.Y)
    (hβg : ∀ i, (β i).hom ≫ (A.chart i).lift.g = (A.chart i).lift.g)
    (hβr : ∀ i, (A.chart i).lift.reduction ≫ (β i).hom = (A.chart i).lift.reduction)
    (hkey : ∀ i k W hi hk p₁ p₂,
      (β k).hom.appLE ((A.chart k).liftOpen ⟨W, hk⟩) ((A.chart k).liftOpen ⟨W, hk⟩) p₁ ≫
          (e₂.app i k W hi hk).hom =
        (e₁.app i k W hi hk).hom ≫
          (β i).hom.appLE ((A.chart i).liftOpen ⟨W, hi⟩) ((A.chart i).liftOpen ⟨W, hi⟩) p₂) :
    e₂.Realizes L := by
  obtain ⟨j, hj, hbase, hred, hcomp⟩ := hL
  have hj' : ∀ i, IsOpenImmersion ((β i).hom ≫ j i) := fun i => by
    have := hj i
    infer_instance
  have hpre : ∀ i (O : (A.chart i).lift.Y.Opens), (β i).hom ⁻¹ᵁ O = O := fun i =>
    preimage_eq_of_reduction_comp hπ hI (A.chart i).lift _ (hβr i)
  have himg : ∀ i (O : (A.chart i).lift.Y.Opens), ((β i).hom ≫ j i) ''ᵁ O = j i ''ᵁ O :=
    fun i O => by
      have := hj i
      rw [Scheme.Hom.comp_image, image_eq_of_reduction_comp hπ hI (A.chart i).lift _ (hβr i)]
  refine ⟨fun i => (β i).hom ≫ j i, hj', fun i => ?_, fun i => ?_, fun i k W hi hk => ?_⟩
  · rw [Category.assoc, hbase i, hβg i]
  · rw [← Category.assoc, hβr i, hred i]
  · have := hj i
    have := hj k
    obtain ⟨h, hc⟩ := hcomp i k W hi hk
    refine ⟨(himg i _).trans (h.trans (himg k _).symm), ?_⟩
    have key : ∀ (V : L.Y.Opens) (_ : V = (j i) ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩)
        (p₁ : (A.chart k).liftOpen ⟨W, hk⟩ ≤ ((β k).hom ≫ j k) ⁻¹ᵁ V)
        (p₂ : (A.chart i).liftOpen ⟨W, hi⟩ ≤ ((β i).hom ≫ j i) ⁻¹ᵁ V),
        ((β k).hom ≫ j k).appLE V _ p₁ ≫ (e₂.app i k W hi hk).hom =
          ((β i).hom ≫ j i).appLE V _ p₂ := by
      rintro V rfl p₁ p₂
      have q₁ : (A.chart k).liftOpen ⟨W, hk⟩ ≤ j k ⁻¹ᵁ ((j i) ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩) := by
        rw [h, (j k).preimage_image_eq]
      have q₂ : (A.chart i).liftOpen ⟨W, hi⟩ ≤ j i ⁻¹ᵁ ((j i) ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩) := by
        rw [(j i).preimage_image_eq]
      have r₁ := (hpre k ((A.chart k).liftOpen ⟨W, hk⟩)).ge
      have r₂ := (hpre i ((A.chart i).liftOpen ⟨W, hi⟩)).ge
      calc ((β k).hom ≫ j k).appLE _ _ p₁ ≫ (e₂.app i k W hi hk).hom
          = (j k).appLE _ _ q₁ ≫ (β k).hom.appLE _ _ r₁ ≫ (e₂.app i k W hi hk).hom := by
            rw [← appLE_comp_appLE_of_eq rfl q₁ r₁ p₁, Category.assoc]
        _ = ((j k).appLE _ _ q₁ ≫ (e₁.app i k W hi hk).hom) ≫ (β i).hom.appLE _ _ r₂ := by
            rw [hkey i k W hi hk r₁ r₂, Category.assoc]
        _ = (j i).appLE _ _ q₂ ≫ (β i).hom.appLE _ _ r₂ := by
            rw [hc]
        _ = ((β i).hom ≫ j i).appLE _ _ p₂ := appLE_comp_appLE_of_eq rfl q₂ r₂ p₂
    exact key _ (himg i _) _ _

/-- On affine opens, the translations by `γ` intertwine two transition families whose
changes from a third differ by `γ (s 0) - γ (s 1)`. -/
private theorem twist_intertwines_affine (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) {A : LiftAtlas π f K} {e e₁ e₂ : A.Transitions}
    (γ : ∀ i, derivationsOn (f ≫ σ[π]) (RingHom.ker π) (K.U i))
    (i k : K.ι) {W : X.Opens} (hi : W ≤ K.U i) (hk : W ≤ K.U k) (hW : IsAffineOpen W)
    (D₁ D₂ : derivationsAt (f ≫ σ[π]) (RingHom.ker π) W)
    (h₁ : ∀ x, (e₁.app i k W hi hk).hom x - (e.app i k W hi hk).hom x =
      (A.idealSections i W hi hW).coeff (D₁ (((A.chart k).reduce hk).hom x)))
    (h₂ : ∀ x, (e₂.app i k W hi hk).hom x - (e.app i k W hi hk).hom x =
      (A.idealSections i W hi hW).coeff (D₂ (((A.chart k).reduce hk).hom x)))
    (h₃ : ∀ u, D₂ u - D₁ u = (γ i).val ⟨W, hi, hW⟩ u - (γ k).val ⟨W, hk, hW⟩ u) :
    (twistIso hπ hI A k hk hW ((γ k).val ⟨W, hk, hW⟩)).hom ≫ (e₂.app i k W hi hk).hom =
      (e₁.app i k W hi hk).hom ≫ (twistIso hπ hI A i hi hW ((γ i).val ⟨W, hi, hW⟩)).hom := by
  ext x
  change (e₂.app i k W hi hk).hom ((twistIso hπ hI A k hk hW ((γ k).val ⟨W, hk, hW⟩)).hom x) =
    (twistIso hπ hI A i hi hW ((γ i).val ⟨W, hi, hW⟩)).hom ((e₁.app i k W hi hk).hom x)
  rw [twistIso_hom_apply, twistIso_hom_apply, map_add, Support.app_coefficient e₂ hi hk hW,
    Support.transition_app_reduce e₁ hi hk x]
  have h4 := congrArg (A.idealSections i W hi hW).coeff (h₃ (((A.chart k).reduce hk).hom x))
  rw [map_sub, map_sub] at h4
  linear_combination h₂ x - h₁ x + h4

/-- If the change cycles from `e` to `e₁` and to `e₂` differ componentwise by `γ`, the
chart automorphisms translating by `γ` move a realization of `e₁` to one of `e₂`. -/
private theorem realizes_of_components (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) {A : LiftAtlas π f K} {e e₁ e₂ : A.Transitions}
    {L : MarkedSmoothLift f π} (hL : e₁.Realizes L)
    {z₁ z₂ : (derivationCech (f ≫ σ[π]) (RingHom.ker π) K).cycles 1}
    (hz₁ : e.ChangesBy e₁ z₁) (hz₂ : e.ChangesBy e₂ z₂)
    (γ : ∀ i, derivationsOn (f ≫ σ[π]) (RingHom.ker π) (K.U i))
    (hγ : ∀ (s : Fin 2 → K.ι) (W : X.Opens) (hs : W ≤ inter K.U s) (hW : IsAffineOpen W)
      (u : Γ(X, W)),
      ((Stacks.CategoryTheory.CechComplex.π K.U (derivationPresheaf (f ≫ σ[π]) (RingHom.ker π)) 1 s).hom
          (((derivationCech (f ≫ σ[π]) (RingHom.ker π) K).iCycles 1).hom z₂)).val ⟨W, hs, hW⟩ u -
        ((Stacks.CategoryTheory.CechComplex.π K.U (derivationPresheaf (f ≫ σ[π]) (RingHom.ker π)) 1 s).hom
          (((derivationCech (f ≫ σ[π]) (RingHom.ker π) K).iCycles 1).hom z₁)).val ⟨W, hs, hW⟩ u =
      (((derivationPresheaf (f ≫ σ[π]) (RingHom.ker π)).map (interπ K.U s 0).op).hom
          (γ (s 0))).val ⟨W, hs, hW⟩ u -
        (((derivationPresheaf (f ≫ σ[π]) (RingHom.ker π)).map (interπ K.U s 1).op).hom
          (γ (s 1))).val ⟨W, hs, hW⟩ u) :
    e₂.Realizes L := by
  refine realizes_of_twist hπ hI hL (fun i => chartTwist hπ hI A i (γ i))
    (fun i => chartTwist_g hπ hI A i (γ i)) (fun i => reduction_chartTwist hπ hI A i (γ i)) ?_
  intro i k W hi hk p₁ p₂
  apply eq_of_res_affine hπ hI A i hi
  intro V l hV
  have hVi : V ≤ K.U i := l.trans hi
  have hVk : V ≤ K.U k := l.trans hk
  have hs : V ≤ inter K.U ![i, k] := by
    rw [inter_eq_inf]
    exact le_inf hVi hVk
  have key := twist_intertwines_affine hπ hI γ i k hVi hVk hV _ _
    (fun x => hz₁ ![i, k] V hs hV hVi hVk x) (fun x => hz₂ ![i, k] V hs hV hVi hVk x)
    (fun u => hγ ![i, k] V hs hV u)
  have q₁ := (preimage_eq_of_reduction_comp hπ hI (A.chart k).lift _
    (reduction_chartTwist hπ hI A k (γ k)) ((A.chart k).liftOpen ⟨V, l.trans hk⟩)).ge
  have q₂ := (preimage_eq_of_reduction_comp hπ hI (A.chart i).lift _
    (reduction_chartTwist hπ hI A i (γ i)) ((A.chart i).liftOpen ⟨V, l.trans hi⟩)).ge
  rw [← chartTwist_appLE hπ hI A k (γ k) hVk hV q₁,
    ← chartTwist_appLE hπ hI A i (γ i) hVi hV q₂] at key
  rw [Category.assoc, e₂.restrict i k V W l hi hk, ← Category.assoc,
    appLE_res A k _ l hk p₁ q₁, Category.assoc, key, ← Category.assoc,
    ← e₁.restrict i k V W l hi hk, Category.assoc, Category.assoc,
    ← appLE_res A i _ l hi p₂ q₂]

end Twist

section Glue

/-! Two realizations of one transition family glue to a marked isomorphism (C3b). -/

open CategoryTheory.Limits

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}

/-- With a surjective base map, the reduction of every marked lift is injective on points
(it is a base change of the closed immersion `Spec R ⟶ Spec R'`). -/
private theorem injective_reduction (hπ : Function.Surjective π) {T : Scheme.{u}}
    {f' : T ⟶ Spec (CommRingCat.of R)} (M : MarkedSmoothLift f' π) :
    Function.Injective M.reduction := by
  have hσ : IsClosedImmersion σ[π] :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom π) hπ
  have : IsClosedImmersion M.reduction :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      M.pullback.flip hσ
  exact M.reduction.isClosedEmbedding.injective

private theorem ι_mem (U : X.Opens) (u : U.toScheme) : U.ι u ∈ U := by
  rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]
  exact Set.mem_range_self u

/-- A point of chart `i` whose image under the chart embedding of a realization is hit by
chart `k` lies in the lifted open of any `W ⊇ U i ⊓ U k`. -/
private theorem mem_liftOpen_of_eq (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) {A : LiftAtlas π f K} {L : MarkedSmoothLift f π}
    (j : ∀ i, (A.chart i).lift.Y ⟶ L.Y)
    (hred : ∀ i, (A.chart i).lift.reduction ≫ j i = (K.U i).ι ≫ L.reduction) {i k : K.ι}
    {W : X.Opens} (hi : W ≤ K.U i) (hW : K.U i ⊓ K.U k ≤ W)
    {a : (A.chart i).lift.Y} {b : (A.chart k).lift.Y} (hab : j i a = j k b) :
    a ∈ (A.chart i).liftOpen ⟨W, hi⟩ := by
  have hpt : ∀ l z, j l ((A.chart l).lift.reduction z) = L.reduction ((K.U l).ι z) :=
    fun l z => by
      simpa only [Scheme.Hom.comp_apply] using
        congrArg (fun φ : (K.U l).toScheme ⟶ L.Y => φ z) (hred l)
  obtain ⟨u, rfl⟩ := surjective_reduction hπ hI (A.chart i).lift a
  obtain ⟨v, rfl⟩ := surjective_reduction hπ hI (A.chart k).lift b
  rw [hpt, hpt] at hab
  have huv := injective_reduction hπ L hab
  have hz : u ∈ (A.chart i).lift.reduction ⁻¹ᵁ (A.chart i).liftOpen ⟨W, hi⟩ := by
    rw [(A.chart i).liftOpen_reduce, Scheme.Hom.mem_preimage]
    refine hW (TopologicalSpace.Opens.mem_inf.2 ⟨ι_mem _ u, ?_⟩)
    rw [huv]
    exact ι_mem _ v
  exact (Scheme.Hom.mem_preimage _).1 hz

/-- Two morphisms into charts `i` and `k` that agree after the chart embeddings of a
realization, and land in the lifted opens of `W`, pull sections back compatibly with the
transition on `W`. -/
private theorem appLE_eq_transition_comp {A : LiftAtlas π f K} {e : A.Transitions}
    {L : MarkedSmoothLift f π} (j : ∀ i, (A.chart i).lift.Y ⟶ L.Y)
    [hj : ∀ i, IsOpenImmersion (j i)] {i k : K.ι} {W : X.Opens} (hi : W ≤ K.U i)
    (hk : W ≤ K.U k)
    (h₁ : j i ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩ = j k ''ᵁ (A.chart k).liftOpen ⟨W, hk⟩)
    (hc : ∀ (p₁ : (A.chart k).liftOpen ⟨W, hk⟩ ≤ j k ⁻¹ᵁ (j i ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩))
      (p₂ : (A.chart i).liftOpen ⟨W, hi⟩ ≤ j i ⁻¹ᵁ (j i ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩)),
      (j k).appLE _ _ p₁ ≫ (e.app i k W hi hk).hom = (j i).appLE _ _ p₂)
    {S : Scheme.{u}} (a : S ⟶ (A.chart i).lift.Y) (b : S ⟶ (A.chart k).lift.Y)
    (hab : a ≫ j i = b ≫ j k) (ha : ⊤ ≤ a ⁻¹ᵁ (A.chart i).liftOpen ⟨W, hi⟩)
    (hb : ⊤ ≤ b ⁻¹ᵁ (A.chart k).liftOpen ⟨W, hk⟩) :
    b.appLE _ ⊤ hb = (e.app i k W hi hk).hom ≫ a.appLE _ ⊤ ha := by
  have p₁ : (A.chart k).liftOpen ⟨W, hk⟩ ≤ j k ⁻¹ᵁ (j i ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩) := by
    rw [h₁, Scheme.Hom.preimage_image_eq]
  have p₂ : (A.chart i).liftOpen ⟨W, hi⟩ ≤ j i ⁻¹ᵁ (j i ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩) := by
    rw [Scheme.Hom.preimage_image_eq]
  have e₃ : ⊤ ≤ (b ≫ j k) ⁻¹ᵁ (j i ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩) := fun s hs => by
    rw [Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply]
    exact (Scheme.Hom.mem_preimage _).1 (p₁ (hb hs))
  have e₄ : ⊤ ≤ (a ≫ j i) ⁻¹ᵁ (j i ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩) := fun s hs => by
    rw [Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply]
    exact (Scheme.Hom.mem_preimage _).1 (p₂ (ha hs))
  have := isIso_appLE_image (j k) h₁ p₁
  rw [← cancel_epi ((j k).appLE _ _ p₁)]
  calc (j k).appLE _ _ p₁ ≫ b.appLE _ ⊤ hb = (b ≫ j k).appLE _ ⊤ e₃ :=
        appLE_comp_appLE_of_eq rfl p₁ hb e₃
    _ = (a ≫ j i).appLE _ ⊤ e₄ := appLE_eq_of_eq hab.symm e₃ e₄
    _ = (j i).appLE _ _ p₂ ≫ a.appLE _ ⊤ ha := (appLE_comp_appLE_of_eq rfl p₂ ha e₄).symm
    _ = ((j k).appLE _ _ p₁ ≫ (e.app i k W hi hk).hom) ≫ a.appLE _ ⊤ ha := by rw [hc p₁ p₂]
    _ = _ := Category.assoc _ _ _

/-- Morphisms into an affine scheme that land in an open `V` agree once they agree on the
sections over `V`. -/
private theorem eq_of_appLE_eq {S Y : Scheme.{u}} [IsAffine Y] {l b : S ⟶ Y} {V : Y.Opens}
    (hl : ⊤ ≤ l ⁻¹ᵁ V) (hb : ⊤ ≤ b ⁻¹ᵁ V) (h : l.appLE V ⊤ hl = b.appLE V ⊤ hb) : l = b := by
  refine ext_of_isAffine ?_
  have h' := congrArg (Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ ·) h
  simp only [Scheme.Hom.map_appLE] at h'
  exact (Scheme.Hom.app_eq_appLE l).trans (h'.trans (Scheme.Hom.app_eq_appLE b).symm)

/-- On the overlap of two chart embeddings of one realization, the chart embeddings of a
second realization of the same transitions agree. -/
private theorem fst_comp_eq_snd_comp (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) {A : LiftAtlas π f K} {e : A.Transitions}
    {x y : MarkedSmoothLift f π} (jx : ∀ i, (A.chart i).lift.Y ⟶ x.Y)
    [hjx : ∀ i, IsOpenImmersion (jx i)] (jy : ∀ i, (A.chart i).lift.Y ⟶ y.Y)
    [hjy : ∀ i, IsOpenImmersion (jy i)]
    (hredx : ∀ i, (A.chart i).lift.reduction ≫ jx i = (K.U i).ι ≫ x.reduction) (i k : K.ι)
    (hx₁ : jx i ''ᵁ (A.chart i).liftOpen ⟨K.U i ⊓ K.U k, inf_le_left⟩ =
      jx k ''ᵁ (A.chart k).liftOpen ⟨K.U i ⊓ K.U k, inf_le_right⟩)
    (hxc : ∀ (p₁ : (A.chart k).liftOpen ⟨K.U i ⊓ K.U k, inf_le_right⟩ ≤
        jx k ⁻¹ᵁ (jx i ''ᵁ (A.chart i).liftOpen ⟨K.U i ⊓ K.U k, inf_le_left⟩))
      (p₂ : (A.chart i).liftOpen ⟨K.U i ⊓ K.U k, inf_le_left⟩ ≤
        jx i ⁻¹ᵁ (jx i ''ᵁ (A.chart i).liftOpen ⟨K.U i ⊓ K.U k, inf_le_left⟩)),
      (jx k).appLE _ _ p₁ ≫ (e.app i k (K.U i ⊓ K.U k) inf_le_left inf_le_right).hom =
        (jx i).appLE _ _ p₂)
    (hy₁ : jy i ''ᵁ (A.chart i).liftOpen ⟨K.U i ⊓ K.U k, inf_le_left⟩ =
      jy k ''ᵁ (A.chart k).liftOpen ⟨K.U i ⊓ K.U k, inf_le_right⟩)
    (hyc : ∀ (p₁ : (A.chart k).liftOpen ⟨K.U i ⊓ K.U k, inf_le_right⟩ ≤
        jy k ⁻¹ᵁ (jy i ''ᵁ (A.chart i).liftOpen ⟨K.U i ⊓ K.U k, inf_le_left⟩))
      (p₂ : (A.chart i).liftOpen ⟨K.U i ⊓ K.U k, inf_le_left⟩ ≤
        jy i ⁻¹ᵁ (jy i ''ᵁ (A.chart i).liftOpen ⟨K.U i ⊓ K.U k, inf_le_left⟩)),
      (jy k).appLE _ _ p₁ ≫ (e.app i k (K.U i ⊓ K.U k) inf_le_left inf_le_right).hom =
        (jy i).appLE _ _ p₂) :
    pullback.fst (jx i) (jx k) ≫ jy i = pullback.snd (jx i) (jx k) ≫ jy k := by
  have hcond : ∀ p, jx i (pullback.fst (jx i) (jx k) p) = jx k (pullback.snd (jx i) (jx k) p) :=
    fun p => by
      simpa only [Scheme.Hom.comp_apply] using
        congrArg (fun φ : pullback (jx i) (jx k) ⟶ x.Y => φ p) pullback.condition
  have ha : ⊤ ≤ pullback.fst (jx i) (jx k) ⁻¹ᵁ
      (A.chart i).liftOpen ⟨K.U i ⊓ K.U k, inf_le_left⟩ := fun p _ =>
    (Scheme.Hom.mem_preimage _).2 (mem_liftOpen_of_eq hπ hI jx hredx _ le_rfl (hcond p))
  have hb : ⊤ ≤ pullback.snd (jx i) (jx k) ⁻¹ᵁ
      (A.chart k).liftOpen ⟨K.U i ⊓ K.U k, inf_le_right⟩ := fun p _ =>
    (Scheme.Hom.mem_preimage _).2
      (mem_liftOpen_of_eq hπ hI jx hredx _ (inf_comm _ _).le (hcond p).symm)
  have hmem : ∀ p, jy i (pullback.fst (jx i) (jx k) p) ∈
      (jy k ''ᵁ (A.chart k).liftOpen ⟨K.U i ⊓ K.U k, inf_le_right⟩) := fun p => by
    rw [← hy₁, ← SetLike.mem_coe, Scheme.Hom.coe_image]
    exact ⟨_, ha (Set.mem_univ p), rfl⟩
  have hrange : Set.range (pullback.fst (jx i) (jx k) ≫ jy i) ⊆ Set.range (jy k) := by
    rintro _ ⟨p, rfl⟩
    have h := hmem p
    rw [← SetLike.mem_coe, Scheme.Hom.coe_image] at h
    obtain ⟨t, -, ht⟩ := h
    exact ⟨t, by rw [ht, Scheme.Hom.comp_apply]⟩
  let l := IsOpenImmersion.lift (jy k) (pullback.fst (jx i) (jx k) ≫ jy i) hrange
  have hl : l ≫ jy k = pullback.fst (jx i) (jx k) ≫ jy i := IsOpenImmersion.lift_fac _ _ _
  have hl' : ⊤ ≤ l ⁻¹ᵁ (A.chart k).liftOpen ⟨K.U i ⊓ K.U k, inf_le_right⟩ := fun p _ => by
    rw [← (jy k).preimage_image_eq
      ((A.chart k).liftOpen ⟨K.U i ⊓ K.U k, inf_le_right⟩), Scheme.Hom.mem_preimage,
      Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hl]
    exact hmem p
  have kx := appLE_eq_transition_comp jx inf_le_left inf_le_right hx₁ hxc _ _
    pullback.condition ha hb
  have ky := appLE_eq_transition_comp jy inf_le_left inf_le_right hy₁ hyc _ _
    hl.symm ha hl'
  have := (A.chart k).affine
  exact hl.symm.trans (congrArg (· ≫ jy k) (eq_of_appLE_eq hl' hb (ky.trans kx.symm)))

/-- The chart embeddings of a realization cover the global lift. -/
private theorem covers_of_realizes (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) {A : LiftAtlas π f K} {L : MarkedSmoothLift f π}
    (j : ∀ i, (A.chart i).lift.Y ⟶ L.Y)
    (hred : ∀ i, (A.chart i).lift.reduction ≫ j i = (K.U i).ι ≫ L.reduction) (y : L.Y) :
    ∃ i z, j i z = y := by
  obtain ⟨q, rfl⟩ := surjective_reduction hπ hI L y
  have hq : q ∈ ⨆ i, K.U i := K.iSup_eq_top.symm ▸ show q ∈ (⊤ : X.Opens) from trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hq
  have hpt : ∀ z, j i ((A.chart i).lift.reduction z) = L.reduction ((K.U i).ι z) := fun z => by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun φ : (K.U i).toScheme ⟶ L.Y => φ z) (hred i)
  exact ⟨i, (A.chart i).lift.reduction ⟨q, hi⟩, hpt _⟩

/-- Two realizations of one transition family give isomorphic marked lifts. -/
private theorem exists_iso_of_realizes (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) {A : LiftAtlas π f K} {e : A.Transitions}
    {x y : MarkedSmoothLift f π} (hx : e.Realizes x) (hy : e.Realizes y) :
    ∃ ψ : x.Y ≅ y.Y, ψ.hom ≫ y.g = x.g ∧ x.reduction ≫ ψ.hom = y.reduction := by
  obtain ⟨jx, hjx, hbasex, hredx, hcompx⟩ := hx
  obtain ⟨jy, hjy, hbasey, hredy, hcompy⟩ := hy
  have hxy : ∀ i k, pullback.fst (jx i) (jx k) ≫ jy i = pullback.snd (jx i) (jx k) ≫ jy k :=
    fun i k => by
      obtain ⟨hx₁, hxc⟩ := hcompx i k (K.U i ⊓ K.U k) inf_le_left inf_le_right
      obtain ⟨hy₁, hyc⟩ := hcompy i k (K.U i ⊓ K.U k) inf_le_left inf_le_right
      exact fst_comp_eq_snd_comp (hjx := hjx) (hjy := hjy) hπ hI jx jy hredx i k hx₁
        (fun _ _ => hxc) hy₁ (fun _ _ => hyc)
  have hyx : ∀ i k, pullback.fst (jy i) (jy k) ≫ jx i = pullback.snd (jy i) (jy k) ≫ jx k :=
    fun i k => by
      obtain ⟨hx₁, hxc⟩ := hcompx i k (K.U i ⊓ K.U k) inf_le_left inf_le_right
      obtain ⟨hy₁, hyc⟩ := hcompy i k (K.U i ⊓ K.U k) inf_le_left inf_le_right
      exact fst_comp_eq_snd_comp (hjx := hjy) (hjy := hjx) hπ hI jy jx hredy i k hy₁
        (fun _ _ => hyc) hx₁ (fun _ _ => hxc)
  let 𝒰x : x.Y.OpenCover :=
    Scheme.Cover.mkOfCovers K.ι (fun i => (A.chart i).lift.Y) jx
      (covers_of_realizes hπ hI jx hredx) hjx
  let 𝒰y : y.Y.OpenCover :=
    Scheme.Cover.mkOfCovers K.ι (fun i => (A.chart i).lift.Y) jy
      (covers_of_realizes hπ hI jy hredy) hjy
  let ψ : x.Y ⟶ y.Y := 𝒰x.glueMorphisms jy hxy
  let ψ' : y.Y ⟶ x.Y := 𝒰y.glueMorphisms jx hyx
  have hι : ∀ i, jx i ≫ ψ = jy i := fun i => Scheme.Cover.ι_glueMorphisms 𝒰x jy hxy i
  have hι' : ∀ i, jy i ≫ ψ' = jx i := fun i => Scheme.Cover.ι_glueMorphisms 𝒰y jx hyx i
  have h₁ : ψ ≫ ψ' = 𝟙 _ := by
    refine Scheme.Cover.hom_ext 𝒰x _ _ fun (i : K.ι) => ?_
    change jx i ≫ ψ ≫ ψ' = jx i ≫ 𝟙 _
    rw [← Category.assoc, hι, hι', Category.comp_id]
  have h₂ : ψ' ≫ ψ = 𝟙 _ := by
    refine Scheme.Cover.hom_ext 𝒰y _ _ fun (i : K.ι) => ?_
    change jy i ≫ ψ' ≫ ψ = jy i ≫ 𝟙 _
    rw [← Category.assoc, hι', hι, Category.comp_id]
  refine ⟨⟨ψ, ψ', h₁, h₂⟩, ?_, ?_⟩
  · refine Scheme.Cover.hom_ext 𝒰x _ _ fun (i : K.ι) => ?_
    change jx i ≫ ψ ≫ y.g = jx i ≫ x.g
    rw [← Category.assoc, hι, hbasey, hbasex]
  · refine Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover K.U K.iSup_eq_top) _ _ fun (i : K.ι) => ?_
    change (K.U i).ι ≫ x.reduction ≫ ψ = (K.U i).ι ≫ y.reduction
    rw [← Category.assoc, ← hredx, Category.assoc, hι, hredy]

end Glue

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing.MarkedClassesC3Fill

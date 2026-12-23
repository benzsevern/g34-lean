module

public import HodgeLean.Adapters.CycleClassFlatComparisonCore
public import Mathlib.RingTheory.Flat.IsBaseChange
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Topology.Sheaves.MayerVietoris
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenSheafification
public import HodgeLean.Adapters.CycleClassSmoothChartsDefs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.AnalyticLeftInverse

@[expose] public section

/-! # Smooth complex charts and finite component support obligations

The geometric inputs are algebraic smoothness and étaleness. The local section
is anchored at the specified complex point.
-/

noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory.Limits
open Filter Topology

open HodgeLean.RealDefs AlgebraicTopology.Singular TopologicalSpace
namespace HodgeLean.Adapters

-- Match the Ext universe of the rational support comparison.
set_option quotPrecheck false in
local notation "TopCat.Sheaf.supportH" => TopCat.Sheaf.supportH.{0, 0}
set_option quotPrecheck false in
local notation "CategoryTheory.Sheaf.relH" => CategoryTheory.Sheaf.relH.{0, 0, 0}

attribute [local instance] overSpecAlgebra

private theorem ccm5_smooth_relative_etale_coordinates
    {X Z : Scheme} (f : X ⟶ Z) [Smooth f] (y : X) :
    ∃ (U : Z.Opens) (V : X.Opens) (_ : IsAffineOpen U) (_ : IsAffineOpen V)
      (hVU : V ≤ f ⁻¹ᵁ U), y ∈ V ∧
      ∃ (n : ℕ) (g : MvPolynomial (Fin n) Γ(Z, U) →+* Γ(X, V)),
        g.comp MvPolynomial.C = (f.appLE U V hVU).hom ∧ g.Etale := by
  obtain ⟨U, hU, V, hV, hy, hVU, hf⟩ := Smooth.exists_isStandardSmooth f y
  obtain ⟨n, g, hg, hEtale⟩ := hf.exists_etale_mvPolynomial
  exact ⟨U, V, hU, hV, hVU, hy, n, g, hg, hEtale⟩

attribute [-simp] Scheme.Opens.topIso_inv

private theorem ccm5_smooth_etale_local_section_construct
    (X Z : Over (Spec ↧ℂ)) (f : X ⟶ Z) (e : ℕ)
    [SmoothOfRelativeDimension e Z.hom] [Smooth f.left] (z : ComplexPoint X) :
    ∃ (W : Over (Spec ↧ℂ)) (s : W ⟶ X) (t : W ⟶ Z)
      (_ : SmoothOfRelativeDimension e W.hom) (w : ComplexPoint W),
      Etale t.left ∧ s ≫ f = t ∧ Point.map s w = z := by
  obtain ⟨U, V, hU, hV, hVU, hzV, n, g, hg, hEtale⟩ :=
    ccm5_smooth_relative_etale_coordinates f.left z.underlying
  letI : IsAffine U.toScheme := hU
  letI : IsAffine V.toScheme := hV
  letI : IsIso U.toSpecΓ := inferInstanceAs (IsIso hU.isoSpec.hom)
  letI : IsIso V.toSpecΓ := inferInstanceAs (IsIso hV.isoSpec.hom)
  let zV : ComplexPoint (ComplexPoint.openScheme X V) :=
    ComplexPoint.asOpenPoint X V z hzV
  have hzU : (Point.map f z).underlying ∈ U := hVU hzV
  let zU : ComplexPoint (ComplexPoint.openScheme Z U) :=
    ComplexPoint.asOpenPoint Z U (Point.map f z) hzU
  let A := MvPolynomial (Fin n) Γ(Z.left, U)
  let p : V.toScheme ⟶ Spec ↧A :=
    V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom g)
  let value (i : Fin n) : ℂ :=
    (Scheme.ΓSpecIso ↧ℂ).hom (zV.left.appTop (V.topIso.inv (g (.X i))))
  let constants : Fin n → Γ(Z.left, U) := fun i ↦
    U.topIso.hom ((ComplexPoint.openScheme Z U).hom.appTop
      ((Scheme.ΓSpecIso ↧ℂ).inv (value i)))
  let qRing : A →+* Γ(Z.left, U) :=
    MvPolynomial.eval₂Hom (RingHom.id _) constants
  let q : U.toScheme ⟶ Spec ↧A :=
    U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom qRing)
  let r : Spec ↧A ⟶ Spec ↧Γ(Z.left, U) :=
    Spec.map (CommRingCat.ofHom MvPolynomial.C)
  have hpbase : p ≫ r = f.left.resLE U V hVU ≫ U.toSpecΓ := by
    dsimp only [p, r]
    rw [Category.assoc, ← Spec.map_comp]
    rw [show CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom g =
      f.left.appLE U V hVU from CommRingCat.hom_ext hg]
    exact Scheme.Opens.toSpecΓ_SpecMap_appLE f.left U V hVU
  have hqbase : q ≫ r = U.toSpecΓ := by
    dsimp only [q, r]
    rw [Category.assoc, ← Spec.map_comp]
    rw [show CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom qRing = 𝟙 _ by
      ext a
      simp [qRing], Spec.map_id]
    exact Category.comp_id _
  let W0 : Scheme := pullback p q
  let W : Over (Spec ↧ℂ) := Over.mk (pullback.snd p q ≫ U.ι ≫ Z.hom)
  have hres : pullback.fst p q ≫ f.left.resLE U V hVU = pullback.snd p q := by
    have hh : (pullback.fst p q ≫ f.left.resLE U V hVU) ≫ U.toSpecΓ =
        pullback.snd p q ≫ U.toSpecΓ := by
      rw [Category.assoc]
      rw [← hpbase, ← hqbase]
      exact congrArg (fun k ↦ k ≫ r) (pullback.condition :
        pullback.fst p q ≫ p = pullback.snd p q ≫ q)
    exact (cancel_mono U.toSpecΓ).mp hh
  have hbase : (pullback.fst p q ≫ V.ι) ≫ f.left =
      pullback.snd p q ≫ U.ι := by
    calc
      (pullback.fst p q ≫ V.ι) ≫ f.left =
          pullback.fst p q ≫ (V.ι ≫ f.left) := Category.assoc _ _ _
      _ = pullback.fst p q ≫ (f.left.resLE U V hVU ≫ U.ι) := by
        rw [f.left.resLE_comp_ι]
      _ = (pullback.fst p q ≫ f.left.resLE U V hVU) ≫ U.ι :=
        (Category.assoc _ _ _).symm
      _ = pullback.snd p q ≫ U.ι := by rw [hres]
  let s : W ⟶ X := Over.homMk (pullback.fst p q ≫ V.ι) (by
    change (pullback.fst p q ≫ V.ι) ≫ X.hom =
      pullback.snd p q ≫ U.ι ≫ Z.hom
    rw [← f.w]
    simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ Z.hom) hbase)
  let t : W ⟶ Z := Over.homMk (pullback.snd p q ≫ U.ι) rfl
  have hp : Etale p := by
    letI : Etale (Spec.map (CommRingCat.ofHom g)) :=
      HasRingHomProperty.Spec_iff.mpr hEtale
    dsimp only [p]
    infer_instance
  letI : Etale (pullback.snd p q) := inferInstance
  have ht : Etale t.left := by
    change Etale (pullback.snd p q ≫ U.ι)
    infer_instance
  have hW : SmoothOfRelativeDimension e W.hom := by
    change SmoothOfRelativeDimension e ((pullback.snd p q ≫ U.ι) ≫ Z.hom)
    haveI : SmoothOfRelativeDimension 0 (pullback.snd p q ≫ U.ι) := inferInstance
    simpa using (inferInstance :
      SmoothOfRelativeDimension (0 + e) ((pullback.snd p q ≫ U.ι) ≫ Z.hom))
  have hzres : zV.left ≫ f.left.resLE U V hVU = zU.left := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, f.left.resLE_comp_ι]
    simp [zV, zU, ComplexPoint.asOpenPoint, Point.map]
  have hpzqz : zV.left ≫ p = zU.left ≫ q := by
    apply (ΓSpec.adjunction.homEquiv (Spec ↧ℂ)
      (Opposite.op (CommRingCat.of A))).symm.injective
    apply Quiver.Hom.unop_inj
    change (Scheme.ΓSpecIso ↧A).inv ≫ (zV.left ≫ p).appTop =
      (Scheme.ΓSpecIso ↧A).inv ≫ (zU.left ≫ q).appTop
    simp only [Scheme.Hom.comp_appTop]
    simp only [p, q, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    simp only [Over.mk_left, Scheme.ΓSpecIso_naturality_assoc, Iso.inv_hom_id_assoc]
    ext i
    · have hzapp := congrArg Scheme.Hom.appTop hzres
      rw [Scheme.Hom.comp_appTop] at hzapp
      have hconvert :
          (f.left.resLE U V hVU).appTop.hom (U.topIso.inv.hom i) =
          V.topIso.inv.hom ((f.left.appLE U V hVU).hom i) := by
        have hsquare := (arrowResLEAppIso f.left U V hVU).hom.w
        have hi := congrArg (fun k : Γ(U.toScheme, ⊤) ⟶ Γ(X.left, V) ↦
          k.hom (U.topIso.inv.hom i)) hsquare
        dsimp [arrowResLEAppIso] at hi
        have hi0 : (f.left.appLE U V hVU).hom i =
            V.topIso.hom.hom ((f.left.resLE U V hVU).appTop.hom
              (U.topIso.inv.hom i)) := by
          simpa only [Arrow.isoMk_hom_left, Arrow.isoMk_hom_right,
            CommRingCat.comp_apply, Iso.inv_hom_id_apply] using hi
        rw [hi0]
        exact (ConcreteCategory.congr_hom V.topIso.hom_inv_id _).symm
      have hi := congrArg (fun k : Γ(U.toScheme, ⊤) ⟶ Γ(Spec ↧ℂ, ⊤) ↦
        k.hom (U.topIso.inv i)) hzapp
      rw [RingHom.comp_apply, RingHom.comp_apply,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      rw [show (CommRingCat.ofHom g).hom (MvPolynomial.C i) =
        (f.left.appLE U V hVU).hom i from DFunLike.congr_fun hg i]
      rw [show (CommRingCat.ofHom qRing).hom (MvPolynomial.C i) = i by
        change (MvPolynomial.eval₂Hom (RingHom.id _) constants) (MvPolynomial.C i) = i
        exact (MvPolynomial.eval₂Hom_C _ _ i).trans (RingHom.id_apply i)]
      rw [← hconvert]
      exact hi
    · have hw := congrArg Scheme.Hom.appTop (Over.w zU)
      rw [Scheme.Hom.comp_appTop] at hw
      have hi := congrArg (fun k : Γ(Spec ↧ℂ, ⊤) ⟶ Γ(Spec ↧ℂ, ⊤) ↦
        k.hom ((Scheme.ΓSpecIso ↧ℂ).inv (value i))) hw
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      rw [show (CommRingCat.ofHom qRing).hom (MvPolynomial.X i) = constants i by
        change (MvPolynomial.eval₂Hom (RingHom.id _) constants) (MvPolynomial.X i) = constants i
        exact MvPolynomial.eval₂_X (RingHom.id Γ(Z.left, U)) constants i]
      rw [show U.topIso.inv.hom (constants i) =
          (ComplexPoint.openScheme Z U).hom.appTop.hom
            ((Scheme.ΓSpecIso ↧ℂ).inv.hom (value i)) by
        change U.topIso.inv.hom (U.topIso.hom.hom _) = _
        exact ConcreteCategory.congr_hom U.topIso.hom_inv_id _]
      have hleft :
          (Over.mk (𝟙 (Spec ↧ℂ))).hom.appTop.hom
              ((Scheme.ΓSpecIso ↧ℂ).inv.hom (value i)) =
            zV.left.appTop.hom (V.topIso.inv.hom (g (MvPolynomial.X i))) := by
        change (Scheme.Hom.appTop (𝟙 (Spec ↧ℂ))).hom
            ((Scheme.ΓSpecIso ↧ℂ).inv.hom (value i)) = _
        rw [Scheme.Hom.id_appTop, CommRingCat.id_apply]
        exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso ↧ℂ).hom_inv_id _).trans (by rfl)
      exact hleft.symm.trans hi.symm
  let w0 : Spec ↧ℂ ⟶ W0 := pullback.lift zV.left zU.left hpzqz
  let w : ComplexPoint W := Over.homMk w0 (by
    change w0 ≫ (pullback.snd p q ≫ U.ι ≫ Z.hom) = 𝟙 _
    change (w0 ≫ pullback.snd p q) ≫ U.ι ≫ Z.hom = _
    rw [show w0 ≫ pullback.snd p q = zU.left from pullback.lift_snd _ _ _]
    exact Over.w zU)
  refine ⟨W, s, t, hW, w, ht, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    change (pullback.fst p q ≫ V.ι) ≫ f.left = pullback.snd p q ≫ U.ι
    exact hbase
  · apply Over.OverMorphism.ext
    change w0 ≫ (pullback.fst p q ≫ V.ι) = z.left
    rw [← Category.assoc, show w0 ≫ pullback.fst p q = zV.left from pullback.lift_fst _ _ _]
    exact ComplexPoint.liftToOpen_fac X V z hzV

attribute [simp] Scheme.Opens.topIso_inv

private theorem ccm5_smooth_absolute_dimension_eq
    (X : Over (Spec ↧ℂ)) (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension e X.hom] (z : ComplexPoint X) : d = e := by
  letI : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := d) X.hom
  have hzclosed : IsClosed {z.underlying} :=
    ((pointEquivClosedPoint X.hom) ⟨z.left, Over.w z⟩).2
  have hdim : ∀ n : ℕ, SmoothOfRelativeDimension n X.hom →
      (n : ℕ∞) = Order.coheight z.underlying := by
    intro n hn
    letI : SmoothOfRelativeDimension n X.hom := hn
    obtain ⟨U, hU, hzU, hsmooth⟩ :=
      SmoothOfRelativeDimension.exists_affine_isStandardSmoothOfRelativeDimension
        (d := n) X.hom z.underlying
    let zu : U.toScheme := ⟨z.underlying, hzU⟩
    let P : Ideal Γ(X.left, U) := (hU.primeIdealOf zu).asIdeal
    letI : P.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed zu hzclosed
    have hP : P.height = n :=
      (algebraMap_isStandardSmoothOfRelativeDimension
        (d := n) X hsmooth).height_eq_of_isMaximal P
    calc
      (n : ℕ∞) = P.height := by exact_mod_cast hP.symm
      _ = Order.coheight zu := hU.primeIdealOf_height_eq_coheight zu
      _ = Order.coheight z.underlying :=
        (coheight_eq_of_isOpenImmersion (x := zu) U.ι).symm
  exact_mod_cast (hdim d inferInstance).trans (hdim e inferInstance).symm

private theorem ccm5_etale_pullback_coordinates
    (X Z : Over (Spec ↧ℂ)) (f : X ⟶ Z) (e : ℕ)
    [SmoothOfRelativeDimension e X.hom]
    [SmoothOfRelativeDimension e Z.hom] [Etale f.left]
    (z : ComplexPoint X) :
    ∃ (D : LocalEtaleCoordinates X e z.underlying)
      (hV : D.neighborhood ≤ f.left ⁻¹ᵁ
        (localEtaleCoordinates Z e (Point.map f z).underlying).neighborhood),
      D.coordinateAlgHom.toRingHom =
        (f.left.appLE _ _ hV).hom.comp
          (localEtaleCoordinates Z e (Point.map f z).underlying).coordinateAlgHom.toRingHom := by
  let E := localEtaleCoordinates Z e (Point.map f z).underlying
  have hzpre : z.underlying ∈ f.left ⁻¹ᵁ E.neighborhood := by
    change (Point.map f z).underlying ∈ E.neighborhood
    exact E.mem
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU : V ≤ _⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open hzpre
      (f.left ⁻¹ᵁ E.neighborhood).isOpen
  let g : MvPolynomial (Fin e) ℂ →+* Γ(X.left, V) :=
    (f.left.appLE E.neighborhood V hVU).hom.comp E.coordinateAlgHom.toRingHom
  have hgC : g.comp MvPolynomial.C = algebraMap ℂ Γ(X.left, V) := by
    have hmaps :
        Z.hom.appLE ⊤ E.neighborhood (by simp) ≫
            f.left.appLE E.neighborhood V hVU =
          X.hom.appLE ⊤ V (by simp) := by
      rw [Scheme.Hom.appLE_comp_appLE]
      rw [f.w]
    ext c
    simp only [g, RingHom.comp_apply]
    have hEc : E.coordinateAlgHom.toRingHom (MvPolynomial.C c) =
        algebraMap ℂ Γ(Z.left, E.neighborhood) c := by
      change E.coordinateAlgHom (algebraMap ℂ (MvPolynomial (Fin e) ℂ) c) = _
      exact E.coordinateAlgHom.commutes c
    rw [hEc]
    simp only [overSpecAlgebra, RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
    have hc := congrArg (fun k ↦ k.hom ((Scheme.ΓSpecIso ↧ℂ).inv.hom c)) hmaps
    simpa only [CommRingCat.comp_apply] using hc
  let g' : MvPolynomial (Fin e) ℂ →ₐ[ℂ] Γ(X.left, V) :=
    { toRingHom := g
      commutes' := fun c ↦ DFunLike.congr_fun hgC c }
  have hgetale : g'.toRingHom.Etale := by
    exact RingHom.Etale.stableUnderComposition _ _
      E.etale (f.left.etale_appLE E.isAffine hV hVU)
  let D : LocalEtaleCoordinates X e z.underlying := ⟨V, hV, hzV, g', hgetale⟩
  exact ⟨D, hVU, rfl⟩

private theorem ccm5_pullback_coordinateRingHomOnOpen
    (X Z : Over (Spec ↧ℂ)) (f : X ⟶ Z) (e : ℕ)
    [SmoothOfRelativeDimension e X.hom]
    [SmoothOfRelativeDimension e Z.hom]
    (z : ComplexPoint X)
    (D : LocalEtaleCoordinates X e z.underlying)
    (hV : D.neighborhood ≤ f.left ⁻¹ᵁ
      (localEtaleCoordinates Z e (Point.map f z).underlying).neighborhood)
    (hcoord : D.coordinateAlgHom.toRingHom =
      (f.left.appLE _ _ hV).hom.comp
        (localEtaleCoordinates Z e (Point.map f z).underlying).coordinateAlgHom.toRingHom) :
    D.coordinateRingHomOnOpen =
      (f.left.resLE _ _ hV).appTop.hom.comp
        (localEtaleCoordinates Z e
          (Point.map f z).underlying).coordinateRingHomOnOpen := by
  let E := localEtaleCoordinates Z e (Point.map f z).underlying
  have hconvert (s : Γ(Z.left, E.neighborhood)) :
      (f.left.resLE E.neighborhood D.neighborhood hV).appTop.hom
          (E.neighborhood.topIso.inv.hom s) =
        D.neighborhood.topIso.inv.hom
          ((f.left.appLE E.neighborhood D.neighborhood hV).hom s) := by
    have hsquare :=
      (arrowResLEAppIso f.left E.neighborhood D.neighborhood hV).hom.w
    have hr := congrArg
      (fun k : Γ(E.neighborhood.toScheme, ⊤) ⟶ Γ(X.left, D.neighborhood) ↦
        k.hom (E.neighborhood.topIso.inv.hom s)) hsquare
    dsimp [arrowResLEAppIso] at hr
    have hr0 : (f.left.appLE E.neighborhood D.neighborhood hV).hom s =
        D.neighborhood.topIso.hom.hom
          ((f.left.resLE E.neighborhood D.neighborhood hV).appTop.hom
            (E.neighborhood.topIso.inv.hom s)) := by
      simpa only [Arrow.isoMk_hom_left, Arrow.isoMk_hom_right,
        CommRingCat.comp_apply, Iso.inv_hom_id_apply] using hr
    rw [hr0]
    exact (ConcreteCategory.congr_hom D.neighborhood.topIso.hom_inv_id _).symm
  apply DFunLike.ext _ _
  intro r
  simp only [LocalEtaleCoordinates.coordinateRingHomOnOpen, RingHom.comp_apply]
  rw [DFunLike.congr_fun hcoord r]
  exact (hconvert _).symm

private theorem ccm5_pullback_coordinates_apply
    (X Z : Over (Spec ↧ℂ)) (f : X ⟶ Z) (e : ℕ)
    [SmoothOfRelativeDimension e X.hom]
    [SmoothOfRelativeDimension e Z.hom]
    (z x : ComplexPoint X)
    (D : LocalEtaleCoordinates X e z.underlying)
    (hV : D.neighborhood ≤ f.left ⁻¹ᵁ
      (localEtaleCoordinates Z e (Point.map f z).underlying).neighborhood)
    (hcoord : D.coordinateAlgHom.toRingHom =
      (f.left.appLE _ _ hV).hom.comp
        (localEtaleCoordinates Z e (Point.map f z).underlying).coordinateAlgHom.toRingHom)
    (hx : x.underlying ∈ D.neighborhood) :
    D.analyticCoordinates (ComplexPoint.asOpenPoint X D.neighborhood x hx) =
      (localEtaleCoordinates Z e (Point.map f z).underlying).analyticCoordinates
        (ComplexPoint.asOpenPoint Z _ (Point.map f x) (hV hx)) := by
  let E := localEtaleCoordinates Z e (Point.map f z).underlying
  let xD := ComplexPoint.asOpenPoint X D.neighborhood x hx
  let xE := ComplexPoint.asOpenPoint Z E.neighborhood (Point.map f x) (hV hx)
  have hbase : (f.left.resLE E.neighborhood D.neighborhood hV ≫ E.neighborhood.ι) ≫
      Z.hom = D.neighborhood.ι ≫ X.hom := by
    rw [f.left.resLE_comp_ι, Category.assoc, f.w]
  let fr : ComplexPoint.openScheme X D.neighborhood ⟶
      ComplexPoint.openScheme Z E.neighborhood :=
    Over.homMk (f.left.resLE E.neighborhood D.neighborhood hV) hbase
  have hpoint : Point.map fr xD = xE := by
    apply Over.OverMorphism.ext
    apply (cancel_mono E.neighborhood.ι).mp
    change (xD.left ≫ f.left.resLE E.neighborhood D.neighborhood hV) ≫
      E.neighborhood.ι = xE.left ≫ E.neighborhood.ι
    rw [Category.assoc, f.left.resLE_comp_ι]
    simp [xD, xE, ComplexPoint.asOpenPoint, Point.map]
  have hring := ccm5_pullback_coordinateRingHomOnOpen X Z f e z D hV hcoord
  funext i
  rw [D.analyticCoordinates_apply_eq_evaluate,
    E.analyticCoordinates_apply_eq_evaluate]
  change Point.evaluate ⊤ (D.coordinateRingHomOnOpen (MvPolynomial.X i)) xD =
    Point.evaluate ⊤ (E.coordinateRingHomOnOpen (MvPolynomial.X i)) xE
  rw [← hpoint, Point.evaluate_map]
  exact congrArg (fun r ↦ Point.evaluate ⊤ r xD)
    (DFunLike.congr_fun hring (MvPolynomial.X i))

/-- Étale maps have invertible derivatives in the existing complex charts.
Source: complex inverse function theorem applied to an étale presentation;
`AlgebraicGeometry.LocalEtaleCoordinates`. -/
theorem ccm5_etale_chart_derivative_bijective_aux
    (X Z : Over (Spec ↧ℂ)) (f : X ⟶ Z) (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Z.hom]
    [Etale f.left] (z : ComplexPoint X) :
    Function.Bijective (fderiv ℂ (inclusionInComplexCharts Z X f d e z)
      (localChart X d z z)) := by
  have hXe : SmoothOfRelativeDimension e X.hom := by
    rw [← f.w]
    simpa using (inferInstance :
      SmoothOfRelativeDimension (0 + e) (f.left ≫ Z.hom))
  letI : SmoothOfRelativeDimension e X.hom := hXe
  have hde : d = e := ccm5_smooth_absolute_dimension_eq X d e z
  subst d
  obtain ⟨D, hV, hcoord⟩ := ccm5_etale_pullback_coordinates X Z f e z
  let p : {x : ComplexPoint X // x ∈ Point.overOpen D.neighborhood} :=
    ⟨z, D.mem⟩
  let C := D.ambientProjectionChart p
  let A := localEtaleCoordinates X e z.underlying
  let a := localChart X e z z
  let b := localChart Z e (Point.map f z) (Point.map f z)
  have hpC : p ∈ C.source := D.mem_ambientProjectionChart_source p
  have hCp : C.symm (C p) = p := C.left_inv hpC
  have hcenter : C p = b := by
    rw [D.ambientProjectionChart_apply_of_mem p p hpC]
    change D.analyticCoordinates
        (ComplexPoint.asOpenPoint X D.neighborhood z D.mem) = b
    rw [ccm5_pullback_coordinates_apply X Z f e z z D hV hcoord D.mem]
    convert (localChart_apply_of_mem Z e (Point.map f z) (Point.map f z)
      (mem_localChart_source Z e (Point.map f z))).symm using 1 <;> rfl
  let L : (Fin e → ℂ) → (Fin e → ℂ) := fun v i ↦
    Point.evaluate A.ambientCoordinateOpen (A.ambientCoordinateSection i) (C.symm v).1
  have hL : AnalyticAt ℂ L b := by
    rw [← hcenter]
    exact AnalyticAt.pi fun i ↦
      D.analyticAt_ambientProjectionChart_symm_evaluate p (C.map_source hpC)
        A.ambientCoordinateOpen (A.ambientCoordinateSection i) (by
          rw [hCp]
          change z.underlying ∈ A.ambientCoordinateOpen
          simpa only [LocalEtaleCoordinates.ambientCoordinateOpen,
            Scheme.Opens.ι_image_top, Set.mem_ofPred_eq] using A.mem)
  have hleft :
      (L ∘ inclusionInComplexCharts Z X f e e z) =ᶠ[𝓝 a] id := by
    have hcontX : ContinuousAt (localChart X e z).symm a :=
      (localChart X e z).continuousAt_symm
        ((localChart X e z).map_source (mem_localChart_source X e z))
    let S : Set (ComplexPoint X) := Subtype.val '' C.source
    have hSopen : IsOpen S :=
      (Point.isOpen_overOpen D.neighborhood).isOpenEmbedding_subtypeVal.isOpenMap
        C.source C.open_source
    have haS : (localChart X e z).symm a ∈ S := by
      rw [(localChart X e z).left_inv (mem_localChart_source X e z)]
      exact ⟨p, hpC, rfl⟩
    have heS := hcontX (hSopen.mem_nhds haS)
    have heTarget := (localChart X e z).open_target.mem_nhds
      ((localChart X e z).map_source (mem_localChart_source X e z))
    have hcontMap : ContinuousAt
        (fun v => Point.map f ((localChart X e z).symm v)) a :=
      (Point.continuous_map f).continuousAt.comp hcontX
    have hmapCenter : Point.map f ((localChart X e z).symm a) ∈
        (localChart Z e (Point.map f z)).source := by
      rw [(localChart X e z).left_inv (mem_localChart_source X e z)]
      exact mem_localChart_source Z e (Point.map f z)
    have heMap := hcontMap
      ((localChart Z e (Point.map f z)).open_source.mem_nhds hmapCenter)
    filter_upwards [heS, heTarget, heMap] with v hvS hvTarget hvMap
    rcases hvS with ⟨xD, hxDC, hxD⟩
    have hxSource := (localChart X e z).map_target hvTarget
    have hxNeighborhood : (localChart X e z).symm v ∈
        Point.overOpen D.neighborhood := by
      rw [← hxD]
      exact xD.property
    have hxDsub : xD =
        ⟨(localChart X e z).symm v, hxNeighborhood⟩ :=
      Subtype.ext hxD
    have hchart : inclusionInComplexCharts Z X f e e z v = C xD := by
      dsimp only [inclusionInComplexCharts]
      rw [localChart_apply_of_mem Z e (Point.map f z)
        (Point.map f ((localChart X e z).symm v)) hvMap,
        D.ambientProjectionChart_apply_of_mem p xD hxDC]
      rw [hxDsub]
      exact (ccm5_pullback_coordinates_apply X Z f e z
        ((localChart X e z).symm v) D hV hcoord hxNeighborhood).symm
    apply funext
    intro i
    change Point.evaluate A.ambientCoordinateOpen
        (A.ambientCoordinateSection i)
        (C.symm (inclusionInComplexCharts Z X f e e z v)).1 = v i
    rw [hchart, C.left_inv hxDC]
    rw [hxD]
    calc
      Point.evaluate A.ambientCoordinateOpen (A.ambientCoordinateSection i)
          ((localChart X e z).symm v) =
          localChart X e z ((localChart X e z).symm v) i :=
        (localChart_apply_component_eq_evaluate X e z
          ((localChart X e z).symm v) hxSource i).symm
      _ = v i := congrFun ((localChart X e z).right_inv hvTarget) i
  have hφ := analyticAt_inclusionInComplexCharts Z X f e e z
  have hφcenter : inclusionInComplexCharts Z X f e e z a = b := by
    exact inclusionInComplexCharts_at_center Z X f e e z
  have hL' : AnalyticAt ℂ L
      (inclusionInComplexCharts Z X f e e z a) := by
    rw [hφcenter]
    exact hL
  have hc := hL'.differentiableAt.hasFDerivAt.comp a hφ.differentiableAt.hasFDerivAt
  have hinv :
      (fderiv ℂ L b).comp
          (fderiv ℂ (inclusionInComplexCharts Z X f e e z) a) =
        ContinuousLinearMap.id ℂ (Fin e → ℂ) :=
    by
      rw [← hφcenter]
      exact (hc.congr_of_eventuallyEq hleft.symm).unique (hasFDerivAt_id a)
  have hleftlin : Function.LeftInverse (fderiv ℂ L b)
      (fderiv ℂ (inclusionInComplexCharts Z X f e e z) a) := fun v ↦ by
    change ((fderiv ℂ L b).comp
      (fderiv ℂ (inclusionInComplexCharts Z X f e e z) a)) v = v
    rw [hinv]
    rfl
  have hinj := hleftlin.injective
  have hsurj : Function.Surjective
      (fderiv ℂ (inclusionInComplexCharts Z X f e e z) a) :=
    LinearMap.surjective_of_injective hinj
  exact ⟨hinj, hsurj⟩

/-- A smooth morphism has an étale-local section through each given complex point.
Source: Stacks Project, Lemma 37.38.5 (Slicing smooth morphisms),
https://stacks.math.columbia.edu/tag/055S. -/
theorem ccm5_smooth_etale_local_section_aux
    (X Z : Over (Spec ↧ℂ)) (f : X ⟶ Z) (e : ℕ)
    [SmoothOfRelativeDimension e Z.hom] [Smooth f.left] (z : ComplexPoint X) :
    ∃ (W : Over (Spec ↧ℂ)) (s : W ⟶ X) (t : W ⟶ Z)
      (_ : SmoothOfRelativeDimension e W.hom) (w : ComplexPoint W),
      Etale t.left ∧ s ≫ f = t ∧ Point.map s w = z := by
  exact ccm5_smooth_etale_local_section_construct X Z f e z

private theorem ccm5_chart_composition_eventually
    (X Y Z : Over (Spec ↧ℂ)) (f : X ⟶ Y) (g : Y ⟶ Z)
    (d e k : ℕ) [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension e Y.hom] [SmoothOfRelativeDimension k Z.hom]
    (z : ComplexPoint X) :
    (inclusionInComplexCharts Z Y g e k (Point.map f z) ∘
      inclusionInComplexCharts Y X f d e z) =ᶠ[𝓝 (localChart X d z z)]
        inclusionInComplexCharts Z X (f ≫ g) d k z := by
  let a := localChart X d z z
  have hcont : ContinuousAt
      (fun v => Point.map f ((localChart X d z).symm v)) a :=
    (Point.continuous_map f).continuousAt.comp
      ((localChart X d z).continuousAt_symm
        ((localChart X d z).map_source (mem_localChart_source X d z)))
  have hm : Point.map f ((localChart X d z).symm a) ∈
      (localChart Y e (Point.map f z)).source := by
    rw [(localChart X d z).left_inv (mem_localChart_source X d z)]
    exact mem_localChart_source Y e (Point.map f z)
  have he := hcont ((localChart Y e (Point.map f z)).open_source.mem_nhds hm)
  filter_upwards [he] with v hv
  dsimp only [Function.comp_def, inclusionInComplexCharts]
  rw [(localChart Y e (Point.map f z)).left_inv hv]
  simp only [Point.map_comp_apply]

/-- Chain rule in the existing absolute charts.
Source: `HasFDerivAt.comp` and the chart inverse identities. -/
theorem ccm5_chart_derivative_comp_aux
    (X Y Z : Over (Spec ↧ℂ)) (f : X ⟶ Y) (g : Y ⟶ Z)
    (d e k : ℕ) [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension e Y.hom] [SmoothOfRelativeDimension k Z.hom]
    (z : ComplexPoint X) :
    (fderiv ℂ (inclusionInComplexCharts Z Y g e k (Point.map f z))
      (localChart Y e (Point.map f z) (Point.map f z))).comp
      (fderiv ℂ (inclusionInComplexCharts Y X f d e z) (localChart X d z z)) =
    fderiv ℂ (inclusionInComplexCharts Z X (f ≫ g) d k z) (localChart X d z z) := by
  have hf := (analyticAt_inclusionInComplexCharts Y X f d e z).differentiableAt.hasFDerivAt
  have hg := (analyticAt_inclusionInComplexCharts Z Y g e k (Point.map f z)).differentiableAt.hasFDerivAt
  rw [← inclusionInComplexCharts_at_center Y X f d e z] at hg
  simpa only [inclusionInComplexCharts_at_center] using ((hg.comp _ hf).congr_of_eventuallyEq
    (ccm5_chart_composition_eventually X Y Z f g d e k z).symm).fderiv.symm

/-- Algebraic smoothness implies surjectivity of the analytic chart derivative.
Source: the étale-local section, the étale inverse function theorem, and the chain rule. -/
theorem ccm5_smooth_chart_derivative_surjective_aux
    (X Z : Over (Spec ↧ℂ)) (f : X ⟶ Z) (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Z.hom]
    [Smooth f.left] (z : ComplexPoint X) :
    Function.Surjective (fderiv ℂ (inclusionInComplexCharts Z X f d e z)
      (localChart X d z z)) := by
  obtain ⟨W, s, t, hW, w, ht, hst, hw⟩ :=
    ccm5_smooth_etale_local_section_aux X Z f e z
  let := hW
  let := ht
  have hcomp := ccm5_chart_derivative_comp_aux W X Z s f e d e w
  rw [hst, hw] at hcomp
  intro v
  obtain ⟨u, hu⟩ := (ccm5_etale_chart_derivative_bijective_aux W Z t e e w).2 v
  refine ⟨(fderiv ℂ (inclusionInComplexCharts X W s e d w)
    (localChart W e w w)) u, ?_⟩
  exact (DFunLike.congr_fun hcomp u).trans hu

private lemma ccm5_isPushout_biprod_cokernel_square
    {C : Type*} [Category C] [Preadditive C] [Limits.HasBinaryBiproducts C]
    {A B D E : C} {u : A ⟶ B} {v : A ⟶ D} {p : B ⟶ E} {q : D ⟶ E}
    (h : IsPushout u v p q) :
    IsPushout (biprod.lift u v) (u ≫ p)
      (biprod.map p q) (biprod.lift (𝟙 E) (𝟙 E)) := by
  apply IsPushout.mk'
  · ext <;> simp [h.w]
  · intro T a b ha hb
    have hlift (X Y Z : C) (f : X ⟶ Y) (g : X ⟶ Z) :
        biprod.lift f g = f ≫ biprod.inl + g ≫ biprod.inr := by
      ext <;> simp
    have hp₁ : p ≫ biprod.inl ≫ a = p ≫ biprod.inl ≫ b := by
      simpa [Category.assoc] using congrArg (fun z => biprod.inl ≫ z) ha
    have hq₂ : q ≫ biprod.inr ≫ a = q ≫ biprod.inr ≫ b := by
      simpa [Category.assoc] using congrArg (fun z => biprod.inr ≫ z) ha
    have hs : biprod.inl ≫ a + biprod.inr ≫ a =
        biprod.inl ≫ b + biprod.inr ≫ b := by
      rw [hlift E E E (𝟙 E) (𝟙 E)] at hb
      simpa only [Preadditive.add_comp, Category.id_comp] using hb
    have hq₁ : q ≫ biprod.inl ≫ a = q ≫ biprod.inl ≫ b := by
      rw [← Category.assoc, ← Category.assoc]
      have ht := congrArg (fun z => q ≫ z) hs
      simp only [Preadditive.comp_add, Category.assoc] at ht
      rw [hq₂] at ht
      simpa only [Category.assoc] using add_right_cancel ht
    have hp₂ : p ≫ biprod.inr ≫ a = p ≫ biprod.inr ≫ b := by
      rw [← Category.assoc, ← Category.assoc]
      have ht := congrArg (fun z => p ≫ z) hs
      simp only [Preadditive.comp_add, Category.assoc] at ht
      rw [hp₁] at ht
      simpa only [Category.assoc] using add_left_cancel ht
    apply biprod.hom_ext'
    · exact h.hom_ext hp₁ hq₁
    · exact h.hom_ext hp₂ hq₂
  · intro T a b hab
    have hlift (X Y Z : C) (f : X ⟶ Y) (g : X ⟶ Z) :
        biprod.lift f g = f ≫ biprod.inl + g ≫ biprod.inr := by
      ext <;> simp
    rw [hlift, Preadditive.add_comp] at hab
    let z₁ := h.desc (biprod.inl ≫ a) (q ≫ b - biprod.inr ≫ a) (by
      simp only [Category.assoc, Preadditive.comp_sub]
      have ht := hab
      simp only [Category.assoc] at ht
      rw [← h.w_assoc, eq_sub_iff_add_eq]
      exact ht)
    let z₂ := h.desc (p ≫ b - biprod.inl ≫ a) (biprod.inr ≫ a) (by
      simp only [Category.assoc, Preadditive.comp_sub]
      have ht := hab
      simp only [Category.assoc] at ht
      rw [sub_eq_iff_eq_add]
      simpa only [add_comm] using ht.symm)
    refine ⟨biprod.desc z₁ z₂, ?_, ?_⟩
    · apply biprod.hom_ext' <;> simp [z₁, z₂]
    · apply h.hom_ext <;> simp [z₁, z₂, Category.assoc]

private lemma ccm5_isPushout_freeAbelianSheaf_compl
    (T : TopCat.{0}) (A B : TopologicalSpace.Closeds T) (hAB : Disjoint A B) :
    IsPushout
      ((CategoryTheory.Sheaf.freeAbelianSheaf (Opens.grothendieckTopology T)).map
        (homOfLE (show (A ⊔ B).compl ≤ A.compl from
          fun _ hx hA => hx (Or.inl hA))))
      ((CategoryTheory.Sheaf.freeAbelianSheaf (Opens.grothendieckTopology T)).map
        (homOfLE (show (A ⊔ B).compl ≤ B.compl from
          fun _ hx hB => hx (Or.inr hB))))
      ((CategoryTheory.Sheaf.freeAbelianSheaf (Opens.grothendieckTopology T)).map
        (homOfLE (show A.compl ≤ ⊤ from le_top)))
      ((CategoryTheory.Sheaf.freeAbelianSheaf (Opens.grothendieckTopology T)).map
        (homOfLE (show B.compl ≤ ⊤ from le_top))) := by
  let sq : Square (Opens T) := Square.mk
    (homOfLE (show (A ⊔ B).compl ≤ A.compl from
      fun _ hx hA => hx (Or.inl hA)))
    (homOfLE (show (A ⊔ B).compl ≤ B.compl from
      fun _ hx hB => hx (Or.inr hB)))
    (homOfLE (show A.compl ≤ ⊤ from le_top))
    (homOfLE (show B.compl ≤ ⊤ from le_top)) (Subsingleton.elim _ _)
  have hp : sq.IsPullback := by
    refine Square.IsPullback.mk sq (PullbackCone.IsLimit.mk sq.fac
      (fun s => homOfLE (fun x hx hab => hab.elim (s.fst.le hx) (s.snd.le hx)))
      (fun s => Subsingleton.elim _ _) (fun s => Subsingleton.elim _ _)
      (fun s m hm₁ hm₂ => Subsingleton.elim _ _))
  have hc : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈
      Opens.grothendieckTopology T sq.X₄ := by
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    by_cases ha : x ∈ A.compl
    · refine ⟨A.compl, sq.f₂₄, ?_, ha⟩
      exact Sieve.ofArrows_mk _ _ WalkingPair.left
    · have hxA : x ∈ A := Classical.byContradiction ha
      have hb : x ∈ B.compl := fun hxB => False.elim (hAB.le_bot ⟨hxA, hxB⟩)
      refine ⟨B.compl, sq.f₃₄, ?_, hb⟩
      exact Sieve.ofArrows_mk _ _ WalkingPair.right
  exact GrothendieckTopology.MayerVietorisSquare.isPushoutAddCommGrpFreeSheaf
    (GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback sq hp hc)

private lemma ccm5_isIso_cokernel_biprod_map
    {C : Type*} [Category C] [Preadditive C] [Limits.HasBinaryBiproducts C]
    {A B D E : C} (p : A ⟶ B) (q : D ⟶ E)
    [HasCokernel p] [HasCokernel q] [HasCokernel (biprod.map p q)] :
    IsIso (cokernel.desc (biprod.map p q)
      (biprod.map (cokernel.π p) (cokernel.π q)) (by ext <;> simp)) := by
  let d := cokernel.desc (biprod.map p q)
    (biprod.map (cokernel.π p) (cokernel.π q)) (by ext <;> simp)
  let e₁ := cokernel.desc p (biprod.inl ≫ cokernel.π (biprod.map p q)) (by
    rw [← Category.assoc, ← biprod.inl_map, Category.assoc, cokernel.condition, comp_zero])
  let e₂ := cokernel.desc q (biprod.inr ≫ cokernel.π (biprod.map p q)) (by
    rw [← Category.assoc, ← biprod.inr_map, Category.assoc, cokernel.condition, comp_zero])
  refine ⟨⟨biprod.desc e₁ e₂, ?_, ?_⟩⟩
  · apply (cancel_epi (cokernel.π (biprod.map p q))).1
    apply biprod.hom_ext' <;> simp [d, e₁, e₂]
  · apply biprod.hom_ext' <;> apply (cancel_epi (cokernel.π _)).1 <;>
      simp [d, e₁, e₂]

private lemma ccm5_isIso_cokernel_split
    {C : Type*} [Category C] [Abelian C]
    {A B D E : C} {u : A ⟶ B} {v : A ⟶ D} {p : B ⟶ E} {q : D ⟶ E}
    (h : IsPushout u v p q) :
    IsIso (biprod.lift
      (cokernel.map (u ≫ p) p u (𝟙 E) (by simp))
      (cokernel.map (u ≫ p) q v (𝟙 E) (by simpa using h.w))) := by
  let sq := (ccm5_isPushout_biprod_cokernel_square h).flip
  let d := cokernel.desc (biprod.map p q)
    (biprod.map (cokernel.π p) (cokernel.π q)) (by ext <;> simp)
  haveI : IsIso d := ccm5_isIso_cokernel_biprod_map p q
  haveI := isIso_cokernel_map_of_isPushout sq
  have he : biprod.lift
      (cokernel.map (u ≫ p) p u (𝟙 E) (by simp))
      (cokernel.map (u ≫ p) q v (𝟙 E) (by simpa using h.w)) =
      cokernel.map _ _ _ _ sq.w ≫ d := by
    apply (cancel_epi (cokernel.π (u ≫ p))).1
    ext <;> simp [d, sq, cokernel.map]
  rw [he]
  infer_instance

section SupportSplitting


private lemma ccm5_isIso_cokernel_split_of_eq
    {C : Type*} [Category C] [Abelian C]
    {A B D E : C} {u : A ⟶ B} {v : A ⟶ D} {p : B ⟶ E} {q : D ⟶ E}
    (h : IsPushout u v p q) {f : A ⟶ E} (hf : u ≫ p = f) :
    IsIso (biprod.lift
      (cokernel.map f p u (𝟙 E) (by simp [← hf]))
      (cokernel.map f q v (𝟙 E) (by simpa [← hf] using h.w))) := by
  subst f
  exact ccm5_isIso_cokernel_split h

abbrev ccm5_pair (T : TopCat.{0}) (S : Closeds T) :=
  CategoryTheory.Sheaf.pairSheaf (J := Opens.grothendieckTopology T)
    (homOfLE (show S.compl ≤ ⊤ from le_top))

abbrev ccm5_pairMap {T : TopCat.{0}} {S R : Closeds T} (h : S ≤ R) :
    ccm5_pair T R ⟶ ccm5_pair T S :=
  CategoryTheory.Sheaf.pairSheafMap
    (homOfLE (show S.compl ≤ ⊤ from le_top))
    (homOfLE (show R.compl ≤ ⊤ from le_top))
    (homOfLE (show R.compl ≤ S.compl from fun _ hx hs => hx (h hs)))
    (𝟙 _) (Subsingleton.elim _ _)

private lemma ccm5_pairMap_comp {T : TopCat.{0}} {S R Q : Closeds T}
    (h : S ≤ R) (k : R ≤ Q) :
    ccm5_pairMap k ≫ ccm5_pairMap h = ccm5_pairMap (h.trans k) := by
  rw [← CategoryTheory.Sheaf.pairSheafMap_comp]
  rfl

private lemma ccm5_pair_split (T : TopCat.{0}) (A B : Closeds T)
    (h : Disjoint A B) :
    IsIso (biprod.lift (ccm5_pairMap (show A ≤ A ⊔ B from le_sup_left))
      (ccm5_pairMap (show B ≤ A ⊔ B from le_sup_right))) := by
  let G := CategoryTheory.Sheaf.freeAbelianSheaf (Opens.grothendieckTopology T)
  let u := G.map (homOfLE (show (A ⊔ B).compl ≤ A.compl from
    fun _ hx ha => hx (Or.inl ha)))
  let v := G.map (homOfLE (show (A ⊔ B).compl ≤ B.compl from
    fun _ hx hb => hx (Or.inr hb)))
  let p := G.map (homOfLE (show A.compl ≤ ⊤ from le_top))
  let q := G.map (homOfLE (show B.compl ≤ ⊤ from le_top))
  have hp : u ≫ p = G.map (homOfLE (show (A ⊔ B).compl ≤ ⊤ from le_top)) := by
    rw [← G.map_comp]
    rfl
  have hh := ccm5_isIso_cokernel_split_of_eq
    (ccm5_isPushout_freeAbelianSheaf_compl T A B h) hp
  convert hh using 2 <;>
    dsimp only [ccm5_pairMap, CategoryTheory.Sheaf.pairSheafMap] <;>
    congr 1 <;>
    exact G.map_id _

/-- The additive structure inherited from the supported Ext group.
Source: `CategoryTheory.Abelian.Ext.instAddCommGroup`. -/
local instance ccm5_supportedGroup (T : TopCat.{0}) (F : TopCat.Sheaf AddCommGrpCat T)
    (S : Closeds T) (n : ℕ) : AddCommGroup (TopCat.Sheaf.supportH T S F n) :=
  Abelian.Ext.instAddCommGroup

abbrev ccm5_enlarge {T : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat T)
    {S R : Closeds T} (h : S ≤ R) (n : ℕ) :
    TopCat.Sheaf.supportH T S F n →+ TopCat.Sheaf.supportH T R F n :=
  (Abelian.Ext.mk₀ (ccm5_pairMap h)).precomp F (zero_add n)

private lemma ccm5_enlarge_comp {T : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat T)
    {S R Q : Closeds T} (h : S ≤ R) (k : R ≤ Q) (n : ℕ)
    (x : TopCat.Sheaf.supportH T S F n) :
    ccm5_enlarge F k n (ccm5_enlarge F h n x) =
      ccm5_enlarge F (h.trans k) n x := by
  change (Abelian.Ext.mk₀ _).comp ((Abelian.Ext.mk₀ _).comp x (zero_add n)) (zero_add n) = _
  rw [Abelian.Ext.mk₀_comp_mk₀_assoc, ccm5_pairMap_comp]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency.types false in
private lemma ccm5_binary_enlarge_bijective
    (T : TopCat.{0}) (F : TopCat.Sheaf AddCommGrpCat T)
    (A B : Closeds T) (h : Disjoint A B) (n : ℕ) :
    Function.Bijective (fun x :
      TopCat.Sheaf.supportH T A F n × TopCat.Sheaf.supportH T B F n =>
      ccm5_enlarge F (show A ≤ A ⊔ B from le_sup_left) n x.1 +
      ccm5_enlarge F (show B ≤ A ⊔ B from le_sup_right) n x.2) := by
  let d := biprod.lift (ccm5_pairMap (show A ≤ A ⊔ B from le_sup_left))
    (ccm5_pairMap (show B ≤ A ⊔ B from le_sup_right))
  haveI : IsIso d := ccm5_pair_split T A B h
  let e : (Abelian.Ext (ccm5_pair T A) F n × Abelian.Ext (ccm5_pair T B) F n) ≃+
      Abelian.Ext (ccm5_pair T (A ⊔ B)) F n :=
    Abelian.Ext.biprodAddEquiv.symm.trans
    (Abelian.Ext.precompAddEquiv (asIso d) F n)
  have he : (fun x :
      TopCat.Sheaf.supportH T A F n × TopCat.Sheaf.supportH T B F n =>
      ccm5_enlarge F (show A ≤ A ⊔ B from le_sup_left) n x.1 +
      ccm5_enlarge F (show B ≤ A ⊔ B from le_sup_right) n x.2) = e := by
    funext x
    change _ = (Abelian.Ext.mk₀ d).comp
      ((Abelian.Ext.mk₀ (biprod.fst (X := ccm5_pair T A) (Y := ccm5_pair T B))).comp x.1 (zero_add n) +
       (Abelian.Ext.mk₀ (biprod.snd (X := ccm5_pair T A) (Y := ccm5_pair T B))).comp x.2 (zero_add n)) (zero_add n)
    rw [Abelian.Ext.comp_add, Abelian.Ext.mk₀_comp_mk₀_assoc,
      Abelian.Ext.mk₀_comp_mk₀_assoc]
    simp only [d, biprod.lift_fst, biprod.lift_snd]
    rfl
  rw [he]
  exact e.bijective

private lemma ccm5_empty_support_subsingleton
    (T : TopCat.{0}) (F : TopCat.Sheaf AddCommGrpCat T) (n : ℕ) :
    Subsingleton (TopCat.Sheaf.supportH T ⊥ F n) := by
  have hz : IsZero (ccm5_pair T ⊥) := by
    let f : (⊥ : Closeds T).compl ⟶ (⊤ : Opens T) := homOfLE le_top
    have hc : (⊥ : Closeds T).compl = ⊤ := by
      ext x
      simp [Closeds.compl]
    haveI : IsIso f := ⟨⟨homOfLE (by rw [hc]), Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩⟩
    exact isZero_cokernel_of_epi
      ((CategoryTheory.Sheaf.freeAbelianSheaf (Opens.grothendieckTopology T)).map f)
  refine ⟨fun x y => ?_⟩
  have he (z : TopCat.Sheaf.supportH T ⊥ F n) : z = 0 := by
    rw [← Abelian.Ext.mk₀_id_comp z, hz.eq_of_src (𝟙 _) 0,
      Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
  exact (he x).trans (he y).symm

private lemma ccm5_finite_enlarge_bijective
    (T : TopCat.{0}) (F : TopCat.Sheaf AddCommGrpCat T) (n r : ℕ)
    (S : Fin r → Closeds T) (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (Z : Closeds T) (h : ∀ i, S i ≤ Z) (hZ : (⨆ i, S i) = Z) :
    Function.Bijective (fun x : ∀ i, TopCat.Sheaf.supportH T (S i) F n =>
      ∑ i, ccm5_enlarge F (h i) n (x i)) := by
  classical
  induction r generalizing Z with
  | zero =>
    have hz : Z = ⊥ := by simpa only [iSup_of_empty] using hZ.symm
    clear hZ
    subst Z
    haveI := ccm5_empty_support_subsingleton T F n
    constructor
    · intro x y _
      funext i
      exact Fin.elim0 i
    · intro y
      exact ⟨fun i => Fin.elim0 i, Subsingleton.elim _ _⟩
  | succ r ih =>
    have hz : S 0 ⊔ (⨆ i : Fin r, S i.succ) = Z := by
      rw [← hZ]
      apply le_antisymm
      · exact sup_le (le_iSup S 0) (iSup_le fun i => le_iSup S i.succ)
      · apply iSup_le
        intro i
        exact Fin.cases le_sup_left
          (fun j => le_sup_of_le_right (le_iSup (fun k : Fin r => S k.succ) j)) i
    clear hZ
    subst Z
    have hd : Disjoint (S 0) (⨆ i : Fin r, S i.succ) := by
      rw [← Finset.sup_univ_eq_iSup, Finset.disjoint_sup_right]
      intro i _
      exact hS (Fin.succ_ne_zero i).symm
    have hb := ccm5_binary_enlarge_bijective T F (S 0) (⨆ i : Fin r, S i.succ) hd n
    have ht := ih (fun i => S i.succ)
      (fun i j hij => hS (fun he => hij (Fin.succ_injective _ he)))
      (⨆ i : Fin r, S i.succ) (fun i => le_iSup (fun j : Fin r => S j.succ) i) rfl
    have he (x : ∀ i, TopCat.Sheaf.supportH T (S i) F n) :
        (∑ i, ccm5_enlarge F (h i) n (x i)) =
        ccm5_enlarge F (show S 0 ≤ S 0 ⊔ (⨆ i : Fin r, S i.succ) from le_sup_left) n (x 0) +
        ccm5_enlarge F (show (⨆ i : Fin r, S i.succ) ≤
          S 0 ⊔ (⨆ i : Fin r, S i.succ) from le_sup_right) n
          (∑ i : Fin r, ccm5_enlarge F (le_iSup (fun j : Fin r => S j.succ) i) n
            (x i.succ)) := by
      rw [Fin.sum_univ_succ, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact (ccm5_enlarge_comp F _ _ n (x i.succ)).symm
    constructor
    · intro x y hxy
      dsimp only at hxy
      rw [he x, he y] at hxy
      have hp : (x 0, ∑ i : Fin r,
          ccm5_enlarge F (le_iSup (fun j : Fin r => S j.succ) i) n (x i.succ)) =
          (y 0, ∑ i : Fin r,
          ccm5_enlarge F (le_iSup (fun j : Fin r => S j.succ) i) n (y i.succ)) :=
        hb.1 hxy
      have htxy : (fun i : Fin r => x i.succ) = (fun i : Fin r => y i.succ) :=
        ht.1 (congrArg Prod.snd hp)
      funext i
      refine Fin.cases (congrArg Prod.fst hp) (fun j => congrFun htxy j) i
    · intro y
      obtain ⟨⟨a, b⟩, hab⟩ := hb.2 y
      obtain ⟨x, hx⟩ := ht.2 b
      refine ⟨Fin.cons a x, ?_⟩
      dsimp only
      rw [he]
      dsimp only at hx hab
      simpa only [Fin.cons_zero, Fin.cons_succ, hx] using hab

/-- Finite disjoint closed supports split supported cohomology in every degree
under the canonical sum of enlargement maps.
Source: Bredon, *Sheaf Theory*, second edition, Chapter II, cohomology with supports. -/
theorem ccm5_disjoint_supportSum_bijective_aux
    (T : TopCat.{0}) (F : TopCat.Sheaf AddCommGrpCat T)
    (r : ℕ) (S : Fin r → TopologicalSpace.Closeds T)
    (hS : Pairwise (fun i j => Disjoint (S i) (S j))) (n : ℕ) :
    Function.Bijective (ccm5_supportSum T F r S n) := by
  classical
  have he : (fun x => ccm5_supportSum T F r S n x) =
      (fun x : ∀ i, TopCat.Sheaf.supportH T (S i) F n =>
        ∑ i, ccm5_enlarge F (le_iSup S i) n (x i)) := by
    funext x
    simp only [ccm5_supportSum, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply]
    rfl
  change Function.Bijective (fun x => ccm5_supportSum T F r S n x)
  rw [he]
  exact ccm5_finite_enlarge_bijective T F n r S hS (⨆ i, S i)
    (fun i => le_iSup S i) rfl

end SupportSplitting

/-- Excision for the relative pair sheaves of two opens.
Source: `Opens.mayerVietorisSquare` and `isIso_cokernel_map_of_isPushout`. -/
theorem ccm5_pairSheaf_excision_isIso
    (T : TopCat.{0}) (U V : Opens T) :
    IsIso (CategoryTheory.Sheaf.pairSheafMap
      (J := Opens.grothendieckTopology T)
      (homOfLE (show V ≤ U ⊔ V from le_sup_right))
      (homOfLE (show U ⊓ V ≤ U from inf_le_left))
      (homOfLE inf_le_right) (homOfLE le_sup_left) (Subsingleton.elim _ _)) := by
  exact CategoryTheory.Limits.isIso_cokernel_map_of_isPushout
    (Opens.mayerVietorisSquare U V).isPushoutAddCommGrpFreeSheaf

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Vanishing of both outer terms in the nested-pair sequence kills the middle term.
Source: `CategoryTheory.Abelian.Ext.contravariant_sequence_exact₂'`. -/
theorem ccm5_relH_nested_middle_subsingleton
    (T : TopCat.{0}) (F : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    {W U V : Opens T} (f : W ⟶ U) (g : U ⟶ V) (n : ℕ)
    (hsmall : Subsingleton (CategoryTheory.Sheaf.relH F n g))
    (hlayer : Subsingleton (CategoryTheory.Sheaf.relH F n f)) :
    Subsingleton (CategoryTheory.Sheaf.relH F n (f ≫ g)) := by
  let := hsmall
  let := hlayer
  let hS := CategoryTheory.Sheaf.pairNestedShortComplex_shortExact
    (J := Opens.grothendieckTopology T) f g
  exact AddCommGrpCat.subsingleton_of_isZero
    ((Abelian.Ext.contravariant_sequence_exact₂' hS F n).isZero_X₂
      ((@AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of
        (CategoryTheory.Sheaf.relH F n g)) hsmall).eq_zero_of_src _)
      ((@AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of
        (CategoryTheory.Sheaf.relH F n f)) hlayer).eq_zero_of_tgt _))

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The pair layer vanishes when the ambient supported group and next boundary group do.
Source: `CategoryTheory.Abelian.Ext.contravariant_sequence_exact₁'`. -/
theorem ccm5_relH_nested_layer_subsingleton
    (T : TopCat.{0}) (F : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    {W U V : Opens T} (f : W ⟶ U) (g : U ⟶ V) (n : ℕ)
    (hbig : Subsingleton (CategoryTheory.Sheaf.relH F n (f ≫ g)))
    (hnext : Subsingleton (CategoryTheory.Sheaf.relH F (n + 1) g)) :
    Subsingleton (CategoryTheory.Sheaf.relH F n f) := by
  let := hbig
  let := hnext
  let hS := CategoryTheory.Sheaf.pairNestedShortComplex_shortExact
    (J := Opens.grothendieckTopology T) f g
  exact AddCommGrpCat.subsingleton_of_isZero
    ((Abelian.Ext.contravariant_sequence_exact₁' hS F n (n + 1) (by omega)).isZero_X₂
      ((@AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of
        (CategoryTheory.Sheaf.relH F n (f ≫ g))) hbig).eq_zero_of_src _)
      ((@AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of
        (CategoryTheory.Sheaf.relH F (n + 1) g)) hnext).eq_zero_of_tgt _))
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Supported cohomology of a union vanishes if both supports and the next
intersection group vanish.
Source: relative-pair excision and the nested-pair long exact sequence. -/
theorem ccm5_supportH_union_subsingleton
    (T : TopCat.{0}) (F : CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    (A B : Closeds T) (n : ℕ)
    (hA : Subsingleton (TopCat.Sheaf.supportH T A F n))
    (hB : Subsingleton (TopCat.Sheaf.supportH T B F n))
    (hAB : Subsingleton (TopCat.Sheaf.supportH T (A ⊓ B) F (n + 1))) :
    Subsingleton (TopCat.Sheaf.supportH T (A ⊔ B) F n) := by
  let U := A.compl
  let V := B.compl
  have hnext : Subsingleton (CategoryTheory.Sheaf.relH F (n + 1)
      (homOfLE (show U ⊔ V ≤ ⊤ from le_top))) := by
    have he : (A ⊓ B).compl = U ⊔ V := by
      ext z
      change ¬ (z ∈ A ∧ z ∈ B) ↔ (z ∉ A ∨ z ∉ B)
      exact not_and_or
    exact (congrArg (fun O : Opens T => Subsingleton (CategoryTheory.Sheaf.relH F
      (n + 1) (homOfLE (show O ≤ ⊤ from le_top)))) he).mp hAB
  have hlayer := ccm5_relH_nested_layer_subsingleton T F
    (homOfLE (show V ≤ U ⊔ V from le_sup_right))
    (homOfLE (show U ⊔ V ≤ ⊤ from le_top)) n hB hnext
  let e := CategoryTheory.Sheaf.pairSheafMap
    (J := Opens.grothendieckTopology T)
    (homOfLE (show V ≤ U ⊔ V from le_sup_right))
    (homOfLE (show U ⊓ V ≤ U from inf_le_left))
    (homOfLE inf_le_right) (homOfLE le_sup_left) (Subsingleton.elim _ _)
  let : IsIso e := ccm5_pairSheaf_excision_isIso T U V
  let := hlayer
  have hsmallLayer : Subsingleton (CategoryTheory.Sheaf.relH F n
      (homOfLE (show U ⊓ V ≤ U from inf_le_left))) := by
    let ee : CategoryTheory.Sheaf.relH F n
        (homOfLE (show U ⊓ V ≤ U from inf_le_left)) ≃+
        CategoryTheory.Sheaf.relH F n
        (homOfLE (show V ≤ U ⊔ V from le_sup_right)) :=
      Abelian.Ext.precompAddEquiv (asIso e).symm F n
    exact ee.injective.subsingleton
  have h := ccm5_relH_nested_middle_subsingleton T F
    (homOfLE (show U ⊓ V ≤ U from inf_le_left))
    (homOfLE (show U ≤ ⊤ from le_top)) n hA hsmallLayer
  have he : (A ⊔ B).compl = U ⊓ V := by
    ext z
    simp [U, V]
  exact (congrArg (fun O : Opens T => Subsingleton (CategoryTheory.Sheaf.relH F
    n (homOfLE (show O ≤ ⊤ from le_top)))) he).mpr h

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The smooth part of a component has no section cohomology below its codimension degree.
Source: `cycleComponentSmoothSupport_exists_supportedInjectiveSection_vanishing` and
`TopCat.Sheaf.sectionCohomology_isZero_of_cofinal_lower_vanishing`. -/
theorem ccm5_component_smoothLayer_homology_isZero
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (x : X.left) (p : ℕ) (hx : Order.coheight x = p)
    (n : ℤ) (hn : n < 2 * (p : ℤ)) :
    CategoryTheory.Limits.IsZero ((((TopCat.Sheaf.supportEvaluation (TopCat.of (ComplexPoint X))
      (cycleComponentSmoothSupportAmbientOpen X x)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (complexSupportInjectiveComplex X
          (cycleComponentAnalyticClosedSupport X x))).homology n) := by
  apply TopCat.Sheaf.sectionCohomology_isZero_of_cofinal_lower_vanishing
    (TopCat.of (ComplexPoint X)) _ _ 0 n
  · exact fun j => TopCat.Sheaf.sheafSectionsSupportedOutside_isFlasque
      (TopCat.of (ComplexPoint X)) (cycleComponentAnalyticClosedSupport X x).compl
      ((ambientRationalInjectiveComplex X).X j)
  · exact fun j hj y hy V hyV =>
      cycleComponentSmoothSupport_exists_supportedInjectiveSection_vanishing
        X x hx j (ne_of_lt (hj.trans_lt hn)) y hy V hyV


set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- A single prime support has no cohomology below twice its coheight.
Source: smooth local support purity, singular-boundary vanishing, and localization. -/
theorem ccm5_component_supportH_subsingleton_of_lt
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (x : X.left) (p : ℕ) (hx : Order.coheight x = p)
    (n : ℕ) (hn : n < 2 * p) :
    Subsingleton (TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X))
      (cycleComponentAnalyticClosedSupport X x)
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) n) := by
  let T := TopCat.of (ComplexPoint X)
  let Z := cycleComponentSingularAnalyticClosedFiltration X x 0
  let F := (TopCat.Sheaf.constantFunctor T).obj (AddCommGrpCat.of ℚ)
  let K := ambientRationalInjectiveComplex X
  have hs : Subsingleton (TopCat.Sheaf.supportH T Z F n) :=
    AddCommGrpCat.subsingleton_of_isZero
      (cycleComponentSingularBoundaryRelH_isZero_of_lt X x hx n (by omega))
  let := hs
  let e := rationalSupportAddEquivSupportedInjectiveHomology X Z n
  have hsmall : CategoryTheory.Limits.IsZero ((((TopCat.Sheaf.supportEvaluation T ⊤).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (complexSupportInjectiveComplex X Z)).homology (n : ℤ)) := by
    let := e.symm.injective.subsingleton
    exact AddCommGrpCat.isZero_of_subsingleton _
  have hvan := TopCat.Sheaf.nestedSupportRestriction_middle_homology_isZero T
    (cycleComponentSupportComplement_le_smoothAmbientOpen X x) K
    (fun j => TopCat.Sheaf.injective_isFlasque _ _) (n : ℤ) hsmall
    (ccm5_component_smoothLayer_homology_isZero X x p hx n (by omega))
  let : Subsingleton ((((TopCat.Sheaf.supportEvaluation T ⊤).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (complexSupportInjectiveComplex X
        (cycleComponentAnalyticClosedSupport X x))).homology (n : ℤ)) :=
    AddCommGrpCat.subsingleton_of_isZero hvan
  exact (rationalSupportAddEquivSupportedInjectiveHomology X
    (cycleComponentAnalyticClosedSupport X x) n).injective.subsingleton

/-- A nonempty closed set can be split into one generic component and a smaller remainder.
Source: `NoetherianSpace.exists_finset_irreducible`, finite maximality, and sobriety. -/
theorem ccm5_closed_generic_split (X : Scheme) [NoetherianSpace X]
    (S : Closeds X) (hne : S ≠ ⊥) :
    ∃ (x : X) (B : Closeds X),
      S = (⟨closure ({x} : Set X), isClosed_closure⟩ : Closeds X) ⊔ B ∧
      B < S ∧ x ∉ B := by
  classical
  obtain ⟨s, hs, hS⟩ := NoetherianSpace.exists_finset_irreducible S
  have hsne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hS
    exact hne (by simpa using hS)
  obtain ⟨A, hA⟩ := s.exists_maximal hsne
  have hi := hs ⟨A, hA.1⟩
  let x := hi.genericPoint
  let B := (s.erase A).sup id
  have hx : closure ({x} : Set X) = (A : Set X) :=
    hi.closure_genericPoint A.isClosed
  have hxA : x ∈ A := by
    change x ∈ (A : Set X)
    rw [← hx]
    exact subset_closure (Set.mem_singleton x)
  have hxB : x ∉ B := by
    intro hm
    change x ∈ (↑((s.erase A).sup id) : Set X) at hm
    rw [Closeds.coe_finset_sup, Finset.sup_eq_iSup] at hm
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp hm
    have hAC : A ≤ C := by
      change (A : Set X) ⊆ (C : Set X)
      rw [← hx]
      exact closure_minimal (Set.singleton_subset_iff.mpr hxC) C.isClosed
    have he : C = A := le_antisymm (hA.2 (Finset.mem_of_mem_erase hC) hAC) hAC
    exact (Finset.ne_of_mem_erase hC) he
  have hsup : A ⊔ B = S := by
    rw [hS, ← Finset.insert_erase hA.1, Finset.sup_insert]
    rfl
  have hBS : B < S := lt_of_le_of_ne (hsup ▸ le_sup_right) (by
    intro he
    apply hxB
    rw [he, ← hsup]
    exact Or.inl hxA)
  refine ⟨x, B, ?_, hBS, hxB⟩
  have hAx : (⟨closure ({x} : Set X), isClosed_closure⟩ : Closeds X) = A :=
    SetLike.coe_injective hx
  rw [hAx]
  exact hsup.symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Empty support has zero rational supported cohomology.
Source: `TopCat.Sheaf.supportedSections_top_homology_isZero`. -/
theorem ccm5_supportH_bot_subsingleton
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) :
    Subsingleton (TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X)) ⊥
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) n) := by
  let T := TopCat.of (ComplexPoint X)
  let : Subsingleton ((((TopCat.Sheaf.supportEvaluation T ⊤).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (complexSupportInjectiveComplex X ⊥)).homology (n : ℤ)) :=
    AddCommGrpCat.subsingleton_of_isZero (by
      have he : (⊥ : Closeds (ComplexPoint X)).compl = ⊤ := by ext; simp
      simpa only [complexSupportInjectiveComplex, he] using
        TopCat.Sheaf.supportedSections_top_homology_isZero T ⊤
          (ambientRationalInjectiveComplex X) n)
  exact (rationalSupportAddEquivSupportedInjectiveHomology X ⊥ n).injective.subsingleton


set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Closed algebraic supports of coheight at least `p` have no rational supported
cohomology below `2p`.
Source: Noetherian induction, component purity, and supported union localization. -/
theorem ccm5_closed_supportH_subsingleton_of_coheight
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (S : Closeds X.left) (p n : ℕ)
    (hc : ∀ z ∈ S, (p : ℕ∞) ≤ Order.coheight z) (hn : n < 2 * p) :
    Subsingleton (TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X))
      (S.preimage (continuous_underlying_to_zariski X))
      ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
        (AddCommGrpCat.of ℚ)) n) := by
  classical
  let : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let : IsNoetherian X.left := { }
  revert p n
  induction S using (wellFounded_lt (α := Closeds X.left)).induction with
  | h S ih =>
    intro p n hc hn
    by_cases hSbot : S = ⊥
    · subst S
      exact ccm5_supportH_bot_subsingleton X n
    obtain ⟨x, B, hS, hBS, hxB⟩ := ccm5_closed_generic_split X.left S hSbot
    let C : Closeds X.left := ⟨closure ({x} : Set X.left), isClosed_closure⟩
    have hxC : x ∈ C := subset_closure (Set.mem_singleton x)
    have hxS : x ∈ S := by rw [hS]; exact Or.inl hxC
    have hfin : Order.coheight x ≠ ⊤ := ne_of_lt
      (lt_of_le_of_lt (SmoothOfRelativeDimension.coheight_le_complex
        (f := X.hom) (d := dim X.left) x) (WithTop.coe_lt_top _))
    let m := (Order.coheight x).toNat
    have hm : Order.coheight x = m := (ENat.natCast_toNat hfin).symm
    have hpm : p ≤ m := by
      have hh := hc x hxS
      rw [hm] at hh
      exact_mod_cast hh
    have hA : Subsingleton (TopCat.Sheaf.supportH (TopCat.of (ComplexPoint X))
        (C.preimage (continuous_underlying_to_zariski X))
        ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint X))).obj
          (AddCommGrpCat.of ℚ)) n) :=
      ccm5_component_supportH_subsingleton_of_lt X x m hm n (by omega)
    have hB := ih B hBS p n (fun z hz => hc z (hBS.le hz)) hn
    have hI := ih (C ⊓ B) (lt_of_le_of_lt inf_le_right hBS) (p + 1) (n + 1)
      (by
        intro z hz
        have hzx : z ≤ x := Scheme.le_iff_specializes.mpr
          (specializes_iff_mem_closure.mpr hz.1)
        have hlt : z < x := lt_iff_le_not_ge.mpr ⟨hzx, fun hxz => by
          have he : z = x := ((Scheme.le_iff_specializes.mp hxz).antisymm
            (Scheme.le_iff_specializes.mp hzx)).eq
          exact hxB (he ▸ hz.2)⟩
        calc
          ((p + 1 : ℕ) : ℕ∞) ≤ Order.coheight x + 1 := by
            rw [hm]
            exact_mod_cast Nat.add_le_add_right hpm 1
          _ ≤ Order.coheight z := Order.coheight_add_one_le hlt)
      (by omega)
    have he : S.preimage (continuous_underlying_to_zariski X) =
        C.preimage (continuous_underlying_to_zariski X) ⊔
          B.preimage (continuous_underlying_to_zariski X) := by
      rw [hS]
      rfl
    rw [he]
    exact ccm5_supportH_union_subsingleton _ _ _ _ n hA hB hI

end HodgeLean.Adapters

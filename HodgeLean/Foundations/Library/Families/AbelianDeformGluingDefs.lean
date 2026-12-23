module

public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import HodgeLean.Ported.Stacks.StacksFrontier.CategoryTheory.Sites.CechComplex
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Marked smooth lifts and the Čech data of a square-zero extension. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing

universe u

variable {R' R : Type u} [CommRing R'] [CommRing R]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)

/-- A smooth lift with a specified identification of its reduction.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure MarkedSmoothLift (f : X ⟶ Spec (CommRingCat.of R))
    (π : R' →+* R) where
  Y : Scheme.{u}
  g : Y ⟶ Spec (CommRingCat.of R')
  reduction : X ⟶ Y
  pullback : IsPullback reduction f g σ[π]
  smooth : Smooth g

attribute [instance] MarkedSmoothLift.smooth

/-- An affine chart lift and the corresponding opens on the nilpotent thickening.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) 4. -/
structure ChartLift (f : X ⟶ Spec (CommRingCat.of R)) (π : R' →+* R) (U : X.Opens) where
  lift : MarkedSmoothLift (U.ι ≫ f) π
  affine : IsAffine lift.Y
  liftOpen : {W : X.Opens // W ≤ U} →o lift.Y.Opens
  liftOpen_top : liftOpen ⟨U, le_rfl⟩ = ⊤
  liftOpen_reduce : ∀ W h,
    lift.reduction ⁻¹ᵁ liftOpen ⟨W, h⟩ = U.ι ⁻¹ᵁ W

namespace ChartLift

variable {π : R' →+* R} {U : X.Opens} (C : ChartLift f π U)

/-- The reduction on sections over a subopen of a chart.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def reduce {W : X.Opens} (h : W ≤ U) : Γ(C.lift.Y, C.liftOpen ⟨W, h⟩) ⟶ Γ(X, W) :=
  (Scheme.homOfLE X h ≫ C.lift.reduction).appLE _ ⊤ (by
    rw [Scheme.Hom.comp_preimage, C.liftOpen_reduce, ← Scheme.Hom.comp_preimage,
      Scheme.homOfLE_ι]
    simpa only [Scheme.Opens.opensRange_ι] using
      (le_of_eq W.ι.preimage_opensRange.symm : ⊤ ≤ W.ι ⁻¹ᵁ W.ι.opensRange)) ≫
    X.restrictFunctorΓ.hom.app (op W)

end ChartLift

variable (p : X ⟶ Spec (CommRingCat.of R'))
variable (I : Type u) [AddCommGroup I] [Module R' I]

local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

/-- The relative derivations on one affine open.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) -/
abbrev derivationsAt (U : X.Opens) :=
  letI := sectionAlg p U
  Derivation R' Γ(X, U) (Γ(X, U) ⊗[R'] I)

/-- Restriction on the tensor coefficient of a relative derivation.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) -/
def restrictIdealCoefficient {U V : X.Opens} (e : V ≤ U) :
    letI := sectionAlg p U
    letI := sectionAlg p V
    Γ(X, U) ⊗[R'] I →ₗ[R'] Γ(X, V) ⊗[R'] I :=
  letI := sectionAlg p U
  letI := sectionAlg p V
  TensorProduct.map (sectionRes p e).toLinearMap LinearMap.id

/-- Relative derivations into the ideal coefficient module, compatible on the affine
basis below an open. On an affine open the coefficient module is its ring of sections
tensored with the base ideal.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) -/
def derivationsOn (U : X.Opens) :
    Submodule R' (∀ W : {W : X.Opens // W ≤ U ∧ IsAffineOpen W}, derivationsAt p I W.val) where
  carrier := {D | ∀ (V W : {W : X.Opens // W ≤ U ∧ IsAffineOpen W})
    (e : V.val ≤ W.val) (x : Γ(X, W.val)),
    restrictIdealCoefficient p I e (D W x) = D V (sectionRes p e x)}
  zero_mem' := by
    intros
    simp
  add_mem' := by
    intro D E hD hE V W e x
    change restrictIdealCoefficient p I e (D W x + E W x) =
      D V (sectionRes p e x) + E V (sectionRes p e x)
    rw [map_add, hD V W e x, hE V W e x]
  smul_mem' := by
    intro a D hD V W e x
    change restrictIdealCoefficient p I e (a • D W x) = a • D V (sectionRes p e x)
    rw [map_smul, hD V W e x]

/-- Restriction of compatible derivations to a smaller open.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def restrictDerivations {U V : X.Opens} (e : V ≤ U) :
    derivationsOn p I U →ₗ[R'] derivationsOn p I V where
  toFun D := ⟨fun W => D.val ⟨W.val, W.property.1.trans e, W.property.2⟩,
    fun V W h x => D.property
      ⟨V.val, V.property.1.trans e, V.property.2⟩
      ⟨W.val, W.property.1.trans e, W.property.2⟩ h x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The module-valued presheaf of relative derivations used in the deformation complex.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def derivationPresheaf : X.Opensᵒᵖ ⥤ ModuleCat.{u} R' where
  obj U := ModuleCat.of R' (derivationsOn p I U.unop)
  map e := ModuleCat.ofHom (restrictDerivations p I (leOfHom e.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

variable (K : X.OrderedAffineCover)

/-- The Čech complex of relative derivations. Using all index tuples permits pullback
along an arbitrary refinement map, including repeated indices.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
abbrev derivationCech := (cechComplexFunctor K.U).obj (derivationPresheaf p I)

/-- An explicit refinement of ordered affine covers, with arbitrary index map.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure Refinement (L K : X.OrderedAffineCover) where
  index : L.ι → K.ι
  le_open : ∀ i, L.U i ≤ K.U (index i)

/-- Restriction on the intersection indexed by a tuple in a refined cover.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def Refinement.tupleRestriction {L K : X.OrderedAffineCover} (r : Refinement L K)
    {n : ℕ} (s : Fin n → L.ι) :
    Stacks.CategoryTheory.CechComplex.inter L.U s ⟶
      Stacks.CategoryTheory.CechComplex.inter K.U (r.index ∘ s) :=
  Stacks.CategoryTheory.CechComplex.interLift K.U
    (fun j => Stacks.CategoryTheory.CechComplex.interπ L.U s j ≫ homOfLE (r.le_open (s j)))

/-- The degreewise refinement map, retaining every cochain component.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def Refinement.mapCochains {L K : X.OrderedAffineCover} (r : Refinement L K) (n : ℕ) :
    (derivationCech p I K).X n ⟶ (derivationCech p I L).X n :=
  Stacks.CategoryTheory.CechComplex.lift L.U (derivationPresheaf p I) fun s =>
    Stacks.CategoryTheory.CechComplex.π K.U (derivationPresheaf p I) n (r.index ∘ s) ≫
      (derivationPresheaf p I).map (r.tupleRestriction s).op

variable {π : R' →+* R} {U : X.Opens}

/-- Multiplication by base ideal elements identifies the tensor coefficient with the
kernel of reduction on an affine lifted open. The tensor map is specified on lifted
sections, which span the tensor factor by surjectivity.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) and §2, Unit 2. -/
structure IdealSections (C : ChartLift f π U) {W : X.Opens} (h : W ≤ U) where
  surj : Function.Surjective (C.reduce h).hom
  coeff :
    letI := sectionAlg (f ≫ σ[π]) W
    letI := sectionAlg C.lift.g (C.liftOpen ⟨W, h⟩)
    Γ(X, W) ⊗[R'] RingHom.ker π →ₗ[R'] Γ(C.lift.Y, C.liftOpen ⟨W, h⟩)
  coeff_tmul :
    letI := sectionAlg (f ≫ σ[π]) W
    letI := sectionAlg C.lift.g (C.liftOpen ⟨W, h⟩)
    ∀ x a, coeff ((C.reduce h).hom x ⊗ₜ[R'] a) = x * algebraMap R' _ a.val
  injective : Function.Injective coeff
  range_eq_ker : Set.range coeff = (RingHom.ker (C.reduce h).hom : Set _)

/-- The local smooth chart lifts over a fixed cover and their ideal coefficients on
affine subopens.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure LiftAtlas (π : R' →+* R) (f : X ⟶ Spec (CommRingCat.of R))
    (K : X.OrderedAffineCover) where
  chart : ∀ i, ChartLift f π (K.U i)
  idealSections : ∀ i W (h : W ≤ K.U i), IsAffineOpen W → IdealSections (chart i) h

namespace LiftAtlas

variable {K : X.OrderedAffineCover} (A : LiftAtlas π f K)

/-- The ring of a subopen on the indicated lifted chart.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
abbrev ring (i : K.ι) {W : X.Opens} (h : W ≤ K.U i) :=
  Γ((A.chart i).lift.Y, (A.chart i).liftOpen ⟨W, h⟩)

/-- Restriction within the same lifted chart.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def res (i : K.ι) {V W : X.Opens} (e : V ≤ W) (h : W ≤ K.U i) :
    A.ring i h ⟶ A.ring i (e.trans h) :=
  (A.chart i).lift.Y.presheaf.map (homOfLE ((A.chart i).liftOpen.monotone e)).op

/-- Pairwise overlap identifications over the larger base, reducing to the identity
on each common open. The section isomorphisms retain their open restriction maps.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure Transitions where
  app : ∀ i j W (hi : W ≤ K.U i) (hj : W ≤ K.U j), A.ring j hj ≅ A.ring i hi
  overBase : ∀ i j W hi hj,
    (A.chart j).lift.g.appLE ⊤ ((A.chart j).liftOpen ⟨W, hj⟩) le_top ≫ (app i j W hi hj).hom =
      (A.chart i).lift.g.appLE ⊤ ((A.chart i).liftOpen ⟨W, hi⟩) le_top
  reduce : ∀ i j W hi hj,
    (app i j W hi hj).hom ≫ (A.chart i).reduce hi = (A.chart j).reduce hj
  restrict : ∀ i j V W (e : V ≤ W) hi hj,
    (app i j W hi hj).hom ≫ A.res i e hi =
      A.res j e hj ≫ (app i j V (e.trans hi) (e.trans hj)).hom

variable {A}

/-- The descent equation for all triple intersections, including repeated indices.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def Transitions.IsCocycle (e : A.Transitions) : Prop :=
  ∀ i j k W hi hj hk,
    (e.app j k W hj hk).hom ≫ (e.app i j W hi hj).hom = (e.app i k W hi hk).hom

/-- The degree-two representative records the composite minus the direct transition
on each affine subopen of each triple intersection.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) -/
def Transitions.RepresentsDefect (e : A.Transitions)
    (z : (derivationCech (f ≫ σ[π]) (RingHom.ker π) K).cycles 2) : Prop :=
  ∀ (s : Fin 3 → K.ι) (W : X.Opens)
    (h : W ≤ Stacks.CategoryTheory.CechComplex.inter K.U s) (hW : IsAffineOpen W)
    (hi : W ≤ K.U (s 0)) (hj : W ≤ K.U (s 1)) (hk : W ≤ K.U (s 2))
    (x : A.ring (s 2) hk),
    let D := (Stacks.CategoryTheory.CechComplex.π K.U
      (derivationPresheaf (f ≫ σ[π]) (RingHom.ker π)) 2 s).hom
      (((derivationCech (f ≫ σ[π]) (RingHom.ker π) K).iCycles 2).hom z)
    (e.app (s 0) (s 1) W hi hj).hom ((e.app (s 1) (s 2) W hj hk).hom x) -
      (e.app (s 0) (s 2) W hi hk).hom x =
        (A.idealSections (s 0) W hi hW).coeff (D.val ⟨W, h, hW⟩ (((A.chart (s 2)).reduce hk).hom x))

/-- A degree-one representative gives the signed changes of the overlap maps, by
adding its derivation to the original transition.
Source: G34 v1.5 §2.1 (moduli setting, checked against source) -/
def Transitions.ChangesBy (e e' : A.Transitions)
    (z : (derivationCech (f ≫ σ[π]) (RingHom.ker π) K).cycles 1) : Prop :=
  ∀ (s : Fin 2 → K.ι) (W : X.Opens)
    (h : W ≤ Stacks.CategoryTheory.CechComplex.inter K.U s) (hW : IsAffineOpen W)
    (hi : W ≤ K.U (s 0)) (hj : W ≤ K.U (s 1))
    (x : A.ring (s 1) hj),
    let D := (Stacks.CategoryTheory.CechComplex.π K.U
      (derivationPresheaf (f ≫ σ[π]) (RingHom.ker π)) 1 s).hom
      (((derivationCech (f ≫ σ[π]) (RingHom.ker π) K).iCycles 1).hom z)
    (e'.app (s 0) (s 1) W hi hj).hom x - (e.app (s 0) (s 1) W hi hj).hom x =
      (A.idealSections (s 0) W hi hW).coeff (D.val ⟨W, h, hW⟩ (((A.chart (s 1)).reduce hj).hom x))

/-- The given chart lifts embed into a marked global lift with the stated changes of
coordinates on each overlap.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def Transitions.Realizes (e : A.Transitions) (L : MarkedSmoothLift f π) : Prop :=
  ∃ (j : ∀ i, (A.chart i).lift.Y ⟶ L.Y) (hj : ∀ i, IsOpenImmersion (j i)),
    (∀ i, j i ≫ L.g = (A.chart i).lift.g) ∧
    (∀ i, (A.chart i).lift.reduction ≫ j i = (K.U i).ι ≫ L.reduction) ∧
    ∀ i k W hi hk,
      letI : IsOpenImmersion (j i) := hj i
      letI : IsOpenImmersion (j k) := hj k
      ∃ h : (j i) ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩ =
          (j k) ''ᵁ (A.chart k).liftOpen ⟨W, hk⟩,
        (j k).appLE ((j i) ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩)
            ((A.chart k).liftOpen ⟨W, hk⟩) (by rw [h, (j k).preimage_image_eq]) ≫
            (e.app i k W hi hk).hom =
          (j i).appLE ((j i) ''ᵁ (A.chart i).liftOpen ⟨W, hi⟩)
            ((A.chart i).liftOpen ⟨W, hi⟩) (by rw [(j i).preimage_image_eq])

end LiftAtlas

end HodgeLean.Foundations.Library.Families.AbelianDeformGluing

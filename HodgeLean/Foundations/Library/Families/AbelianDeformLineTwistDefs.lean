module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformLineDefs
public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! The common chart coordinates for comparing line obstructions under a scheme twist. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open Scheme.Modules.GlueOfCocycle (rO)
open Stacks.CategoryTheory.CechComplex (inter inter_eq_iInf interπ)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformLineTwist

open AbelianDeformGluing (LiftAtlas MarkedSmoothLift derivationCech derivationPresheaf)
open AbelianDeformLine (idealCech idealPresheaf)

universe u

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
  {A : LiftAtlas π f K} {L L' : MarkedSmoothLift f π}

/-- The charts of a marked lift on the chosen common refinement. The opens of each
lifted chart used on intersections are specified by the chart map into the lift.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
structure LiftCover (A : LiftAtlas π f K) (L : MarkedSmoothLift f π) where
  U : K.ι → L.Y.Opens
  affine : ∀ i, IsAffineOpen (U i)
  covers : ⨆ i, U i = ⊤
  preimage : ∀ i, L.reduction ⁻¹ᵁ U i = K.U i
  chart : ∀ i, (A.chart i).lift.Y ⟶ L.Y
  openChart : ∀ i, IsOpenImmersion (chart i)
  range_eq (i : K.ι) : letI := openChart i; (chart i).opensRange = U i
  overBase : ∀ i, chart i ≫ L.g = (A.chart i).lift.g
  reduce : ∀ i, (A.chart i).lift.reduction ≫ chart i = (K.U i).ι ≫ L.reduction
  inter_preimage {n : ℕ} (s : Fin n → K.ι) (a : Fin n) :
    (A.chart (s a)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s a)⟩ =
      (chart (s a)) ⁻¹ᵁ inter U s

/-- The ordered cover on the lift uses the same indices as the common refinement.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def LiftCover.cover (B : LiftCover A L) : L.Y.OrderedAffineCover where
  ι := K.ι
  U := B.U
  isAffineOpen := B.affine
  iSup_eq_top := B.covers

/-- Pull back sections on a lifted intersection to one of the fixed chart lifts.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def LiftCover.sections (B : LiftCover A L) {n : ℕ} (s : Fin n → K.ι) (a : Fin n) :
    Γ(L.Y, inter B.U s) ⟶ A.ring (s a) (leOfHom (interπ K.U s a)) :=
  (B.chart (s a)).appLE _ _ (B.inter_preimage s a).le

/-- The actual maps into a lift restrict to the designated change of coordinates.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def LiftCover.Realizes (B : LiftCover A L) (e : A.Transitions) : Prop :=
  ∀ {n : ℕ} (s : Fin n → K.ι) (a b : Fin n),
    B.sections s b ≫
        (e.app (s a) (s b) (inter K.U s) (leOfHom (interπ K.U s a)) (leOfHom (interπ K.U s b))).hom =
      B.sections s a

/-- The prescribed transition functions presented on the reduction of the lifted cover.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def LiftCover.lineCocycle (B : LiftCover A L) (g : Scheme.Modules.UnitCocycle K.U) :
    Scheme.Modules.UnitCocycle (fun a => L.reduction ⁻¹ᵁ B.cover.U a) :=
  (congrArg (fun U : K.ι → X.Opens => Scheme.Modules.UnitCocycle U) (funext B.preimage)).mpr g

/-- A comparison of ideal cochains preserves the coefficients in the fixed chart
of the first index on each intersection.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def LiftCover.PreservesIdealSections (B : LiftCover A L) (B' : LiftCover A L')
    (F : idealCech L.reduction B.cover ⟶ idealCech L'.reduction B'.cover) : Prop :=
  ∀ (n : ℕ) (s : Fin (n + 1) → K.ι) (v : (idealCech L.reduction B.cover).X n),
    (B'.sections s 0).hom
        ((Stacks.CategoryTheory.CechComplex.π B'.U (idealPresheaf L'.reduction) n s).hom
          ((F.f n).hom v)).val =
      (B.sections s 0).hom
        ((Stacks.CategoryTheory.CechComplex.π B.U (idealPresheaf L.reduction) n s).hom v).val

/-- The cycle is represented on each triple intersection by the logarithmic
derivative of the second transition unit under the change of the first chart map.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
def LiftCover.RepresentsLogDerivative (B : LiftCover A L)
    (hAff : ∀ s : Fin 3 → K.ι, IsAffineOpen (inter K.U s))
    (g : Scheme.Modules.UnitCocycle K.U)
    (z : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1)
    (δ : (idealCech L.reduction B.cover).cycles 2) : Prop :=
  ∀ s : Fin 3 → K.ι,
    let t : Fin 2 → K.ι := fun a => s a.castSucc
    let W := inter K.U s
    let h : W ≤ inter K.U t := by
      rw [inter_eq_iInf]
      exact le_iInf fun a => leOfHom (interπ K.U s a.castSucc)
    let g₁₂ := rO (le_inf (leOfHom (interπ K.U s 1)) (leOfHom (interπ K.U s 2))) (g.u (s 1) (s 2))
    let p := f ≫ Spec.map (CommRingCat.ofHom π)
    let C := derivationCech p (RingHom.ker π) K
    let D := (Stacks.CategoryTheory.CechComplex.π K.U (derivationPresheaf p (RingHom.ker π)) 1 t).hom
      ((C.iCycles 1).hom z)
    let c := (Stacks.CategoryTheory.CechComplex.π B.U (idealPresheaf L.reduction) 2 s).hom
      (((idealCech L.reduction B.cover).iCycles 2).hom δ)
    letI := Scheme.TwoAffineOpenCover.algebraOfHom p W
    (B.sections s 0).hom c.val =
      (A.idealSections (s 0) W (leOfHom (interπ K.U s 0)) (hAff s)).coeff
        (Ring.inverse g₁₂ • D.val ⟨W, h, hAff s⟩ g₁₂)

#print axioms LiftCover.sections
#print axioms LiftCover.lineCocycle
#print axioms LiftCover.Realizes
#print axioms LiftCover.PreservesIdealSections
#print axioms LiftCover.RepresentsLogDerivative

end HodgeLean.Foundations.Library.Families.AbelianDeformLineTwist

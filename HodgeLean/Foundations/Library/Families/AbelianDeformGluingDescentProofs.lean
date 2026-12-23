module

import HodgeLean.Foundations.Library.Families.AbelianDeformGluingDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformAffine
import all HodgeLean.Foundations.Library.Families.AbelianDeformAtlas
import HodgeLean.Foundations.Library.Families.AbelianDeformChartReduce
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-! Local overlap calculations and effective descent for smooth lifts. -/

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGluing.Support

universe u

section SquareZeroSections

variable {T B S : Type u} [CommRing T] [CommRing B] [CommRing S]
variable [Algebra T B] [Algebra T S]
variable {I : Ideal T} (q : B →ₐ[T] S) (hq : Function.Surjective q)
variable (c : S ⊗[T] I →ₗ[T] B)
variable (hc : ∀ (x : B) (a : I), c (q x ⊗ₜ[T] a) = x * algebraMap T B a.val)

private theorem coefficient_smul (surj : Function.Surjective q)
    (tmul : ∀ (x : B) (a : I), c (q x ⊗ₜ[T] a) = x * algebraMap T B a.val)
    (x : B) (v : S ⊗[T] I) :
    c (q x • v) = x * c v := by
  induction v using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | tmul y a =>
    obtain ⟨y, rfl⟩ := surj y
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← map_mul, tmul, tmul, mul_assoc]
  | add v w hv hw => rw [smul_add, map_add, hv, hw, map_add, mul_add]

private theorem coefficient_mul (surj : Function.Surjective q)
    (tmul : ∀ (x : B) (a : I), c (q x ⊗ₜ[T] a) = x * algebraMap T B a.val)
    (hI : I * I = ⊥) (v w : S ⊗[T] I) : c v * c w = 0 := by
  induction v using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul]
  | add v v' hv hv' => rw [map_add, add_mul, hv, hv', add_zero]
  | tmul x a =>
    obtain ⟨x, rfl⟩ := surj x
    rw [tmul]
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero]
    | add w w' hw hw' => rw [map_add, mul_add, hw, hw', add_zero]
    | tmul y b =>
      obtain ⟨y, rfl⟩ := surj y
      have hab : a.val * b.val = 0 := Ideal.mem_bot.mp (hI ▸ Ideal.mul_mem_mul a.property b.property)
      rw [tmul]
      calc
        _ = (x * y) * (algebraMap T B a.val * algebraMap T B b.val) := mul_mul_mul_comm ..
        _ = 0 := by rw [← map_mul, hab, map_zero, mul_zero]

private theorem coefficient_reduce
    (hrange : Set.range c = (RingHom.ker (q : B →+* S) : Set B)) (v : S ⊗[T] I) :
    q (c v) = 0 :=
  RingHom.mem_ker.mp (show c v ∈ (RingHom.ker (q : B →+* S) : Set B) from
    hrange ▸ Set.mem_range_self v)

private def translationHom (D : Derivation T S (S ⊗[T] I)) (hI : I * I = ⊥) : B →ₐ[T] B where
  toFun x := x + c (D (q x))
  map_one' := by rw [map_one, D.map_one_eq_zero, map_zero, add_zero]
  map_zero' := by rw [map_zero, map_zero, map_zero, add_zero]
  map_add' x y := by
    rw [map_add q, map_add D, map_add c]
    exact add_add_add_comm ..
  map_mul' x y := by
    rw [map_mul q, D.leibniz, map_add, coefficient_smul q c hq hc,
      coefficient_smul q c hq hc, add_mul, mul_add, mul_add, coefficient_mul q c hq hc hI, add_zero]
    ring
  commutes' r := by rw [q.commutes, D.map_algebraMap, map_zero, add_zero]

private def translation (D : Derivation T S (S ⊗[T] I)) (hI : I * I = ⊥)
    (hrange : Set.range c = (RingHom.ker (q : B →+* S) : Set B)) : B ≃ₐ[T] B :=
  let m := translationHom q hq c hc D hI
  let n := translationHom q hq c hc (-D) hI
  { m with
    invFun := n
    left_inv := fun x => by
      have h : q (x + c (D (q x))) = q x := by
        rw [map_add, coefficient_reduce q c hrange, add_zero]
      change x + c (D (q x)) + c ((-D) (q (x + c (D (q x))))) = x
      rw [h, Derivation.coe_neg, Pi.neg_apply, map_neg, add_neg_cancel_right]
    right_inv := fun x => by
      have h : q (x + c ((-D) (q x))) = q x := by
        rw [map_add, coefficient_reduce q c hrange, add_zero]
      change x + c ((-D) (q x)) + c (D (q (x + c ((-D) (q x))))) = x
      rw [h, Derivation.coe_neg, Pi.neg_apply, map_neg, neg_add_cancel_right] }

#print axioms coefficient_smul
#print axioms coefficient_mul
#print axioms coefficient_reduce
#print axioms translationHom
#print axioms translation

end SquareZeroSections

section CechValues

open Stacks.CategoryTheory.CechComplex

variable {R' R : Type u} [CommRing R'] [CommRing R]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
variable {π₀ : R' →+* R} {K : X.OrderedAffineCover}

local notation "p" => (f ≫ Spec.map (CommRingCat.ofHom π₀))
local notation "C" => derivationCech p (RingHom.ker π₀) K
local notation "P" => derivationPresheaf p (RingHom.ker π₀)

private def affineComponent {U W : X.Opens} (h : W ≤ U) (hW : IsAffineOpen W) :
    derivationsOn p (RingHom.ker π₀) U →ₗ[R'] derivationsAt p (RingHom.ker π₀) W where
  toFun d := d.val ⟨W, h, hW⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def cechComponent {n : ℕ} (s : Fin (n + 1) → K.ι)
    {W : X.Opens} (h : W ≤ inter K.U s) (hW : IsAffineOpen W) :
    (C).X n →ₗ[R'] derivationsAt p (RingHom.ker π₀) W :=
  (affineComponent h hW).comp (π K.U P n s).hom

private theorem cechComponent_d {n : ℕ} (s : Fin (n + 2) → K.ι)
    {W : X.Opens} (h : W ≤ inter K.U s) (hW : IsAffineOpen W) (b : (C).X n) :
    cechComponent s h hW (((C).d n (n + 1)).hom b) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        cechComponent (s ∘ i.succAbove)
          (h.trans (leOfHom (interMap K.U s i.succAbove))) hW b := by
  change affineComponent h hW (((C).d n (n + 1) ≫ π K.U P (n + 1) s).hom b) = _
  rw [d_comp_π, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine (map_sum (affineComponent (f := f) (π₀ := π₀) h hW) _ _).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  exact map_zsmul (affineComponent (f := f) (π₀ := π₀) h hW) _ _

private theorem cechComponent_congr {n : ℕ} {s t : Fin (n + 1) → K.ι} (e : s = t)
    {W : X.Opens} (h : W ≤ inter K.U s) (ht : W ≤ inter K.U t) (hW : IsAffineOpen W)
    (b : (C).X n) : cechComponent s h hW b = cechComponent t ht hW b := by
  subst t
  rfl

theorem cechComponent_d_one (s : Fin 3 → K.ι)
    {W : X.Opens} (h : W ≤ inter K.U s) (hW : IsAffineOpen W) (b : (C).X 1)
    (h0 : W ≤ K.U (s 0)) (h1 : W ≤ K.U (s 1)) (h2 : W ≤ K.U (s 2)) :
    cechComponent s h hW (((C).d 1 2).hom b) =
      cechComponent (![s 1, s 2] : Fin 2 → K.ι) (by rw [inter_eq_inf]; exact le_inf h1 h2) hW b -
      cechComponent (![s 0, s 2] : Fin 2 → K.ι) (by rw [inter_eq_inf]; exact le_inf h0 h2) hW b +
      cechComponent (![s 0, s 1] : Fin 2 → K.ι) (by rw [inter_eq_inf]; exact le_inf h0 h1) hW b := by
  have h12 : s ∘ (0 : Fin 3).succAbove = ![s 1, s 2] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h02 : s ∘ (1 : Fin 3).succAbove = ![s 0, s 2] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h01 : s ∘ (2 : Fin 3).succAbove = ![s 0, s 1] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [cechComponent_d, Fin.sum_univ_three]
  simp only [cechComponent_congr h12 _ (by rw [inter_eq_inf]; exact le_inf h1 h2) hW b,
    cechComponent_congr h02 _ (by rw [inter_eq_inf]; exact le_inf h0 h2) hW b,
    cechComponent_congr h01 _ (by rw [inter_eq_inf]; exact le_inf h0 h1) hW b]
  norm_num [← sub_eq_add_neg]

#print axioms affineComponent
#print axioms cechComponent_congr
#print axioms cechComponent
#print axioms cechComponent_d
#print axioms cechComponent_d_one

end CechValues

section CompatibleSections

variable {T S S' B B' : Type u} [CommRing T] [CommRing S] [CommRing S']
  [CommRing B] [CommRing B'] [Algebra T S] [Algebra T S'] [Algebra T B] [Algebra T B']
variable {I : Ideal T} {q : B →+* S} {q' : B' →+* S'} (hq : Function.Surjective q)
variable (c : S ⊗[T] I →ₗ[T] B) (c' : S' ⊗[T] I →ₗ[T] B')
variable (hc : ∀ (x : B) (a : I), c (q x ⊗ₜ[T] a) = x * algebraMap T B a.val)
variable (hc' : ∀ (x : B') (a : I), c' (q' x ⊗ₜ[T] a) = x * algebraMap T B' a.val)

include hq hc hc' in
private theorem map_coefficient (r : B →ₐ[T] B') (s : S →ₐ[T] S')
    (hs : ∀ x, s (q x) = q' (r x)) (v : S ⊗[T] I) :
    r (c v) = c' (TensorProduct.map s.toLinearMap LinearMap.id v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
  | tmul x a =>
    obtain ⟨x, rfl⟩ := hq x
    rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply, hs,
      hc, hc', map_mul, r.commutes]

#print axioms map_coefficient

theorem exists_differenceDerivation {q : B →ₐ[T] S} {q' : B' →ₐ[T] S}
    (hq : Function.Surjective q) (hq' : Function.Surjective q')
    (c : S ⊗[T] I →ₗ[T] B) (c' : S ⊗[T] I →ₗ[T] B')
    (hc : ∀ (x : B) (a : I), c (q x ⊗ₜ[T] a) = x * algebraMap T B a.val)
    (hc' : ∀ (x : B') (a : I), c' (q' x ⊗ₜ[T] a) = x * algebraMap T B' a.val)
    (hr : Set.range c = (RingHom.ker (q : B →+* S) : Set B))
    (hr' : Set.range c' = (RingHom.ker (q' : B' →+* S) : Set B'))
    (hinj : Function.Injective c') (a b : B →ₐ[T] B')
    (ha : ∀ x, q' (a x) = q x) (hb : ∀ x, q' (b x) = q x) :
    ∃ D : Derivation T S (S ⊗[T] I), ∀ x, c' (D (q x)) = a x - b x := by
  have hcoeff (m : B →ₐ[T] B') (hm : ∀ x, q' (m x) = q x) (v : S ⊗[T] I) :
      m (c v) = c' v := by
    have h := map_coefficient (q := q.toRingHom) (q' := q'.toRingHom) hq c c' hc hc'
      m (AlgHom.id T S) (fun x => (hm x).symm) v
    change m (c v) = c' (TensorProduct.map (LinearMap.id : S →ₗ[T] S) LinearMap.id v) at h
    simpa only [TensorProduct.map_id, LinearMap.id_apply] using h
  have hfiber {x y : B} (h : q x = q y) : a x - b x = a y - b y := by
    have hz : x - y ∈ (RingHom.ker (q : B →+* S) : Set B) := by
      apply RingHom.mem_ker.mpr
      change q (x - y) = 0
      rw [map_sub, h, sub_self]
    rw [← hr] at hz
    obtain ⟨v, hv⟩ := hz
    have he : a (x - y) = b (x - y) := by
      rw [← hv, hcoeff a ha, hcoeff b hb]
    rw [map_sub, map_sub] at he
    linear_combination he
  choose lift hlift using fun s => hq s
  have hval (s : S) : ∃ v, c' v = a (lift s) - b (lift s) := by
    change a (lift s) - b (lift s) ∈ Set.range c'
    rw [hr']
    apply RingHom.mem_ker.mpr
    change q' (a (lift s) - b (lift s)) = 0
    rw [map_sub, ha, hb, sub_self]
  choose d hd using hval
  have happ (x : B) : c' (d (q x)) = a x - b x :=
    (hd (q x)).trans (hfiber (hlift (q x)))
  let L : S →ₗ[T] S ⊗[T] I :=
    { toFun := d
      map_add' := by
        intro s t
        obtain ⟨x, rfl⟩ := hq s
        obtain ⟨y, rfl⟩ := hq t
        apply hinj
        rw [map_add c', ← map_add q, happ, happ, happ, map_add, map_add]
        ring
      map_smul' := by
        intro r s
        obtain ⟨x, rfl⟩ := hq s
        apply hinj
        change c' (d (r • q x)) = c' (r • d (q x))
        have hq_smul : q (r • x) = r • q x := map_smul q.toLinearMap r x
        have ha_smul : a (r • x) = r • a x := map_smul a.toLinearMap r x
        have hb_smul : b (r • x) = r • b x := map_smul b.toLinearMap r x
        rw [map_smul c', ← hq_smul, happ, happ, ha_smul, hb_smul, smul_sub] }
  have hsmul (m : B →ₐ[T] B') (hm : ∀ x, q' (m x) = q x) (x : B) (v : S ⊗[T] I) :
      c' (q x • v) = m x * c' v :=
    hm x ▸ coefficient_smul q' c' hq' hc' (m x) v
  refine ⟨Derivation.mk' L ?_, happ⟩
  intro s t
  obtain ⟨x, rfl⟩ := hq s
  obtain ⟨y, rfl⟩ := hq t
  apply hinj
  change c' (d (q x * q y)) = c' (q x • d (q y) + q y • d (q x))
  rw [map_add c', ← map_mul q, happ, hsmul a ha x, hsmul b hb y, happ, happ, map_mul, map_mul]
  ring

#print axioms exists_differenceDerivation

end CompatibleSections

section AffineOverlaps

open AbelianDeformAtlas

variable {R' R : Type u} [CommRing R'] [CommRing R]
variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
variable {π : R' →+* R} {K : X.OrderedAffineCover}
variable {A : LiftAtlas π f K}

local notation "σ" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom

private abbrev liftedOpen (i : K.ι) {W : X.Opens} (hi : W ≤ K.U i) :=
  (A.chart i).liftOpen ⟨W, hi⟩

noncomputable def reductionAlgHom {i : K.ι} {W : X.Opens} (hi : W ≤ K.U i)
    (hV : IsAffineOpen (liftedOpen (A := A) i hi)) :
    letI := sectionAlg (A.chart i).lift.g (liftedOpen (A := A) i hi)
    letI := sectionAlg (f ≫ σ) W
    A.ring i hi →ₐ[R'] Γ(X, W) :=
  letI := sectionAlg (A.chart i).lift.g (liftedOpen (A := A) i hi)
  letI := sectionAlg (f ≫ σ) W
  { __ := ((A.chart i).reduce hi).hom
    commutes' := reduction_commutes (A.chart i) hi hV }

def overlapAlgEquiv (e : A.Transitions) {i j : K.ι} {W : X.Opens}
    (hi : W ≤ K.U i) (hj : W ≤ K.U j) :
    letI := sectionAlg (A.chart i).lift.g (liftedOpen (A := A) i hi)
    letI := sectionAlg (A.chart j).lift.g (liftedOpen (A := A) j hj)
    A.ring j hj ≃ₐ[R'] A.ring i hi :=
  letI := sectionAlg (A.chart i).lift.g (liftedOpen (A := A) i hi)
  letI := sectionAlg (A.chart j).lift.g (liftedOpen (A := A) j hj)
  { __ := (e.app i j W hi hj).commRingCatIsoToRingEquiv
    commutes' := fun r => congrArg
      (fun m => m.hom ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom r))
      (e.overBase i j W hi hj) }

theorem transition_app_reduce (e : A.Transitions) {i j : K.ι} {W : X.Opens}
    (hi : W ≤ K.U i) (hj : W ≤ K.U j) (x : A.ring j hj) :
    ((A.chart i).reduce hi).hom ((e.app i j W hi hj).hom x) =
      ((A.chart j).reduce hj).hom x :=
  congrArg (fun m : A.ring j hj ⟶ Γ(X, W) => m.hom x) (e.reduce i j W hi hj)

noncomputable def adjustedSectionIso (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (e : A.Transitions)
    {i j : K.ι} {W : X.Opens} (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hW : IsAffineOpen W)
    (D : derivationsAt (f ≫ σ) (RingHom.ker π) W) : A.ring j hj ≅ A.ring i hi :=
  letI := sectionAlg (A.chart i).lift.g (liftedOpen (A := A) i hi)
  letI := sectionAlg (A.chart j).lift.g (liftedOpen (A := A) j hj)
  letI := sectionAlg (f ≫ σ) W
  let M := A.idealSections i W hi hW
  let q := reductionAlgHom (A := A) hi (isAffineOpen_liftOpen_of_squareZero (A.chart i) hi hπ hI hW)
  let E := translation q M.surj M.coeff M.coeff_tmul D hI M.range_eq_ker
  ((overlapAlgEquiv e hi hj).trans E).toRingEquiv.toCommRingCatIso

theorem adjustedSectionIso_hom (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (e : A.Transitions)
    {i j : K.ι} {W : X.Opens} (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hW : IsAffineOpen W)
    (D : derivationsAt (f ≫ σ) (RingHom.ker π) W) (x : A.ring j hj) :
    (adjustedSectionIso hπ hI e hi hj hW D).hom x =
      (e.app i j W hi hj).hom x +
        (A.idealSections i W hi hW).coeff (D (((A.chart j).reduce hj).hom x)) := by
  have hx := transition_app_reduce e hi hj x
  change (e.app i j W hi hj).hom x + (A.idealSections i W hi hW).coeff
    (D (((A.chart i).reduce hi).hom ((e.app i j W hi hj).hom x))) = _
  rw [hx]

private theorem adjustedSectionIso_reduce (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (e : A.Transitions)
    {i j : K.ι} {W : X.Opens} (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hW : IsAffineOpen W)
    (D : derivationsAt (f ≫ σ) (RingHom.ker π) W) :
    (adjustedSectionIso hπ hI e hi hj hW D).hom ≫ (A.chart i).reduce hi = (A.chart j).reduce hj := by
  apply CommRingCat.Hom.ext
  apply RingHom.ext
  intro x
  have hx := congrArg (fun m : A.ring j hj ⟶ Γ(X, W) => m.hom x) (e.reduce i j W hi hj)
  change ((A.chart i).reduce hi).hom ((adjustedSectionIso hπ hI e hi hj hW D).hom x) = _
  rw [adjustedSectionIso_hom, map_add]
  have hzero : ((A.chart i).reduce hi).hom
      ((A.idealSections i W hi hW).coeff (D (((A.chart j).reduce hj).hom x))) = 0 := by
    let M := A.idealSections i W hi hW
    let v := D (((A.chart j).reduce hj).hom x)
    have hmem : M.coeff v ∈ (RingHom.ker ((A.chart i).reduce hi).hom : Set (A.ring i hi)) :=
      (congrArg (fun s : Set (A.ring i hi) => M.coeff v ∈ s) M.range_eq_ker).mp
        (Set.mem_range_self v)
    exact RingHom.mem_ker.mp hmem
  rw [hzero, add_zero]
  exact hx

private theorem adjustedSectionIso_overBase (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (e : A.Transitions)
    {i j : K.ι} {W : X.Opens} (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hW : IsAffineOpen W)
    (D : derivationsAt (f ≫ σ) (RingHom.ker π) W) :
    (A.chart j).lift.g.appLE ⊤ (liftedOpen (A := A) j hj) le_top ≫
      (adjustedSectionIso hπ hI e hi hj hW D).hom =
      (A.chart i).lift.g.appLE ⊤ (liftedOpen (A := A) i hi) le_top := by
  letI := sectionAlg (A.chart i).lift.g (liftedOpen (A := A) i hi)
  letI := sectionAlg (A.chart j).lift.g (liftedOpen (A := A) j hj)
  letI := sectionAlg (f ≫ σ) W
  let M := A.idealSections i W hi hW
  let q := reductionAlgHom (A := A) hi (isAffineOpen_liftOpen_of_squareZero (A.chart i) hi hπ hI hW)
  let E := (overlapAlgEquiv e hi hj).trans (translation q M.surj M.coeff M.coeff_tmul D hI M.range_eq_ker)
  rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of R')).inv, ← Category.assoc]
  apply CommRingCat.Hom.ext
  exact RingHom.ext E.commutes


theorem chartReduce_res {i : K.ι} {V W : X.Opens} (l : V ≤ W) (hi : W ≤ K.U i) :
    A.res i l hi ≫ (A.chart i).reduce (l.trans hi) =
      (A.chart i).reduce hi ≫ X.presheaf.map (homOfLE l).op := by
  let C := A.chart i
  let Z := liftedOpen (A := A) i hi
  let Z' := liftedOpen (A := A) i (l.trans hi)
  let m : C.liftOpen ⟨V, l.trans hi⟩ ≤ C.liftOpen ⟨W, hi⟩ := C.liftOpen.monotone l
  let inc := C.lift.Y.homOfLE m
  rw [← cancel_epi Z.topIso.hom]
  calc
    _ = inc.appTop ≫ Z'.topIso.hom ≫ C.reduce (l.trans hi) := by
      rw [← Category.assoc, LiftAtlas.res, topIso_restrict, Category.assoc]
    _ = (C.reduceOpen (l.trans hi) ≫ inc).appTop ≫ V.topIso.hom := by
      rw [← ChartLift.reduceOpen_appTop, Scheme.Hom.comp_appTop_assoc]
    _ = (C.reduceOpen hi).appTop ≫ W.topIso.hom ≫
        X.presheaf.map (homOfLE l).op := by
      rw [subopenReduction_homOfLE, Scheme.Hom.comp_appTop_assoc, topIso_restrict]
    _ = _ := by rw [← Category.assoc, ChartLift.reduceOpen_appTop, Category.assoc]

theorem res_idealCoefficient {i : K.ι} {V W : X.Opens} (l : V ≤ W) (hi : W ≤ K.U i)
    (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (v : letI := sectionAlg (f ≫ σ) W; Γ(X, W) ⊗[R'] RingHom.ker π) :
    (A.res i l hi).hom ((A.idealSections i W hi hW).coeff v) =
      (A.idealSections i V (l.trans hi) hV).coeff (restrictIdealCoefficient (f ≫ σ) (RingHom.ker π) l v) := by
  let C := A.chart i
  letI := sectionAlg (f ≫ σ) W
  letI := sectionAlg (f ≫ σ) V
  letI := sectionAlg C.lift.g (liftedOpen (A := A) i hi)
  letI := sectionAlg C.lift.g (liftedOpen (A := A) i (l.trans hi))
  let M := A.idealSections i W hi hW
  let N := A.idealSections i V (l.trans hi) hV
  exact map_coefficient (q := (C.reduce hi).hom) (q' := (C.reduce (l.trans hi)).hom)
    (hq := M.surj) (c := M.coeff) (c' := N.coeff) (hc := M.coeff_tmul) (hc' := N.coeff_tmul)
    (sectionRes C.lift.g (C.liftOpen.monotone l)) (sectionRes (f ≫ σ) l)
    (fun x => (congrArg (fun m : A.ring i hi ⟶ Γ(X, V) => m.hom x) (chartReduce_res l hi)).symm) v

private theorem adjustedSectionIso_restrict (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (e : A.Transitions)
    {i j : K.ι} {V W : X.Opens} (l : V ≤ W) (hi : W ≤ K.U i) (hj : W ≤ K.U j)
    (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (D : derivationsAt (f ≫ σ) (RingHom.ker π) W)
    (D' : derivationsAt (f ≫ σ) (RingHom.ker π) V)
    (hD : ∀ x, restrictIdealCoefficient (f ≫ σ) (RingHom.ker π) l (D x) =
      D' (sectionRes (f ≫ σ) l x)) :
    (adjustedSectionIso hπ hI e hi hj hW D).hom ≫ A.res i l hi =
      A.res j l hj ≫ (adjustedSectionIso hπ hI e (l.trans hi) (l.trans hj) hV D').hom := by
  apply CommRingCat.Hom.ext
  apply RingHom.ext
  intro x
  have h := congrArg (fun m : A.ring j hj ⟶ A.ring i (l.trans hi) => m.hom x)
    (e.restrict i j V W l hi hj)
  have hr := congrArg (fun m : A.ring j hj ⟶ Γ(X, V) => m.hom x) (chartReduce_res l hj)
  change (A.res i l hi).hom ((e.app i j W hi hj).hom x) =
    (e.app i j V (l.trans hi) (l.trans hj)).hom ((A.res j l hj).hom x) at h
  change ((A.chart j).reduce (l.trans hj)).hom ((A.res j l hj).hom x) =
    sectionRes (f ≫ σ) l (((A.chart j).reduce hj).hom x) at hr
  change (A.res i l hi).hom ((adjustedSectionIso hπ hI e hi hj hW D).hom x) =
    (adjustedSectionIso hπ hI e (l.trans hi) (l.trans hj) hV D').hom ((A.res j l hj).hom x)
  rw [adjustedSectionIso_hom, adjustedSectionIso_hom, map_add, h, res_idealCoefficient l hi hV hW, hD, hr]

#print axioms chartReduce_res
#print axioms res_idealCoefficient
#print axioms adjustedSectionIso_restrict

private theorem app_coefficient (e : A.Transitions) {i j : K.ι} {W : X.Opens}
    (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hW : IsAffineOpen W)
    (v : letI := sectionAlg (f ≫ σ) W; Γ(X, W) ⊗[R'] RingHom.ker π) :
    (e.app i j W hi hj).hom ((A.idealSections j W hj hW).coeff v) =
      (A.idealSections i W hi hW).coeff v := by
  letI := sectionAlg (f ≫ σ) W
  letI := sectionAlg (A.chart i).lift.g (liftedOpen (A := A) i hi)
  letI := sectionAlg (A.chart j).lift.g (liftedOpen (A := A) j hj)
  let M := A.idealSections j W hj hW
  let N := A.idealSections i W hi hW
  have h := map_coefficient (q := ((A.chart j).reduce hj).hom) (q' := ((A.chart i).reduce hi).hom)
    (hq := M.surj) (c := M.coeff) (c' := N.coeff) (hc := M.coeff_tmul) (hc' := N.coeff_tmul)
    (overlapAlgEquiv e hi hj).toAlgHom (AlgHom.id R' Γ(X, W))
    (fun x => (transition_app_reduce e hi hj x).symm) v
  change (e.app i j W hi hj).hom (M.coeff v) =
    N.coeff (TensorProduct.map (LinearMap.id : Γ(X, W) →ₗ[R'] Γ(X, W)) LinearMap.id v) at h
  simpa only [TensorProduct.map_id, LinearMap.id_apply] using h

theorem adjustedSectionIso_defect (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (e : A.Transitions)
    {i j k : K.ι} {W : X.Opens} (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hk : W ≤ K.U k)
    (hW : IsAffineOpen W)
    (Dij Dik Djk : derivationsAt (f ≫ σ) (RingHom.ker π) W) (x : A.ring k hk) :
    let a := adjustedSectionIso hπ hI e hi hj hW Dij
    let b := adjustedSectionIso hπ hI e hj hk hW Djk
    let c := adjustedSectionIso hπ hI e hi hk hW Dik
    a.hom (b.hom x) - c.hom x =
      ((e.app i j W hi hj).hom ((e.app j k W hj hk).hom x) - (e.app i k W hi hk).hom x) +
        (A.idealSections i W hi hW).coeff ((Djk - Dik + Dij) (((A.chart k).reduce hk).hom x)) := by
  intro a b c
  have h := congrArg (fun m : A.ring k hk ⟶ Γ(X, W) => m.hom x)
    (adjustedSectionIso_reduce hπ hI e hj hk hW Djk)
  change ((A.chart j).reduce hj).hom (b.hom x) = ((A.chart k).reduce hk).hom x at h
  have ha := adjustedSectionIso_hom hπ hI e hi hj hW Dij (b.hom x)
  rw [h] at ha
  change a.hom (b.hom x) = _ at ha
  rw [ha]
  dsimp only [b, c]
  rw [adjustedSectionIso_hom, adjustedSectionIso_hom, map_add, app_coefficient e hi hj hW]
  simp only [Derivation.add_apply, Derivation.sub_apply, map_add, map_sub]
  ring

#print axioms app_coefficient
#print axioms adjustedSectionIso_defect

private theorem exists_affineDefect (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (e : A.Transitions)
    {i j k : K.ι} {W : X.Opens} (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hk : W ≤ K.U k)
    (hW : IsAffineOpen W) :
    ∃ D : derivationsAt (f ≫ σ) (RingHom.ker π) W, ∀ x : A.ring k hk,
      (A.idealSections i W hi hW).coeff (D (((A.chart k).reduce hk).hom x)) =
        (e.app i j W hi hj).hom ((e.app j k W hj hk).hom x) - (e.app i k W hi hk).hom x := by
  letI := sectionAlg (f ≫ σ) W
  letI := sectionAlg (A.chart i).lift.g (liftedOpen (A := A) i hi)
  letI := sectionAlg (A.chart j).lift.g (liftedOpen (A := A) j hj)
  letI := sectionAlg (A.chart k).lift.g (liftedOpen (A := A) k hk)
  let qi := reductionAlgHom (A := A) hi
    (isAffineOpen_liftOpen_of_squareZero (A.chart i) hi hπ hI hW)
  let qk := reductionAlgHom (A := A) hk
    (isAffineOpen_liftOpen_of_squareZero (A.chart k) hk hπ hI hW)
  let M := A.idealSections k W hk hW
  let N := A.idealSections i W hi hW
  exact exists_differenceDerivation (q := qk) (q' := qi) M.surj N.surj M.coeff N.coeff
    M.coeff_tmul N.coeff_tmul M.range_eq_ker N.range_eq_ker N.injective
    ((overlapAlgEquiv e hi hj).toAlgHom.comp (overlapAlgEquiv e hj hk).toAlgHom)
    (overlapAlgEquiv e hi hk).toAlgHom
    (fun x => (transition_app_reduce e hi hj ((e.app j k W hj hk).hom x)).trans (transition_app_reduce e hj hk x))
    (transition_app_reduce e hi hk)

#print axioms transition_app_reduce
#print axioms exists_affineDefect

private noncomputable def affineDefect (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (e : A.Transitions)
    {i j k : K.ι} {W : X.Opens} (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hk : W ≤ K.U k)
    (hW : IsAffineOpen W) : derivationsAt (f ≫ σ) (RingHom.ker π) W :=
  (exists_affineDefect hπ hI e hi hj hk hW).choose

private theorem affineDefect_coeff (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (e : A.Transitions)
    {i j k : K.ι} {W : X.Opens} (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hk : W ≤ K.U k)
    (hW : IsAffineOpen W) (x : A.ring k hk) :
    (A.idealSections i W hi hW).coeff
        (affineDefect hπ hI e hi hj hk hW (((A.chart k).reduce hk).hom x)) =
      (e.app i j W hi hj).hom ((e.app j k W hj hk).hom x) - (e.app i k W hi hk).hom x :=
  (exists_affineDefect hπ hI e hi hj hk hW).choose_spec x

theorem transition_app_res (e : A.Transitions) {i j : K.ι} {V W : X.Opens} (l : V ≤ W)
    (hi : W ≤ K.U i) (hj : W ≤ K.U j) (x : A.ring j hj) :
    (A.res i l hi).hom ((e.app i j W hi hj).hom x) =
      (e.app i j V (l.trans hi) (l.trans hj)).hom ((A.res j l hj).hom x) :=
  congrArg (fun m : A.ring j hj ⟶ A.ring i (l.trans hi) => m.hom x)
    (e.restrict i j V W l hi hj)

private theorem affineDefect_restrict (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (e : A.Transitions)
    {i j k : K.ι} {V W : X.Opens} (l : V ≤ W)
    (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hk : W ≤ K.U k)
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (x : Γ(X, W)) :
    restrictIdealCoefficient (f ≫ σ) (RingHom.ker π) l (affineDefect hπ hI e hi hj hk hW x) =
      affineDefect hπ hI e (l.trans hi) (l.trans hj) (l.trans hk) hV (sectionRes (f ≫ σ) l x) := by
  obtain ⟨y, rfl⟩ := (A.idealSections k W hk hW).surj x
  apply (A.idealSections i V (l.trans hi) hV).injective
  have hr := congrArg (fun m : A.ring k hk ⟶ Γ(X, V) => m.hom y) (chartReduce_res l hk)
  change ((A.chart k).reduce (l.trans hk)).hom ((A.res k l hk).hom y) =
    sectionRes (f ≫ σ) l (((A.chart k).reduce hk).hom y) at hr
  rw [← res_idealCoefficient l hi hV hW, affineDefect_coeff, ← hr, affineDefect_coeff]
  simp only [map_sub, transition_app_res]

#print axioms affineDefect
#print axioms affineDefect_coeff
#print axioms transition_app_res
#print axioms affineDefect_restrict

private theorem affineDefect_alternating (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (e : A.Transitions)
    {i j k l : K.ι} {W : X.Opens} (hi : W ≤ K.U i) (hj : W ≤ K.U j)
    (hk : W ≤ K.U k) (hl : W ≤ K.U l) (hW : IsAffineOpen W) :
    affineDefect hπ hI e hj hk hl hW - affineDefect hπ hI e hi hk hl hW +
      affineDefect hπ hI e hi hj hl hW - affineDefect hπ hI e hi hj hk hW = 0 := by
  letI := sectionAlg (f ≫ σ) W
  apply Derivation.ext
  intro s
  obtain ⟨x, rfl⟩ := (A.idealSections l W hl hW).surj s
  apply (A.idealSections i W hi hW).injective
  have hfirst := congrArg (fun y : A.ring j hj => (e.app i j W hi hj).hom y)
    (affineDefect_coeff hπ hI e hj hk hl hW x)
  dsimp only at hfirst
  rw [app_coefficient e hi hj hW, map_sub] at hfirst
  have hlast := affineDefect_coeff hπ hI e hi hj hk hW ((e.app k l W hk hl).hom x)
  rw [transition_app_reduce e hk hl] at hlast
  simp only [Derivation.sub_apply, Derivation.add_apply, Derivation.zero_apply,
    map_sub, map_add, map_zero]
  rw [hfirst, affineDefect_coeff hπ hI e hi hk hl hW x,
    affineDefect_coeff hπ hI e hi hj hl hW x, hlast]
  ring

#print axioms affineDefect_alternating

private def sectionsOf {Y Z : Scheme.{u}} {V : Y.Opens} {T : Z.Opens}
    (a : (V : Scheme.{u}) ⟶ (T : Scheme.{u})) : Γ(Z, T) ⟶ Γ(Y, V) :=
  T.topIso.inv ≫ a.appTop ≫ V.topIso.hom

private theorem sectionsOf_comp {Y Z B : Scheme.{u}} {V : Y.Opens} {T : Z.Opens} {O : B.Opens}
    (a : (V : Scheme.{u}) ⟶ (T : Scheme.{u})) (b : (T : Scheme.{u}) ⟶ (O : Scheme.{u})) :
    sectionsOf (a ≫ b) = sectionsOf b ≫ sectionsOf a := by
  simp only [sectionsOf, Scheme.Hom.comp_appTop, Category.assoc, Iso.hom_inv_id_assoc]

private theorem sectionsOf_injective {Y Z : Scheme.{u}} {V : Y.Opens} {T : Z.Opens}
    (hT : IsAffineOpen T) : Function.Injective
      (sectionsOf (V := V) (T := T)) := by
  haveI : IsAffine (T : Scheme.{u}) := hT
  intro a b h
  apply AlgebraicGeometry.ext_of_isAffine
  change T.topIso.inv ≫ a.appTop ≫ V.topIso.hom =
    T.topIso.inv ≫ b.appTop ≫ V.topIso.hom at h
  rwa [cancel_epi, cancel_mono] at h

private theorem sectionsOf_homOfLE {Y : Scheme.{u}} {V T : Y.Opens} (h : V ≤ T) :
    sectionsOf (Y.homOfLE h) = Y.presheaf.map (homOfLE h).op := by
  rw [sectionsOf, ← topIso_restrict, Iso.inv_hom_id_assoc]

private theorem sectionsOf_reduction {i : K.ι} {W : X.Opens} (hi : W ≤ K.U i) :
    sectionsOf ((A.chart i).reduceOpen hi) = (A.chart i).reduce hi := by
  rw [sectionsOf, ChartLift.reduceOpen_appTop, Iso.inv_hom_id_assoc]

private theorem isoOfSections_base {i j : K.ι} {W : X.Opens}
    {hi : W ≤ K.U i} {hj : W ≤ K.U j}
    (hV : IsAffineOpen (liftedOpen (A := A) i hi))
    (hT : IsAffineOpen (liftedOpen (A := A) j hj))
    (r : A.ring j hj ≅ A.ring i hi)
    (hr : (A.chart j).lift.g.appLE ⊤ (liftedOpen (A := A) j hj) le_top ≫ r.hom =
      (A.chart i).lift.g.appLE ⊤ (liftedOpen (A := A) i hi) le_top) :
    (isoOfSections hV hT r).hom ≫ (liftedOpen (A := A) j hj).ι ≫ (A.chart j).lift.g =
      (liftedOpen (A := A) i hi).ι ≫ (A.chart i).lift.g := by
  apply AlgebraicGeometry.ext_of_isAffine
  have h := sectionsIso_isoOfSections_hom hV hT r
  rw [sectionsIso_hom] at h
  have h' : (isoOfSections hV hT r).hom.appTop ≫ (liftedOpen (A := A) i hi).topIso.hom =
      (liftedOpen (A := A) j hj).topIso.hom ≫ r.hom := by
    rw [← h, Iso.hom_inv_id_assoc]
  rw [← cancel_mono (liftedOpen (A := A) i hi).topIso.hom, Scheme.Hom.comp_appTop,
    Category.assoc, h', ← Category.assoc, Scheme.Opens.ι_comp_appTop_topIso_hom,
    Scheme.Opens.ι_comp_appTop_topIso_hom, hr]

private theorem isoOfSections_reduce {i j : K.ι} {W : X.Opens}
    {hi : W ≤ K.U i} {hj : W ≤ K.U j}
    (hV : IsAffineOpen (liftedOpen (A := A) i hi))
    (hT : IsAffineOpen (liftedOpen (A := A) j hj))
    (r : A.ring j hj ≅ A.ring i hi)
    (hr : r.hom ≫ (A.chart i).reduce hi = (A.chart j).reduce hj) :
    (A.chart i).reduceOpen hi ≫ (isoOfSections hV hT r).hom =
      (A.chart j).reduceOpen hj := by
  apply sectionsOf_injective hT
  rw [sectionsOf_comp, sectionsOf_reduction, sectionsOf_reduction]
  change (sectionsIso (isoOfSections hV hT r)).hom ≫ _ = _
  rwa [sectionsIso_isoOfSections_hom]

#print axioms sectionsOf
#print axioms sectionsOf_comp
#print axioms sectionsOf_injective
#print axioms sectionsOf_homOfLE
#print axioms sectionsOf_reduction
#print axioms isoOfSections_base
#print axioms isoOfSections_reduce

private noncomputable abbrev inclusion {i : K.ι} {V W : X.Opens} (l : V ≤ W) (hi : W ≤ K.U i) :
    (liftedOpen (A := A) i (l.trans hi) : Scheme.{u}) ⟶ (liftedOpen (A := A) i hi : Scheme.{u}) :=
  (A.chart i).lift.Y.homOfLE ((A.chart i).liftOpen.monotone l)

private structure LiftedTransitions (A : LiftAtlas π f K) where
  iso : ∀ i j (W : X.Opens) (hi : W ≤ K.U i) (hj : W ≤ K.U j),
    (liftedOpen (A := A) i hi : Scheme.{u}) ≅ (liftedOpen (A := A) j hj : Scheme.{u})
  overBase : ∀ i j W hi hj, (iso i j W hi hj).hom ≫ (liftedOpen (A := A) j hj).ι ≫
      (A.chart j).lift.g = (liftedOpen (A := A) i hi).ι ≫ (A.chart i).lift.g
  reduce : ∀ i j W hi hj, (A.chart i).reduceOpen hi ≫ (iso i j W hi hj).hom =
      (A.chart j).reduceOpen hj
  restrict : ∀ i j V W (l : V ≤ W) hi hj,
    (iso i j V (l.trans hi) (l.trans hj)).hom ≫ inclusion (A := A) l hj =
      inclusion (A := A) l hi ≫ (iso i j W hi hj).hom

private noncomputable def LiftedTransitions.onSections (E : LiftedTransitions A) :
    A.Transitions where
  app i j W hi hj := sectionsIso (E.iso i j W hi hj)
  overBase i j W hi hj := by
    rw [sectionsIso_hom, ← Scheme.Opens.ι_comp_appTop_topIso_hom, ← Scheme.Opens.ι_comp_appTop_topIso_hom,
      Category.assoc, Iso.hom_inv_id_assoc, ← Scheme.Hom.comp_appTop_assoc, E.overBase]
  reduce i j W hi hj := by
    change sectionsOf (E.iso i j W hi hj).hom ≫ _ = _
    rw [← sectionsOf_reduction hi, ← sectionsOf_reduction hj, ← sectionsOf_comp, E.reduce]
  restrict i j V W l hi hj := by
    rw [LiftAtlas.res, LiftAtlas.res, ← sectionsOf_homOfLE, ← sectionsOf_homOfLE]
    change sectionsOf (E.iso i j W hi hj).hom ≫ sectionsOf (inclusion (A := A) l hi) =
      sectionsOf (inclusion (A := A) l hj) ≫
        sectionsOf (E.iso i j V (l.trans hi) (l.trans hj)).hom
    rw [← sectionsOf_comp, ← sectionsOf_comp, E.restrict]

private theorem exists_liftedTransitions
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (Q : ∀ i j (W : X.Opens) (hi : W ≤ K.U i) (hj : W ≤ K.U j)
      (_ : IsAffineOpen W), A.ring j hj ≅ A.ring i hi)
    (hb : ∀ i j W hi hj (hW : IsAffineOpen W),
      (A.chart j).lift.g.appLE ⊤ (liftedOpen (A := A) j hj) le_top ≫
        (Q i j W hi hj hW).hom = (A.chart i).lift.g.appLE ⊤ (liftedOpen (A := A) i hi) le_top)
    (hr : ∀ i j W hi hj (hW : IsAffineOpen W),
      (Q i j W hi hj hW).hom ≫ (A.chart i).reduce hi = (A.chart j).reduce hj)
    (hn : ∀ i j V W (l : V ≤ W) hi hj (hV : IsAffineOpen V) (hW : IsAffineOpen W),
      (Q i j W hi hj hW).hom ≫ A.res i l hi =
        A.res j l hj ≫ (Q i j V (l.trans hi) (l.trans hj) hV).hom)
    [IsSeparated f] :
    ∃ E : LiftedTransitions A, ∀ i j W hi hj (hW : IsAffineOpen W),
      (E.onSections.app i j W hi hj).hom = (Q i j W hi hj hW).hom := by
  classical
  have aff i {W : X.Opens} (hi : W ≤ K.U i) (hW : IsAffineOpen W) :=
    isAffineOpen_liftOpen_of_squareZero (A.chart i) hi hπ hI hW
  let O (i j : K.ι) := K.U i ⊓ K.U j
  have hO i j : IsAffineOpen (O i j) :=
    Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated f (K.isAffineOpen i) (K.isAffineOpen j)
  let F (i j : K.ι) (W : X.Opens) (hi : W ≤ K.U i) (hj : W ≤ K.U j)
      (hW : IsAffineOpen W) := isoOfSections (aff i hi hW) (aff j hj hW) (Q i j W hi hj hW)
  let B (i j : K.ι) := F i j (O i j) inf_le_left inf_le_right (hO i j)
  have hB i j := isoOfSections_base (aff i inf_le_left (hO i j)) (aff j inf_le_right (hO i j))
    (Q i j (O i j) inf_le_left inf_le_right (hO i j))
    (hb i j (O i j) inf_le_left inf_le_right (hO i j))
  have hR i j := isoOfSections_reduce (aff i inf_le_left (hO i j)) (aff j inf_le_right (hO i j))
    (Q i j (O i j) inf_le_left inf_le_right (hO i j))
    (hr i j (O i j) inf_le_left inf_le_right (hO i j))
  choose E hE using fun i j (W : X.Opens) (hi : W ≤ K.U i) (hj : W ≤ K.U j) =>
    exists_restrictionIso (A.chart i) inf_le_left (A.chart j) inf_le_right hπ hI (B i j)
      (hR i j) (le_inf hi hj)
  have fac (i j : K.ι) (W : X.Opens) (hi : W ≤ K.U i) (hj : W ≤ K.U j) :
      (E i j W hi hj).hom ≫ inclusion (A := A) (le_inf hi hj) (inf_le_right : O i j ≤ K.U j) =
        inclusion (A := A) (le_inf hi hj) (inf_le_left : O i j ≤ K.U i) ≫ (B i j).hom :=
    hE i j W hi hj
  have inc_ι (i : K.ι) {V W : X.Opens} (l : V ≤ W) (hi : W ≤ K.U i) :
      inclusion (A := A) l hi ≫ (liftedOpen (A := A) i hi).ι =
        (liftedOpen (A := A) i (l.trans hi)).ι :=
    Scheme.homOfLE_ι _ ((A.chart i).liftOpen.monotone l)
  have inc_ι_assoc (i : K.ι) {V W : X.Opens} (l : V ≤ W) (hi : W ≤ K.U i)
      {Z : Scheme.{u}} (g : (A.chart i).lift.Y ⟶ Z) :
      inclusion (A := A) l hi ≫ (liftedOpen (A := A) i hi).ι ≫ g =
        (liftedOpen (A := A) i (l.trans hi)).ι ≫ g :=
    Scheme.homOfLE_ι_assoc _ ((A.chart i).liftOpen.monotone l) g
  have inc_comp (i : K.ι) {U V W : X.Opens} (l : U ≤ V) (m : V ≤ W) (hi : W ≤ K.U i) :
      inclusion (A := A) l (m.trans hi) ≫ inclusion (A := A) m hi = inclusion (A := A) (l.trans m) hi := by
    rw [← cancel_mono (liftedOpen (A := A) i hi).ι, Category.assoc, inc_ι, inc_ι, inc_ι]
  let maps : LiftedTransitions A := {
    iso := E
    overBase := fun i j W hi hj => by
      calc
        _ = (E i j W hi hj).hom ≫ inclusion (A := A) (le_inf hi hj)
              (inf_le_right : O i j ≤ K.U j) ≫
              (liftedOpen (A := A) j (inf_le_right : O i j ≤ K.U j)).ι ≫ (A.chart j).lift.g := by
          rw [inc_ι_assoc j (le_inf hi hj) inf_le_right]
        _ = _ := by
          rw [← Category.assoc, fac i j W hi hj, Category.assoc, hB i j,
            inc_ι_assoc i (le_inf hi hj) inf_le_left]
    reduce := fun i j W hi hj => by
      rw [← cancel_mono (inclusion (A := A) (le_inf hi hj) (inf_le_right : O i j ≤ K.U j)),
        Category.assoc, fac i j W hi hj, ← Category.assoc]
      change ((A.chart i).reduceOpen hi ≫ (A.chart i).lift.Y.homOfLE _) ≫ (B i j).hom =
        (A.chart j).reduceOpen hj ≫ (A.chart j).lift.Y.homOfLE _
      rw [subopenReduction_homOfLE (A.chart i) inf_le_left (le_inf hi hj),
        Category.assoc, hR i j,
        subopenReduction_homOfLE (A.chart j) inf_le_right (le_inf hi hj)]
    restrict := fun i j V W l hi hj => by
      symm
      rw [← cancel_mono (inclusion (A := A) (le_inf hi hj) (inf_le_right : O i j ≤ K.U j)),
        Category.assoc, fac i j W hi hj, ← Category.assoc,
        inc_comp i l (le_inf hi hj) inf_le_left, Category.assoc,
        inc_comp j l (le_inf hi hj) inf_le_right]
      exact (fac i j V (l.trans hi) (l.trans hj)).symm }
  refine ⟨maps, fun i j W hi hj hW => ?_⟩
  have hEq : (E i j W hi hj).hom = (F i j W hi hj hW).hom := by
    rw [← cancel_mono (inclusion (A := A) (le_inf hi hj) (inf_le_right : O i j ≤ K.U j)),
      fac i j W hi hj]
    apply sectionsOf_injective (aff j inf_le_right (hO i j))
    rw [sectionsOf_comp, sectionsOf_comp, sectionsOf_homOfLE, sectionsOf_homOfLE]
    change (sectionsIso (B i j)).hom ≫ A.res i (le_inf hi hj) inf_le_left =
      A.res j (le_inf hi hj) inf_le_right ≫ (sectionsIso (F i j W hi hj hW)).hom
    simpa only [B, F, sectionsIso_isoOfSections_hom] using
      hn i j W (O i j) (le_inf hi hj) inf_le_left inf_le_right hW (hO i j)
  change sectionsOf (E i j W hi hj).hom = _
  rw [hEq]
  exact sectionsIso_isoOfSections_hom _ _ _

#print axioms inclusion
#print axioms LiftedTransitions
#print axioms LiftedTransitions.onSections
#print axioms exists_liftedTransitions

open Stacks.CategoryTheory.CechComplex

private noncomputable def defectOn (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (e : A.Transitions) (s : Fin 3 → K.ι) :
    derivationsOn (f ≫ σ) (RingHom.ker π) (inter K.U s) := by
  let leChart (W : {W : X.Opens // W ≤ inter K.U s ∧ IsAffineOpen W}) (a : Fin 3) :
      W.val ≤ K.U (s a) :=
    W.property.1.trans (leOfHom (interπ K.U s a))
  exact ⟨fun W => affineDefect hπ hI e (leChart W 0) (leChart W 1) (leChart W 2) W.property.2,
    fun V W l => affineDefect_restrict hπ hI e l
      (leChart W 0) (leChart W 1) (leChart W 2) V.property.2 W.property.2⟩

local notation "defectPresheaf" => derivationPresheaf (f ≫ σ) (RingHom.ker π)
noncomputable def cochainLift {n : ℕ}
    (D : ∀ s : Fin (n + 1) → K.ι, derivationsOn (f ≫ σ) (RingHom.ker π) (inter K.U s)) :
    ModuleCat.of R' R' ⟶ (derivationCech (f ≫ σ) (RingHom.ker π) K).X n :=
  lift K.U defectPresheaf fun s => ModuleCat.ofHom (LinearMap.toSpanSingleton R' _ (D s))

theorem cochainLift_component {n : ℕ}
    (D : ∀ s : Fin (n + 1) → K.ι, derivationsOn (f ≫ σ) (RingHom.ker π) (inter K.U s))
    (s : Fin (n + 1) → K.ι) {W : X.Opens} (h : W ≤ inter K.U s) (hW : IsAffineOpen W) :
    cechComponent s h hW ((cochainLift D).hom 1) = (D s).val ⟨W, h, hW⟩ := by
  change affineComponent h hW
    ((cochainLift D ≫ Stacks.CategoryTheory.CechComplex.π K.U defectPresheaf n s).hom 1) = _
  rw [show cochainLift D ≫ Stacks.CategoryTheory.CechComplex.π K.U defectPresheaf n s =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R' _ (D s)) from
    lift_comp_π K.U defectPresheaf (n := n) (fun t => ModuleCat.ofHom (LinearMap.toSpanSingleton R' _ (D t))) s]
  change affineComponent h hW ((1 : R') • D s) = _
  exact congrArg (affineComponent h hW) (one_smul R' (D s))

theorem exists_defect_cycle (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) (e : A.Transitions) :
    ∃ z, e.RepresentsDefect z := by
  let C := derivationCech (f ≫ σ) (RingHom.ker π) K
  let b := cochainLift (defectOn hπ hI e)
  have hb : b ≫ C.d 2 3 = 0 := by
    apply Stacks.CategoryTheory.CechComplex.hom_ext K.U defectPresheaf
    intro s
    rw [Limits.zero_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    rw [ModuleCat.hom_zero, LinearMap.zero_apply]
    apply Subtype.ext
    funext W
    change cechComponent s W.property.1 W.property.2 ((C.d 2 3).hom (b.hom 1)) = 0
    have hface (i : Fin 4) := cochainLift_component (n := 2) (f := f) (π := π) (K := K)
      (defectOn hπ hI e) (s ∘ i.succAbove) (W.property.1.trans (leOfHom (interMap K.U s i.succAbove))) W.property.2
    dsimp only [b]
    rw [cechComponent_d, Fin.sum_univ_four, hface 0, hface 1, hface 2, hface 3]
    let h (i : Fin 4) := W.property.1.trans (leOfHom (interπ K.U s i))
    change (-1 : ℤ) ^ ((0 : Fin 4) : ℕ) • affineDefect hπ hI e (h 1) (h 2) (h 3) W.property.2 +
      (-1 : ℤ) ^ ((1 : Fin 4) : ℕ) • affineDefect hπ hI e (h 0) (h 2) (h 3) W.property.2 +
      (-1 : ℤ) ^ ((2 : Fin 4) : ℕ) • affineDefect hπ hI e (h 0) (h 1) (h 3) W.property.2 +
      (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) • affineDefect hπ hI e (h 0) (h 1) (h 2) W.property.2 = 0
    norm_num [← sub_eq_add_neg]
    exact affineDefect_alternating hπ hI e (h 0) (h 1) (h 2) (h 3) W.property.2
  let j := C.liftCycles b 3 ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 2 3 rfl)) hb
  refine ⟨j.hom 1, fun s W h hW hi hj hk x => ?_⟩
  have hjb : (C.iCycles 2).hom (j.hom 1) = b.hom 1 := by
    change (j ≫ C.iCycles 2).hom 1 = b.hom 1
    exact congrArg (fun m : ModuleCat.of R' R' ⟶ C.X 2 => m.hom 1) (C.liftCycles_i b 3 _ hb)
  change _ = (A.idealSections (s 0) W hi hW).coeff
    (cechComponent s h hW ((C.iCycles 2).hom (j.hom 1)) (((A.chart (s 2)).reduce hk).hom x))
  rw [hjb, cochainLift_component (n := 2) (f := f) (π := π) (K := K) (defectOn hπ hI e) s h hW]
  exact (affineDefect_coeff hπ hI e hi hj hk hW x).symm

#print axioms defectOn
#print axioms cochainLift
#print axioms cochainLift_component
#print axioms exists_defect_cycle

private theorem exists_corrected_transitions
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    [IsSeparated f] (e : A.Transitions)
    (b : (derivationCech (f ≫ σ) (RingHom.ker π) K).X 1) :
    ∃ E : LiftedTransitions A,
      ∀ (s : Fin 2 → K.ι) (W : X.Opens)
        (h : W ≤ inter K.U s) (hW : IsAffineOpen W)
        (hi : W ≤ K.U (s 0)) (hj : W ≤ K.U (s 1)),
        (E.onSections.app (s 0) (s 1) W hi hj).hom =
          (adjustedSectionIso hπ hI e hi hj hW (cechComponent s h hW b)).hom := by
  let Q (i j : K.ι) (W : X.Opens) (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hW : IsAffineOpen W) :=
    adjustedSectionIso hπ hI e hi hj hW
      (cechComponent (![i, j] : Fin 2 → K.ι) (by rw [inter_eq_inf]; exact le_inf hi hj) hW b)
  obtain ⟨E, hE⟩ := exists_liftedTransitions hπ hI Q
    (fun _ _ _ hi hj hW => adjustedSectionIso_overBase hπ hI e hi hj hW _)
    (fun _ _ _ hi hj hW => adjustedSectionIso_reduce hπ hI e hi hj hW _) (by
      intro i j V W l hi hj hV hW
      refine adjustedSectionIso_restrict hπ hI e l hi hj hV hW _ _ ?_
      exact ((Stacks.CategoryTheory.CechComplex.π K.U (derivationPresheaf (f ≫ σ) (RingHom.ker π)) 1 ![i, j]).hom b).property
        ⟨V, (by rw [inter_eq_inf]; exact le_inf (l.trans hi) (l.trans hj)), hV⟩
        ⟨W, (by rw [inter_eq_inf]; exact le_inf hi hj), hW⟩ l)
  refine ⟨E, fun s W h hW hi hj => (hE (s 0) (s 1) W hi hj hW).trans ?_⟩
  have hs : (![s 0, s 1] : Fin 2 → K.ι) = s :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  dsimp only [Q]
  rw [cechComponent_congr hs _ h hW b]

private theorem lifted_comp_of_onAffine (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) [IsSeparated f] (E : LiftedTransitions A)
    (hE : ∀ i j k (W : X.Opens) (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hk : W ≤ K.U k),
      IsAffineOpen W →
        (E.onSections.app j k W hj hk).hom ≫ (E.onSections.app i j W hi hj).hom =
          (E.onSections.app i k W hi hk).hom) :
    ∀ i j k (W : X.Opens) (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hk : W ≤ K.U k),
      (E.iso i j W hi hj).hom ≫ (E.iso j k W hj hk).hom = (E.iso i k W hi hk).hom := by
  intro i j k W hi hj hk
  let U := K.U i ⊓ K.U j ⊓ K.U k
  have ha : IsAffineOpen U :=
    Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated f
      (Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated f (K.isAffineOpen i) (K.isAffineOpen j))
      (K.isAffineOpen k)
  let ui : U ≤ K.U i := inf_le_left.trans inf_le_left
  let uj : U ≤ K.U j := inf_le_left.trans inf_le_right
  let uk : U ≤ K.U k := inf_le_right
  have H : (E.iso i j U ui uj).hom ≫ (E.iso j k U uj uk).hom = (E.iso i k U ui uk).hom := by
    apply sectionsOf_injective (isAffineOpen_liftOpen_of_squareZero (A.chart k) uk hπ hI ha)
    rw [sectionsOf_comp]
    exact hE i j k U ui uj uk ha
  let l : W ≤ U := le_inf (le_inf hi hj) hk
  rw [← cancel_mono (inclusion (A := A) l uk), Category.assoc,
    E.restrict i k W U l ui uk, E.restrict j k W U l uj uk,
    ← Category.assoc, E.restrict i j W U l ui uj, Category.assoc, H]

private theorem isCocycle_of_onAffine (hπ : Function.Surjective π)
    (hI : RingHom.ker π * RingHom.ker π = ⊥) [IsSeparated f] (E : LiftedTransitions A)
    (hE : ∀ i j k (W : X.Opens) (hi : W ≤ K.U i) (hj : W ≤ K.U j) (hk : W ≤ K.U k),
      IsAffineOpen W →
        (E.onSections.app j k W hj hk).hom ≫ (E.onSections.app i j W hi hj).hom =
          (E.onSections.app i k W hi hk).hom) : E.onSections.IsCocycle := by
  intro i j k W hi hj hk
  exact (sectionsOf_comp _ _).symm.trans
    (congrArg sectionsOf (lifted_comp_of_onAffine hπ hI E hE i j k W hi hj hk))

#print axioms exists_corrected_transitions
#print axioms lifted_comp_of_onAffine
#print axioms isCocycle_of_onAffine

local notation "C" => derivationCech (f ≫ σ) (RingHom.ker π) K

private theorem corrected_cocycle
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    [IsSeparated f] (e : A.Transitions) (E : LiftedTransitions A) (b : (C).X 1)
    (hE : ∀ (s : Fin 2 → K.ι) (W : X.Opens)
      (h : W ≤ inter K.U s) (hW : IsAffineOpen W)
      (hi : W ≤ K.U (s 0)) (hj : W ≤ K.U (s 1)),
      (E.onSections.app (s 0) (s 1) W hi hj).hom =
        (adjustedSectionIso hπ hI e hi hj hW (cechComponent s h hW b)).hom)
    (hCancel : ∀ (s : Fin 3 → K.ι) (W : X.Opens)
      (h : W ≤ inter K.U s) (hW : IsAffineOpen W)
      (hi : W ≤ K.U (s 0)) (hj : W ≤ K.U (s 1)) (hk : W ≤ K.U (s 2))
      (x : A.ring (s 2) hk),
      (e.app (s 0) (s 1) W hi hj).hom ((e.app (s 1) (s 2) W hj hk).hom x) -
        (e.app (s 0) (s 2) W hi hk).hom x +
        (A.idealSections (s 0) W hi hW).coeff
          (cechComponent s h hW (((C).d 1 2).hom b) (((A.chart (s 2)).reduce hk).hom x)) = 0) :
    E.onSections.IsCocycle := by
  apply isCocycle_of_onAffine hπ hI E
  intro i j k W hi hj hk hW
  let s : Fin 3 → K.ι := ![i, j, k]
  have h : W ≤ inter K.U s := by
    rw [inter_eq_iInf]
    apply le_iInf
    intro t
    fin_cases t
    · exact hi
    · exact hj
    · exact hk
  have h₀₁ : W ≤ inter K.U (![i, j] : Fin 2 → K.ι) := by
    rw [inter_eq_inf]
    exact le_inf hi hj
  have h₀₂ : W ≤ inter K.U (![i, k] : Fin 2 → K.ι) := by
    rw [inter_eq_inf]
    exact le_inf hi hk
  have h₁₂ : W ≤ inter K.U (![j, k] : Fin 2 → K.ι) := by
    rw [inter_eq_inf]
    exact le_inf hj hk
  have e₀₁ : (E.onSections.app i j W hi hj).hom =
      (adjustedSectionIso hπ hI e hi hj hW (cechComponent ![i, j] h₀₁ hW b)).hom :=
    hE ![i, j] W h₀₁ hW hi hj
  have e₀₂ : (E.onSections.app i k W hi hk).hom =
      (adjustedSectionIso hπ hI e hi hk hW (cechComponent ![i, k] h₀₂ hW b)).hom :=
    hE ![i, k] W h₀₂ hW hi hk
  have e₁₂ : (E.onSections.app j k W hj hk).hom =
      (adjustedSectionIso hπ hI e hj hk hW (cechComponent ![j, k] h₁₂ hW b)).hom :=
    hE ![j, k] W h₁₂ hW hj hk
  rw [e₀₁, e₀₂, e₁₂]
  apply CommRingCat.Hom.ext
  apply RingHom.ext
  intro x
  have hd := adjustedSectionIso_defect hπ hI e hi hj hk hW
    (cechComponent ![i, j] h₀₁ hW b) (cechComponent ![i, k] h₀₂ hW b)
    (cechComponent ![j, k] h₁₂ hW b) x
  dsimp only at hd
  exact sub_eq_zero.mp (hd.trans (by
    have hc := hCancel s W h hW hi hj hk x
    rw [cechComponent_d_one s h hW b hi hj hk] at hc
    exact hc))

private theorem exists_twisted_cocycle
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    [IsSeparated f] (e : A.Transitions) (he : e.IsCocycle) (z : (C).cycles 1) :
    ∃ E : LiftedTransitions A, e.ChangesBy E.onSections z ∧ E.onSections.IsCocycle := by
  let b := ((C).iCycles 1).hom z
  obtain ⟨E, hE⟩ := exists_corrected_transitions hπ hI e b
  refine ⟨E, ?_, corrected_cocycle hπ hI e E b hE ?_⟩
  · intro s W h hW hi hj x
    change (E.onSections.app (s 0) (s 1) W hi hj).hom x - (e.app (s 0) (s 1) W hi hj).hom x =
      (A.idealSections (s 0) W hi hW).coeff
        (cechComponent s h hW b (((A.chart (s 1)).reduce hj).hom x))
    rw [hE s W h hW hi hj, adjustedSectionIso_hom, add_sub_cancel_left]
  · intro s W h hW hi hj hk x
    letI := sectionAlg (f ≫ σ) W
    have hx := congrArg (fun m : A.ring (s 2) hk ⟶ A.ring (s 0) hi => m.hom x)
      (he (s 0) (s 1) (s 2) W hi hj hk)
    change (e.app (s 0) (s 1) W hi hj).hom ((e.app (s 1) (s 2) W hj hk).hom x) = _ at hx
    have hb : ((C).d 1 2).hom b = 0 := by
      change (((C).iCycles 1 ≫ (C).d 1 2).hom) z = 0
      rw [HomologicalComplex.iCycles_d]
      rfl
    rw [hx, sub_self, hb, map_zero, Derivation.zero_apply, map_zero, add_zero]

#print axioms corrected_cocycle
#print axioms exists_twisted_cocycle

private theorem exists_cocycle_of_vanishing_defect
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    [IsSeparated f] (e : A.Transitions) (z : (C).cycles 2) (hz : e.RepresentsDefect z)
    (hzero : ((C).homologyπ 2).hom z = 0) :
    ∃ E : LiftedTransitions A, E.onSections.IsCocycle := by
  let S := ShortComplex.mk ((C).toCycles 1 2) ((C).homologyπ 2)
    ((C).toCycles_comp_homologyπ 1 2)
  have hprev : (ComplexShape.up ℕ).prev 2 = 1 :=
    (ComplexShape.up ℕ).prev_eq' (ComplexShape.up_mk 1 2 rfl)
  have hCokernel := (C).homologyIsCokernel (i := 1) (j := 2) hprev
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S hCokernel
  obtain ⟨b, hb⟩ := S.moduleCat_exact_iff.mp hS z hzero
  have hd : ((C).d 1 2).hom b = ((C).iCycles 2).hom z := by
    rw [← (C).toCycles_i 1 2]
    exact congrArg (((C).iCycles 2).hom) hb
  obtain ⟨E, hE⟩ := exists_corrected_transitions hπ hI e (-b)
  refine ⟨E, corrected_cocycle hπ hI e E (-b) hE ?_⟩
  intro s W h hW hi hj hk x
  letI := sectionAlg (f ≫ σ) W
  have hx := hz s W h hW hi hj hk x
  change _ = (A.idealSections (s 0) W hi hW).coeff
    (cechComponent s h hW (((C).iCycles 2).hom z) (((A.chart (s 2)).reduce hk).hom x)) at hx
  rw [map_neg, hd, map_neg, neg_apply, map_neg, hx, add_neg_cancel]

#print axioms exists_cocycle_of_vanishing_defect

open CategoryTheory.Limits

private structure DescentOpen (K : X.OrderedAffineCover) where
  chart : K.ι
  openSet : X.Opens
  le_chart : openSet ≤ K.U chart

private instance descentOpenPreorder : Preorder (DescentOpen K) :=
  Preorder.lift DescentOpen.openSet

private theorem descentLE {a b : DescentOpen K} (t : a ⟶ b) : a.openSet ≤ b.openSet :=
  leOfHom t

private noncomputable def descentDiagram [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) : DescentOpen K ⥤ Scheme.{u} where
  obj a := liftedOpen (A := A) a.chart a.le_chart
  map {a b} t :=
    (E.iso a.chart b.chart a.openSet a.le_chart ((descentLE t).trans b.le_chart)).hom ≫
      inclusion (A := A) (descentLE t) b.le_chart
  map_id a := by
    change (E.iso a.chart a.chart a.openSet a.le_chart a.le_chart).hom ≫
      (A.chart a.chart).lift.Y.homOfLE (le_refl _) = 𝟙 _
    rw [Scheme.homOfLE_rfl, Category.comp_id]
    let e := E.iso a.chart a.chart a.openSet a.le_chart a.le_chart
    change e.hom = 𝟙 _
    rw [← cancel_mono e.hom, Category.id_comp]
    exact lifted_comp_of_onAffine hπ hI E (fun i j k W hi hj hk _ => he i j k W hi hj hk)
      a.chart a.chart a.chart a.openSet a.le_chart a.le_chart a.le_chart
  map_comp {a b c} s t := by
    let l := descentLE s
    let m := descentLE t
    change (E.iso a.chart c.chart a.openSet a.le_chart ((l.trans m).trans c.le_chart)).hom ≫
      inclusion (A := A) (l.trans m) c.le_chart =
      ((E.iso a.chart b.chart a.openSet a.le_chart (l.trans b.le_chart)).hom ≫
        inclusion (A := A) l b.le_chart) ≫
        (E.iso b.chart c.chart b.openSet b.le_chart (m.trans c.le_chart)).hom ≫
        inclusion (A := A) m c.le_chart
    rw [Category.assoc, ← Category.assoc (inclusion (A := A) l b.le_chart),
      ← E.restrict b.chart c.chart a.openSet b.openSet l b.le_chart (m.trans c.le_chart),
      Category.assoc]
    change _ = (E.iso a.chart b.chart a.openSet a.le_chart (l.trans b.le_chart)).hom ≫
      (E.iso b.chart c.chart a.openSet (l.trans b.le_chart) (l.trans (m.trans c.le_chart))).hom ≫
      (A.chart c.chart).lift.Y.homOfLE ((A.chart c.chart).liftOpen.monotone l) ≫
      (A.chart c.chart).lift.Y.homOfLE ((A.chart c.chart).liftOpen.monotone m)
    rw [Scheme.homOfLE_homOfLE, ← Category.assoc,
      lifted_comp_of_onAffine hπ hI E (fun i j k W hi hj hk _ => he i j k W hi hj hk)]

private instance descentDiagram_openImmersion [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle)
    {a b : DescentOpen K} (t : a ⟶ b) :
    IsOpenImmersion ((descentDiagram hπ hI E he).map t) := by
  change IsOpenImmersion
    ((E.iso a.chart b.chart a.openSet a.le_chart ((descentLE t).trans b.le_chart)).hom ≫
      (A.chart b.chart).lift.Y.homOfLE ((A.chart b.chart).liftOpen.monotone (descentLE t)))
  infer_instance

private theorem descentDiagram_reduce [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle)
    {a b : DescentOpen K} (t : a ⟶ b) :
    (A.chart a.chart).reduceOpen a.le_chart ≫ (descentDiagram hπ hI E he).map t =
      X.homOfLE (descentLE t) ≫ (A.chart b.chart).reduceOpen b.le_chart := by
  change (A.chart a.chart).reduceOpen a.le_chart ≫
    (E.iso a.chart b.chart a.openSet a.le_chart ((descentLE t).trans b.le_chart)).hom ≫
      inclusion (A := A) (descentLE t) b.le_chart = _
  rw [← Category.assoc, E.reduce]
  exact subopenReduction_homOfLE (A.chart b.chart) b.le_chart (descentLE t)

private theorem descentDiagram_locallyDirected [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) :
    (descentDiagram hπ hI E he ⋙ Scheme.forget).IsLocallyDirected := by
  let F := descentDiagram hπ hI E he
  let ρ (a : DescentOpen K) : (a.openSet : Scheme.{u}) ⟶ F.obj a :=
    (A.chart a.chart).reduceOpen a.le_chart
  have fac {a b : DescentOpen K} (t : a ⟶ b) (x : a.openSet) :
      F.map t (ρ a x) = ρ b (X.homOfLE (descentLE t) x) := by
    let v : (a.openSet : Scheme.{u}) ⟶ (b.openSet : Scheme.{u}) := X.homOfLE (descentLE t)
    have hm : ρ a ≫ F.map t = v ≫ ρ b := descentDiagram_reduce hπ hI E he t
    have hp : (ρ a ≫ F.map t) x = (v ≫ ρ b) x :=
      congrArg (fun g : (a.openSet : Scheme.{u}) ⟶ F.obj b => g x) hm
    exact (Scheme.Hom.comp_apply (ρ a) (F.map t) x).symm.trans
      (hp.trans (Scheme.Hom.comp_apply v (ρ b) x))
  letI : IsClosedImmersion σ := IsClosedImmersion.spec_of_surjective _ hπ
  have inj (a : DescentOpen K) : Function.Injective (ρ a) := by
    haveI : IsClosedImmersion (ρ a) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
        (ChartLift.reduceOpen_isPullback (A.chart a.chart) a.le_chart).flip inferInstance
    exact (IsClosedImmersion.isClosedEmbedding (f := ρ a)).injective
  constructor
  intro a b c s t x y h
  obtain ⟨x₀, rfl⟩ := subopenReduction_surjective (A.chart a.chart) a.le_chart hπ hI x
  obtain ⟨y₀, rfl⟩ := subopenReduction_surjective (A.chart b.chart) b.le_chart hπ hI y
  change F.map s (ρ a x₀) = F.map t (ρ b y₀) at h
  have hxy : x₀.val = y₀.val := by
    have hh := inj c ((fac s x₀).symm.trans (h.trans (fac t y₀)))
    exact (Scheme.homOfLE_apply (descentLE s) x₀).symm.trans
      ((congrArg Subtype.val hh).trans (Scheme.homOfLE_apply (descentLE t) y₀))
  let d : DescentOpen K := ⟨a.chart, a.openSet ⊓ b.openSet, inf_le_left.trans a.le_chart⟩
  let ds : d ⟶ a := homOfLE (show d ≤ a by
    change a.openSet ⊓ b.openSet ≤ a.openSet
    exact inf_le_left)
  let dt : d ⟶ b := homOfLE (show d ≤ b by
    change a.openSet ⊓ b.openSet ≤ b.openSet
    exact inf_le_right)
  have hy : x₀.val ∈ b.openSet := by
    rw [hxy]
    exact y₀.property
  let z : d.openSet := ⟨x₀.val, x₀.property, hy⟩
  have hz : z.val = x₀.val := rfl
  refine ⟨d, ds, dt, ρ d z, ?_, ?_⟩
  · exact (fac ds z).trans
      (congrArg (ρ a) (Subtype.ext ((Scheme.homOfLE_apply (descentLE ds) z).trans hz)))
  · exact (fac dt z).trans
      (congrArg (ρ b) (Subtype.ext ((Scheme.homOfLE_apply (descentLE dt) z).trans (hz.trans hxy))))

#print axioms DescentOpen
#print axioms descentOpenPreorder
#print axioms descentLE
#print axioms descentDiagram
#print axioms descentDiagram_openImmersion
#print axioms descentDiagram_reduce
#print axioms descentDiagram_locallyDirected

section MarkedDescent

attribute [local instance] descentDiagram_locallyDirected

private abbrev descentChart (i : K.ι) : DescentOpen K := ⟨i, K.U i, le_rfl⟩

private noncomputable def descentBase [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) :
    colimit (descentDiagram hπ hI E he) ⟶ Spec (CommRingCat.of R') :=
  colimit.desc (descentDiagram hπ hI E he) {
    pt := Spec (CommRingCat.of R')
    ι :=
      { app := fun a => (liftedOpen (A := A) a.chart a.le_chart).ι ≫ (A.chart a.chart).lift.g
        naturality := by
          intro a b t
          change (E.iso a.chart b.chart a.openSet a.le_chart
            ((descentLE t).trans b.le_chart)).hom ≫
            (inclusion (A := A) (descentLE t) b.le_chart ≫
              (liftedOpen (A := A) b.chart b.le_chart).ι ≫ (A.chart b.chart).lift.g) = _
          rw [Scheme.homOfLE_ι_assoc]
          exact (E.overBase a.chart b.chart a.openSet a.le_chart
            ((descentLE t).trans b.le_chart)).trans (Category.comp_id _).symm }
  }

private theorem descentBase_ι [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) (a : DescentOpen K) :
    colimit.ι (descentDiagram hπ hI E he) a ≫ descentBase hπ hI E he =
      (liftedOpen (A := A) a.chart a.le_chart).ι ≫ (A.chart a.chart).lift.g :=
  colimit.ι_desc _ _

private noncomputable def descentOpenCover [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) :
    (colimit (descentDiagram hπ hI E he)).OpenCover.{u} :=
  Scheme.IsLocallyDirected.openCover (descentDiagram hπ hI E he)

private theorem descentBase_smooth [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) :
    Smooth (descentBase hπ hI E he) := by
  letI : IsZariskiLocalAtSource @Smooth.{u} :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth.{u})
    (𝒰 := descentOpenCover hπ hI E he)
  intro a
  change Smooth (colimit.ι (descentDiagram hπ hI E he) a ≫ descentBase hπ hI E he)
  rw [descentBase_ι hπ hI E he a]
  exact IsZariskiLocalAtSource.comp (P := @Smooth.{u}) (A.chart a.chart).lift.smooth
    (liftedOpen (A := A) a.chart a.le_chart).ι

private noncomputable def descentReductionLeg [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) (a : DescentOpen K) :
    (a.openSet : Scheme.{u}) ⟶ colimit (descentDiagram hπ hI E he) :=
  (A.chart a.chart).reduceOpen a.le_chart ≫ colimit.ι (descentDiagram hπ hI E he) a

private theorem descentReductionLeg_homOfLE [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) {a b : DescentOpen K} (t : a ⟶ b) :
    X.homOfLE (descentLE t) ≫ descentReductionLeg hπ hI E he b =
      descentReductionLeg hπ hI E he a := by
  let D : DescentOpen K ⥤ Scheme.{u} := descentDiagram hπ hI E he
  let ρ (c : DescentOpen K) : (c.openSet : Scheme.{u}) ⟶ D.obj c :=
    (A.chart c.chart).reduceOpen c.le_chart
  let v : (a.openSet : Scheme.{u}) ⟶ (b.openSet : Scheme.{u}) := X.homOfLE (descentLE t)
  change v ≫ (ρ b ≫ colimit.ι D b) = ρ a ≫ colimit.ι D a
  calc
    _ = (v ≫ ρ b) ≫ colimit.ι D b := (Category.assoc _ _ _).symm
    _ = (ρ a ≫ D.map t) ≫ colimit.ι D b :=
      congrArg (fun g => g ≫ colimit.ι D b) (descentDiagram_reduce hπ hI E he t).symm
    _ = ρ a ≫ (D.map t ≫ colimit.ι D b) := Category.assoc _ _ _
    _ = _ := congrArg (fun g => ρ a ≫ g) (colimit.w D t)

private theorem descentReductionLeg_compatible [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) (i j : K.ι) :
    pullback.fst (K.U i).ι (K.U j).ι ≫ descentReductionLeg hπ hI E he (descentChart i) =
      pullback.snd (K.U i).ι (K.U j).ι ≫ descentReductionLeg hπ hI E he (descentChart j) := by
  let a : DescentOpen K := ⟨i, K.U i ⊓ K.U j, inf_le_left⟩
  let ti : a ⟶ descentChart i := homOfLE (show K.U i ⊓ K.U j ≤ K.U i from inf_le_left)
  let tj : a ⟶ descentChart j := homOfLE (show K.U i ⊓ K.U j ≤ K.U j from inf_le_right)
  let q := pullback.fst (K.U i).ι (K.U j).ι ≫ (K.U i).ι
  have hq : Set.range q ⊆ Set.range a.openSet.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change q x ∈ K.U i ∧ q x ∈ K.U j
    constructor
    · rw [Scheme.Hom.comp_apply]
      exact (pullback.fst (K.U i).ι (K.U j).ι x).property
    · rw [show q = pullback.snd (K.U i).ι (K.U j).ι ≫ (K.U j).ι from pullback.condition,
        Scheme.Hom.comp_apply]
      exact (pullback.snd (K.U i).ι (K.U j).ι x).property
  let l := IsOpenImmersion.lift a.openSet.ι q hq
  have hi : l ≫ X.homOfLE (descentLE ti) = pullback.fst (K.U i).ι (K.U j).ι := by
    rw [← cancel_mono (K.U i).ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac]
  have hj : l ≫ X.homOfLE (descentLE tj) = pullback.snd (K.U i).ι (K.U j).ι := by
    rw [← cancel_mono (K.U j).ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac]
    exact pullback.condition
  rw [← hi, Category.assoc, descentReductionLeg_homOfLE hπ hI E he ti,
    ← hj, Category.assoc, descentReductionLeg_homOfLE hπ hI E he tj]

private noncomputable def descentReduction [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) :
    X ⟶ colimit (descentDiagram hπ hI E he) :=
  (X.openCoverOfIsOpenCover K.U K.iSup_eq_top).glueMorphisms
    (fun i => descentReductionLeg hπ hI E he (descentChart i))
    (descentReductionLeg_compatible hπ hI E he)

private theorem descentReduction_ι [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) (a : DescentOpen K) :
    a.openSet.ι ≫ descentReduction hπ hI E he = descentReductionLeg hπ hI E he a := by
  let t : a ⟶ descentChart a.chart := homOfLE a.le_chart
  have h := (X.openCoverOfIsOpenCover K.U K.iSup_eq_top).ι_glueMorphisms
    (fun i => descentReductionLeg hπ hI E he (descentChart i))
    (descentReductionLeg_compatible hπ hI E he) a.chart
  change (K.U a.chart).ι ≫ descentReduction hπ hI E he = _ at h
  rw [← descentReductionLeg_homOfLE hπ hI E he t, ← h, Scheme.homOfLE_ι_assoc]

private theorem descentReduction_preimage [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) (a : DescentOpen K) :
    descentReduction hπ hI E he ⁻¹ᵁ (colimit.ι (descentDiagram hπ hI E he) a).opensRange =
      a.openSet := by
  let D : DescentOpen K ⥤ Scheme.{u} := descentDiagram hπ hI E he
  let ρ (b : DescentOpen K) : (b.openSet : Scheme.{u}) ⟶ D.obj b :=
    (A.chart b.chart).reduceOpen b.le_chart
  let r : X ⟶ colimit D := descentReduction hπ hI E he
  have leg (b : DescentOpen K) (y : b.openSet) : r y.val = colimit.ι D b (ρ b y) := by
    have h : b.openSet.ι ≫ r = ρ b ≫ colimit.ι D b := descentReduction_ι hπ hI E he b
    exact (Scheme.Hom.comp_apply b.openSet.ι r y).symm.trans
      ((congrArg (fun g : (b.openSet : Scheme.{u}) ⟶ colimit D => g y) h).trans
        (Scheme.Hom.comp_apply (ρ b) (colimit.ι D b) y))
  ext x
  change r x ∈ (colimit.ι D a).opensRange ↔ x ∈ a.openSet
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Scheme.Hom.mem_opensRange.mp hx
    have hK : TopologicalSpace.IsOpenCover K.U := K.iSup_eq_top
    obtain ⟨i, hi⟩ := hK.exists_mem x
    let b := descentChart i
    let xb : b.openSet := ⟨x, hi⟩
    have hab : colimit.ι D a y = colimit.ι D b (ρ b xb) := hy.trans (leg b xb)
    obtain ⟨d, da, db, z, _, hzb⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff D).mp hab
    obtain ⟨z₀, hz₀⟩ := subopenReduction_surjective (A.chart d.chart) d.le_chart hπ hI z
    let v : (d.openSet : Scheme.{u}) ⟶ (b.openSet : Scheme.{u}) := X.homOfLE (descentLE db)
    have hm : ρ d ≫ D.map db = v ≫ ρ b := descentDiagram_reduce hπ hI E he db
    have hp : D.map db (ρ d z₀) = ρ b (v z₀) :=
      (Scheme.Hom.comp_apply (ρ d) (D.map db) z₀).symm.trans
        ((congrArg (fun g : (d.openSet : Scheme.{u}) ⟶ D.obj b => g z₀) hm).trans
          (Scheme.Hom.comp_apply v (ρ b) z₀))
    have hv : ρ b (v z₀) = ρ b xb := hp.symm.trans ((congrArg (D.map db) hz₀).trans hzb)
    letI : IsClosedImmersion σ := IsClosedImmersion.spec_of_surjective _ hπ
    haveI : IsClosedImmersion (ρ b) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
        (ChartLift.reduceOpen_isPullback (A.chart b.chart) b.le_chart).flip inferInstance
    have hzx : z₀.val = x := (Scheme.homOfLE_apply (descentLE db) z₀).symm.trans
      (congrArg Subtype.val ((IsClosedImmersion.isClosedEmbedding (f := ρ b)).injective hv))
    exact hzx ▸ descentLE da z₀.property
  · intro hx
    exact Scheme.Hom.mem_opensRange.mpr ⟨ρ a ⟨x, hx⟩, (leg a ⟨x, hx⟩).symm⟩

private theorem descentReduction_pullback [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) :
    IsPullback (descentReduction hπ hI E he) f (descentBase hπ hI E he) σ := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (descentOpenCover hπ hI E he) ?_
  intro a
  let D : DescentOpen K ⥤ Scheme.{u} := descentDiagram hπ hI E he
  let r : X ⟶ colimit D := descentReduction hπ hI E he
  let g : colimit D ⟶ Spec (CommRingCat.of R') := descentBase hπ hI E he
  let j : D.obj a ⟶ colimit D := colimit.ι D a
  let ρ : (a.openSet : Scheme.{u}) ⟶ D.obj a := (A.chart a.chart).reduceOpen a.le_chart
  haveI : IsOpenImmersion j := by
    change IsOpenImmersion ((descentOpenCover hπ hI E he).f a)
    infer_instance
  change IsPullback (pullback.snd r j) (pullback.fst r j ≫ f) (j ≫ g) σ
  have hsq : IsPullback ρ a.openSet.ι j r :=
    IsOpenImmersion.isPullback ρ a.openSet.ι j r
      (descentReduction_ι hπ hI E he a)
      ((descentReduction_preimage hπ hI E he a).trans a.openSet.opensRange_ι.symm)
  let gₐ : D.obj a ⟶ Spec (CommRingCat.of R') :=
    (liftedOpen (A := A) a.chart a.le_chart).ι ≫ (A.chart a.chart).lift.g
  have hlocal : IsPullback ρ (a.openSet.ι ≫ f) gₐ σ :=
    ChartLift.reduceOpen_isPullback (A.chart a.chart) a.le_chart
  refine hlocal.of_iso hsq.flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id ρ).trans hsq.flip.isoPullback_hom_snd.symm
  · exact (Category.comp_id _).trans (hsq.flip.isoPullback_hom_fst_assoc f).symm
  · exact (Category.comp_id gₐ).trans
      ((descentBase_ι hπ hI E he a).symm.trans (Category.id_comp (j ≫ g)).symm)
  · exact (Category.comp_id σ).trans (Category.id_comp σ).symm

private noncomputable def descentMarkedLift [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) : MarkedSmoothLift f π where
  Y := colimit (descentDiagram hπ hI E he)
  g := descentBase hπ hI E he
  reduction := descentReduction hπ hI E he
  pullback := descentReduction_pullback hπ hI E he
  smooth := descentBase_smooth hπ hI E he

private theorem sectionsOf_resLE {Y Z : Scheme.{u}} (g : Y ⟶ Z) (U : Z.Opens) (V : Y.Opens)
    (h : V ≤ g ⁻¹ᵁ U) : sectionsOf (g.resLE U V h) = g.appLE U V h := by
  simp only [sectionsOf, g.resLE_app_top h, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem descentMarkedLift_realizes [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (E : LiftedTransitions A) (he : E.onSections.IsCocycle) :
    E.onSections.Realizes (descentMarkedLift hπ hI E he) := by
  let D : DescentOpen K ⥤ Scheme.{u} := descentDiagram hπ hI E he
  let full (i : K.ι) : D.obj (descentChart i) ⟶ (A.chart i).lift.Y :=
    (liftedOpen (A := A) i (le_rfl : K.U i ≤ K.U i)).ι
  haveI (i : K.ι) : IsIso (full i) := by
    haveI : IsOpenImmersion (full i) := Scheme.Opens.instIsOpenImmersionι _
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    change ((A.chart i).liftOpen ⟨K.U i, le_rfl⟩).ι.opensRange = ⊤
    rw [Scheme.Opens.opensRange_ι, (A.chart i).liftOpen_top]
  let j (i : K.ι) : (A.chart i).lift.Y ⟶ colimit D := inv (full i) ≫ colimit.ι D (descentChart i)
  haveI (a : DescentOpen K) : IsOpenImmersion (colimit.ι D a) :=
    (descentOpenCover hπ hI E he).map_prop a
  have hj (i : K.ι) : IsOpenImmersion (j i) := by
    dsimp only [j]
    infer_instance
  have hfull (i : K.ι) : full i ≫ j i = colimit.ι D (descentChart i) := by
    change full i ≫ inv (full i) ≫ colimit.ι D (descentChart i) = colimit.ι D (descentChart i)
    exact IsIso.hom_inv_id_assoc _ _
  refine ⟨j, hj, ?_, ?_, ?_⟩
  · intro i
    change j i ≫ descentBase hπ hI E he = (A.chart i).lift.g
    rw [← cancel_epi (full i), ← Category.assoc, hfull]
    exact descentBase_ι hπ hI E he (descentChart i)
  · intro i
    let r : X ⟶ colimit D := descentReduction hπ hI E he
    change (A.chart i).lift.reduction ≫ j i = (K.U i).ι ≫ r
    have h := descentReduction_ι hπ hI E he (descentChart i)
    change (K.U i).ι ≫ r =
      (A.chart i).reduceOpen le_rfl ≫ colimit.ι D (descentChart i) at h
    let ρ : (K.U i : Scheme.{u}) ⟶ D.obj (descentChart i) := (A.chart i).reduceOpen le_rfl
    have hρ : ρ ≫ full i = (A.chart i).lift.reduction :=
      (ChartLift.reduceOpen_ι (A.chart i) le_rfl).trans (by
        rw [Scheme.homOfLE_rfl, Category.id_comp])
    calc
      _ = (ρ ≫ full i) ≫ j i := congrArg (fun g => g ≫ j i) hρ.symm
      _ = ρ ≫ (full i ≫ j i) := Category.assoc _ _ _
      _ = ρ ≫ colimit.ι D (descentChart i) := congrArg (fun g => ρ ≫ g) (hfull i)
      _ = _ := h.symm
  · intro i k W hi hk
    letI := hj i
    letI := hj k
    let V := liftedOpen (A := A) i hi
    let T := liftedOpen (A := A) k hk
    let e := E.iso i k W hi hk
    let a : DescentOpen K := ⟨i, W, hi⟩
    have fac (m : K.ι) (hm : W ≤ K.U m) :
        (E.iso i m W hi hm).hom ≫ (liftedOpen (A := A) m hm).ι ≫ j m = colimit.ι D a := by
      let t : a ⟶ descentChart m := homOfLE hm
      let em : D.obj a ⟶ (liftedOpen (A := A) m hm : Scheme.{u}) := (E.iso i m W hi hm).hom
      let inc : (liftedOpen (A := A) m hm : Scheme.{u}) ⟶ D.obj (descentChart m) :=
        inclusion (A := A) hm (le_rfl : K.U m ≤ K.U m)
      have hinc : inc ≫ full m ≫ j m = (liftedOpen (A := A) m hm).ι ≫ j m :=
        Scheme.homOfLE_ι_assoc _ ((A.chart m).liftOpen.monotone hm) (j m)
      calc
        _ = em ≫ (inc ≫ full m ≫ j m) := congrArg (fun g => em ≫ g) hinc.symm
        _ = (em ≫ inc) ≫ (full m ≫ j m) := (Category.assoc _ _ _).symm
        _ = (em ≫ inc) ≫ colimit.ι D (descentChart m) :=
          congrArg (fun g => (em ≫ inc) ≫ g) (hfull m)
        _ = _ := colimit.w D t
    have hii : (E.iso i i W hi hi).hom = 𝟙 _ := by
      let d := E.iso i i W hi hi
      change d.hom = 𝟙 _
      rw [← cancel_mono d.hom, Category.id_comp]
      exact lifted_comp_of_onAffine hπ hI E (fun i j k W hi hj hk _ => he i j k W hi hj hk)
        i i i W hi hi hi
    have heq : e.hom ≫ T.ι ≫ j k = V.ι ≫ j i := by
      rw [fac k hk]
      have h := fac i hi
      rw [hii, Category.id_comp] at h
      exact h.symm
    have hopen : j i ''ᵁ V = j k ''ᵁ T := by
      rw [← Scheme.Opens.opensRange_ι V, ← Scheme.Opens.opensRange_ι T,
        ← Scheme.Hom.opensRange_comp, ← Scheme.Hom.opensRange_comp,
        ← Scheme.Hom.opensRange_comp_of_isIso e.hom (T.ι ≫ j k)]
      exact SetLike.coe_injective
        (congrArg (fun g : (V : Scheme.{u}) ⟶ colimit D => Set.range g) heq.symm)
    refine ⟨hopen, ?_⟩
    let U := j i ''ᵁ V
    have hV : V ≤ (j i) ⁻¹ᵁ U := by rw [(j i).preimage_image_eq]
    have hT : T ≤ (j k) ⁻¹ᵁ U := by
      change T ≤ j k ⁻¹ᵁ (j i ''ᵁ V)
      rw [hopen, (j k).preimage_image_eq]
    let r := (j i).resLE U V hV
    let s := (j k).resLE U T hT
    have hh : e.hom ≫ s = r := by
      rw [← cancel_mono U.ι, Category.assoc]
      dsimp only [s, r]
      rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι]
      exact heq
    have hsections : sectionsOf s ≫ sectionsOf e.hom = sectionsOf r := by
      rw [← sectionsOf_comp, hh]
    change (j k).appLE U T hT ≫ sectionsOf e.hom = (j i).appLE U V hV
    simpa only [r, s, sectionsOf_resLE] using hsections

#print axioms descentChart
#print axioms descentBase
#print axioms descentBase_ι
#print axioms descentOpenCover
#print axioms descentBase_smooth
#print axioms descentReductionLeg
#print axioms descentReductionLeg_homOfLE
#print axioms descentReductionLeg_compatible
#print axioms descentReduction
#print axioms descentReduction_ι
#print axioms descentReduction_preimage
#print axioms descentReduction_pullback
#print axioms descentMarkedLift
#print axioms sectionsOf_resLE
#print axioms descentMarkedLift_realizes

end MarkedDescent

#print axioms liftedOpen
#print axioms reductionAlgHom
#print axioms overlapAlgEquiv
#print axioms adjustedSectionIso
#print axioms adjustedSectionIso_hom
#print axioms adjustedSectionIso_reduce
#print axioms adjustedSectionIso_overBase

theorem exists_realized_cocycle_of_vanishing_defect [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (e : A.Transitions) (z : (C).cycles 2) (hz : e.RepresentsDefect z)
    (hzero : ((C).homologyπ 2).hom z = 0) :
    ∃ (e' : A.Transitions) (L : MarkedSmoothLift f π), e'.IsCocycle ∧ e'.Realizes L := by
  obtain ⟨E, hE⟩ := exists_cocycle_of_vanishing_defect hπ hI e z hz hzero
  exact ⟨E.onSections, descentMarkedLift hπ hI E hE, hE, descentMarkedLift_realizes hπ hI E hE⟩

theorem exists_realized_twisted_cocycle [IsSeparated f]
    (hπ : Function.Surjective π) (hI : RingHom.ker π * RingHom.ker π = ⊥)
    (e : A.Transitions) (he : e.IsCocycle) (z : (C).cycles 1) :
    ∃ (e' : A.Transitions) (L : MarkedSmoothLift f π),
      e.ChangesBy e' z ∧ e'.IsCocycle ∧ e'.Realizes L := by
  obtain ⟨E, hE, hCocycle⟩ := exists_twisted_cocycle hπ hI e he z
  exact ⟨E.onSections, descentMarkedLift hπ hI E hCocycle, hE, hCocycle,
    descentMarkedLift_realizes hπ hI E hCocycle⟩

#print axioms exists_realized_cocycle_of_vanishing_defect
#print axioms exists_realized_twisted_cocycle

end AffineOverlaps
end HodgeLean.Foundations.Library.Families.AbelianDeformGluing.Support

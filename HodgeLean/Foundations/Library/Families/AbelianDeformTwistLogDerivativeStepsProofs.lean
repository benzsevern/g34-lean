module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoffDefs
import all HodgeLean.Foundations.Library.Families.AbelianDeformLineTwistProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationStabilizerProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformPolarisationFirstOrderFramesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsSupportAffine

/-! Proofs for the two logarithmic-derivative steps of piece 17c (piece A of unit 17c):
the class of a logarithmic-derivative 2-cycle depends only on the class of the derivation
1-cycle, and the closed-fibre logarithmic derivative of a line is represented by a cycle that
normalizes the reduced transition units of any cocycle whose glued sheaf pulls back to the
closed-fibre line. Public wrappers: `AbelianDeformTwistLogDerivativeSteps.lean`. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open Stacks.CategoryTheory.CechComplex (inter)

namespace HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff

open AbelianDeformCohomology (structureCech structureSections)
open AbelianDeformGluing (LiftAtlas MarkedSmoothLift derivationCech)
open AbelianDeformLine (idealCech)
open AbelianDeformLineTwist (LiftCover)
open AbelianDeformPolarisation (Lie TranslationCocycle epsilonSection tangentPoint)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "CD[" f ";" π ";" K "]" => derivationCech (f ≫ σ[π]) (RingHom.ker π) K
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

section LogDerivativeDescent

open Opposite
open scoped TensorProduct
open Stacks.CategoryTheory.CechComplex (interπ interMap inter_eq_iInf)
open Scheme.Modules.GlueOfCocycle (rO)
open AbelianDeformLine (idealPresheaf idealSections)

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom

variable {R' R : Type u} [CommRing R'] [CommRing R] {π : R' →+* R}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {K : X.OrderedAffineCover}
  {A : LiftAtlas π f K} {L : MarkedSmoothLift f π}

/-- The chart maps of a lift cover lie over the base. -/
private theorem sections_baseSection (B : LiftCover A L) {n : ℕ} (s : Fin n → K.ι) (a : Fin n)
    (r : Γ(Spec (CommRingCat.of R'), ⊤)) :
    (B.sections s a).hom ((L.g.appLE ⊤ (inter B.U s) le_top).hom r) =
      ((A.chart (s a)).lift.g.appLE ⊤
        ((A.chart (s a)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s a)⟩) le_top).hom r := by
  unfold LiftCover.sections
  exact (AbelianDeformLineTwist.appLE_comp_appLE_apply (B.chart (s a)) L.g ⊤ (inter B.U s) _ _ _
    r).trans (congrArg (fun φ : Γ(Spec (CommRingCat.of R'), ⊤) ⟶ Γ((A.chart (s a)).lift.Y,
        (A.chart (s a)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s a)⟩) => φ.hom r)
      (AbelianDeformLineTwist.appLE_congr_hom (B.overBase (s a)) _))

/-- The ideal coefficient of a lifted section does not depend on the chart that reads it. -/
private theorem sections_coeff_change (B : LiftCover A L)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {n : ℕ} (s : Fin (n + 1) → K.ι) (a b : Fin (n + 1)) (y : Γ(L.Y, inter B.U s))
    (v : letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U s)
      Γ(X, inter K.U s) ⊗[R'] RingHom.ker π)
    (hy : (B.sections s a).hom y =
      (A.idealSections (s a) (inter K.U s) (leOfHom (interπ K.U s a)) (hAff s)).coeff v) :
    (B.sections s b).hom y =
      (A.idealSections (s b) (inter K.U s) (leOfHom (interπ K.U s b)) (hAff s)).coeff v := by
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U s)
  let := sectionAlg (A.chart (s a)).lift.g
    ((A.chart (s a)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s a)⟩)
  let := sectionAlg (A.chart (s b)).lift.g
    ((A.chart (s b)).liftOpen ⟨inter K.U s, leOfHom (interπ K.U s b)⟩)
  let α := A.idealSections (s a) (inter K.U s) (leOfHom (interπ K.U s a)) (hAff s)
  let β := A.idealSections (s b) (inter K.U s) (leOfHom (interπ K.U s b)) (hAff s)
  suffices H : ∀ v, ∃ w : Γ(L.Y, inter B.U s),
      (B.sections s a).hom w = α.coeff v ∧ (B.sections s b).hom w = β.coeff v by
    obtain ⟨w, hwa, hwb⟩ := H v
    rw [AbelianDeformLineTwist.sections_injective B s a (hy.trans hwa.symm)]
    exact hwb
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul x t =>
    obtain ⟨z, rfl⟩ := α.surj x
    let w := (AbelianDeformLineTwist.sectionsIso B s a).inv.hom z
    have hw : (B.sections s a).hom w = z :=
      ConcreteCategory.congr_hom (AbelianDeformLineTwist.sectionsIso B s a).inv_hom_id z
    have hr : ((A.chart (s b)).reduce (leOfHom (interπ K.U s b))).hom ((B.sections s b).hom w) =
        ((A.chart (s a)).reduce (leOfHom (interπ K.U s a))).hom z := by
      rw [← hw, AbelianDeformLineTwist.sections_reduce_apply,
        AbelianDeformLineTwist.sections_reduce_apply]
    let r := (Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom t.val
    refine ⟨w * (L.g.appLE ⊤ (inter B.U s) le_top).hom r, ?_, ?_⟩
    · rw [map_mul, hw, sections_baseSection, α.coeff_tmul]
      rfl
    · rw [map_mul, sections_baseSection, ← hr, β.coeff_tmul]
      rfl
  | add v v' hv hv' =>
    obtain ⟨w, h1, h2⟩ := hv
    obtain ⟨w', h1', h2'⟩ := hv'
    exact ⟨w + w', by rw [map_add, map_add, h1, h1'], by rw [map_add, map_add, h2, h2']⟩

/-- A lifted section with a known chart coefficient restricts to the coefficient of the
restricted tensor in the chart of the first index; no transition data is needed. -/
private theorem sections_restrict_coeff_of_chart (B : LiftCover A L)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {m m' : ℕ} (s : Fin (m + 1) → K.ι) (φ : Fin (m' + 1) → Fin (m + 1))
    (y : Γ(L.Y, inter B.U (s ∘ φ)))
    (v : letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U (s ∘ φ))
      Γ(X, inter K.U (s ∘ φ)) ⊗[R'] RingHom.ker π)
    (hy : (B.sections (s ∘ φ) 0).hom y =
      (A.idealSections ((s ∘ φ) 0) (inter K.U (s ∘ φ)) (leOfHom (interπ K.U (s ∘ φ) 0))
        (hAff (s ∘ φ))).coeff v) :
    (B.sections s 0).hom (rO (interMap B.U s φ).le y) =
      (A.idealSections (s 0) (inter K.U s) (leOfHom (interπ K.U s 0)) (hAff s)).coeff
        (AbelianDeformGluing.restrictIdealCoefficient (f ≫ Spec.map (CommRingCat.ofHom π))
          (RingHom.ker π) (interMap K.U s φ).le v) := by
  have h1 := AbelianDeformLineTwist.sections_restrict_apply B s φ 0 y
  have h2 := AbelianDeformLineTwist.coeff_restrict B hAff s φ 0 v
  refine sections_coeff_change B hAff s (φ 0) 0 _ _ ?_
  rw [← h1, hy, h2]

/-- The derivation of a degree-zero cochain on an affine open below its chart. -/
private noncomputable abbrev Deta
    (η : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).X 0)
    (t : Fin 1 → K.ι) (W : X.Opens) (h : W ≤ inter K.U t) (hW : IsAffineOpen W) :
    AbelianDeformGluing.derivationsAt (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) W :=
  ((cechπ K.U (AbelianDeformGluing.derivationPresheaf (f ≫ Spec.map (CommRingCat.ofHom π))
      (RingHom.ker π)) 0 t).hom η).val ⟨W, h, hW⟩

private theorem Deta_congr
    (η : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).X 0)
    {t t' : Fin 1 → K.ι} (ht : t = t') (W : X.Opens) (h : W ≤ inter K.U t)
    (h' : W ≤ inter K.U t') (hW : IsAffineOpen W) : Deta η t W h hW = Deta η t' W h' hW := by
  subst ht
  rfl

private theorem Deta_restrict
    (η : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).X 0)
    (t : Fin 1 → K.ι) {V W : X.Opens} (e : V ≤ W) (h : W ≤ inter K.U t) (hW : IsAffineOpen W)
    (hV : IsAffineOpen V) (x : Γ(X, W)) :
    AbelianDeformGluing.restrictIdealCoefficient (f ≫ Spec.map (CommRingCat.ofHom π))
        (RingHom.ker π) e (Deta η t W h hW x) =
      Deta η t V (e.trans h) hV (sectionRes (f ≫ Spec.map (CommRingCat.ofHom π)) e x) :=
  ((cechπ K.U (AbelianDeformGluing.derivationPresheaf (f ≫ Spec.map (CommRingCat.ofHom π))
      (RingHom.ker π)) 0 t).hom η).property ⟨V, e.trans h, hV⟩ ⟨W, h, hW⟩ e x

private theorem inter_le_chart (U : K.ι → X.Opens) {m : ℕ} (s : Fin m → K.ι) (a : Fin m) :
    inter U s ≤ U (s a) :=
  leOfHom (interπ U s a)

private theorem inter_le_single (U : K.ι → X.Opens) {m : ℕ} (s : Fin m → K.ι) (a : Fin m) :
    inter U s ≤ inter U (fun _ : Fin 1 => s a) := by
  rw [inter_eq_iInf U (fun _ : Fin 1 => s a)]
  exact le_iInf fun _ => leOfHom (interπ U s a)

/-- The logarithmic derivative of a transition unit along the degree-zero cochain of its first
index. -/
private noncomputable def etaCoeff
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    (η : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).X 0)
    (g : Scheme.Modules.UnitCocycle K.U) (t : Fin 2 → K.ι) :
    letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U t)
    Γ(X, inter K.U t) ⊗[R'] RingHom.ker π :=
  letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U t)
  Ring.inverse (rO (AbelianDeformLineTwist.inter_le_inf K.U t 0 1) (g.u (t 0) (t 1))) •
    Deta η (fun _ => t 0) (inter K.U t) (inter_le_single K.U t 0) (hAff t)
      (rO (AbelianDeformLineTwist.inter_le_inf K.U t 0 1) (g.u (t 0) (t 1)))

private theorem rIC_etaCoeff
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    (η : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).X 0)
    (g : Scheme.Modules.UnitCocycle K.U) (t : Fin 2 → K.ι) {W : X.Opens}
    (hW : W ≤ inter K.U t) (hWa : IsAffineOpen W) :
    letI := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) W
    AbelianDeformGluing.restrictIdealCoefficient (f ≫ Spec.map (CommRingCat.ofHom π))
        (RingHom.ker π) hW (etaCoeff hAff η g t) =
      Ring.inverse
          (rO (hW.trans (AbelianDeformLineTwist.inter_le_inf K.U t 0 1)) (g.u (t 0) (t 1))) •
        Deta η (fun _ => t 0) W (hW.trans (inter_le_single K.U t 0)) hWa
          (rO (hW.trans (AbelianDeformLineTwist.inter_le_inf K.U t 0 1)) (g.u (t 0) (t 1))) := by
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) W
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) (inter K.U t)
  have hu : IsUnit (rO (AbelianDeformLineTwist.inter_le_inf K.U t 0 1) (g.u (t 0) (t 1))) :=
    (g.isUnit (t 0) (t 1)).map _
  unfold etaCoeff
  rw [AbelianDeformLineTwist.rIC_smul, Deta_restrict η _ hW _ _ hWa]
  have hres : ∀ y : Γ(X, inter K.U t),
      sectionRes (f ≫ Spec.map (CommRingCat.ofHom π)) hW y = rO hW y := fun _ => rfl
  rw [hres, hres, AbelianDeformLineTwist.map_ringInverse _ hu,
    Scheme.Modules.GlueOfCocycle.rO_rO]

private theorem sum_fin_two_signs {M : Type*} [AddCommGroup M] (a : Fin 2 → M) :
    ∑ k : Fin 2, (-1 : ℤ) ^ (k : ℕ) • a k = a 0 - a 1 := by
  rw [Fin.sum_univ_two]
  change (1 : ℤ) • a 0 + (-1 : ℤ) • a 1 = _
  rw [one_zsmul, neg_one_zsmul, sub_eq_add_neg]

/-- On an affine open of a double intersection, the difference of two derivation 1-cycles
whose difference is the coboundary of `η` is the difference of the two charts of `η`. -/
private theorem Dz_sub_eq_Deta
    (ξ ξ' : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).cycles 1)
    (η : (derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).X 0)
    (hη : ((derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).d 0 1).hom η =
      ((derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K).iCycles 1).hom
        (ξ - ξ'))
    (t : Fin 2 → K.ι) {W : X.Opens} (h : W ≤ inter K.U t) (hW : IsAffineOpen W) (x : Γ(X, W)) :
    AbelianDeformLineTwist.Dz ξ t W h hW x - AbelianDeformLineTwist.Dz ξ' t W h hW x =
      Deta η (fun _ => t 1) W (h.trans (inter_le_single K.U t 1)) hW x -
        Deta η (fun _ => t 0) W (h.trans (inter_le_single K.U t 0)) hW x := by
  let Pd := AbelianDeformGluing.derivationPresheaf (f ≫ Spec.map (CommRingCat.ofHom π))
    (RingHom.ker π)
  let Cd := derivationCech (f ≫ Spec.map (CommRingCat.ofHom π)) (RingHom.ker π) K
  let := sectionAlg (f ≫ Spec.map (CommRingCat.ofHom π)) W
  let ev : Pd.obj (op (inter K.U t)) →+ Γ(X, W) ⊗[R'] RingHom.ker π :=
    { toFun := fun D => D.val ⟨W, h, hW⟩ x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hd : (cechπ K.U Pd 1 t).hom ((Cd.iCycles 1).hom (ξ - ξ')) =
      ∑ k : Fin 2, (-1 : ℤ) ^ (k : ℕ) •
        (Pd.map (interMap K.U t k.succAbove).op).hom ((cechπ K.U Pd 0 (t ∘ k.succAbove)).hom η) :=
    (congrArg (cechπ K.U Pd 1 t).hom hη).symm.trans
      (AbelianDeformLineTwist.cech_d_apply K.U Pd 0 η t)
  have h1 := congrArg ev hd
  rw [map_sum] at h1
  simp only [map_zsmul] at h1
  rw [sum_fin_two_signs] at h1
  simp only [map_sub] at h1
  have e0 : ev ((Pd.map (interMap K.U t (Fin.succAbove 0)).op).hom
      ((cechπ K.U Pd 0 (t ∘ Fin.succAbove 0)).hom η)) =
      Deta η (fun _ => t 1) W (h.trans (inter_le_single K.U t 1)) hW x :=
    congrArg (fun D => D x) (Deta_congr η (t := t ∘ Fin.succAbove 0)
      (by funext j; fin_cases j; rfl) W
      (h.trans (interMap K.U t (Fin.succAbove 0)).le) _ hW)
  have e1 : ev ((Pd.map (interMap K.U t (Fin.succAbove 1)).op).hom
      ((cechπ K.U Pd 0 (t ∘ Fin.succAbove 1)).hom η)) =
      Deta η (fun _ => t 0) W (h.trans (inter_le_single K.U t 0)) hW x :=
    congrArg (fun D => D x) (Deta_congr η (t := t ∘ Fin.succAbove 1)
      (by funext j; fin_cases j; rfl) W
      (h.trans (interMap K.U t (Fin.succAbove 1)).le) _ hW)
  rw [e0, e1] at h1
  exact h1

end LogDerivativeDescent

theorem logDerivative_homology_eq_of_homology_eq_aux
    {R' R : Type u} [CommRing R'] [CommRing R]
    (π : R' →+* R) (hsq : RingHom.ker π * RingHom.ker π = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    {K : X.OrderedAffineCover} (A : LiftAtlas π f K)
    (hAff : ∀ {n : ℕ} (s : Fin (n + 1) → K.ι), IsAffineOpen (inter K.U s))
    {L : MarkedSmoothLift f π} (B : LiftCover A L)
    (g : Scheme.Modules.UnitCocycle K.U)
    (ξ ξ' : CD[f; π; K].cycles 1) (δ δ' : (idealCech L.reduction B.cover).cycles 2)
    (hδ : B.RepresentsLogDerivative (fun s => hAff s) g ξ δ)
    (hδ' : B.RepresentsLogDerivative (fun s => hAff s) g ξ' δ')
    (hξ : (CD[f; π; K].homologyπ 1).hom ξ = (CD[f; π; K].homologyπ 1).hom ξ') :
    ((idealCech L.reduction B.cover).homologyπ 2).hom δ =
      ((idealCech L.reduction B.cover).homologyπ 2).hom δ' := by
  -- `hsq` is not needed: `IdealSections.coeff_tmul` already makes the ideal coefficient of a
  -- lifted section independent of the chart that reads it (`sections_coeff_change`).
  clear hsq
  let p := f ≫ σ[π]
  let P := AbelianDeformLine.idealPresheaf L.reduction
  let C := idealCech L.reduction B.cover
  let Cd := CD[f; π; K]
  obtain ⟨η, hη⟩ := AbelianDeformPolarisationStabilizerProofs.exists_d_eq_of_homologyπ_eq_zero
    Cd (ξ - ξ') (by rw [map_sub, hξ, sub_self])
  let coeffAt (t : Fin 2 → K.ι) :=
    (A.idealSections (t 0) (inter K.U t) (inter_le_chart K.U t 0) (hAff t)).coeff
      (etaCoeff hAff η g t)
  let v : ∀ t : Fin 2 → K.ι, P.obj (Opposite.op (inter B.U t)) := fun t =>
    ⟨(AbelianDeformLineTwist.sectionsIso B t 0).inv.hom (coeffAt t),
      AbelianDeformLineTwist.coeff_mem_ideal B hAff t _⟩
  have hv (t : Fin 2 → K.ι) : (B.sections t 0).hom (v t).val = coeffAt t :=
    ConcreteCategory.congr_hom (AbelianDeformLineTwist.sectionsIso B t 0).inv_hom_id (coeffAt t)
  let e : C.X 1 := AbelianDeformLineTwist.cechElem B.U P v
  rw [← sub_eq_zero, ← map_sub]
  refine AbelianDeformLineTwist.homologyπ_eq_zero_of_d C 1 2 (x := e) ?_
  apply AbelianDeformLineTwist.cech_ext B.U P
  intro s
  change (cechπ B.U P 2 s).hom ((C.iCycles 2).hom (δ - δ')) =
    (cechπ B.U P (1 + 1) s).hom ((((cechComplexFunctor B.U).obj P).d 1 (1 + 1)).hom e)
  rw [AbelianDeformLineTwist.cech_d_apply]
  simp only [AbelianDeformLineTwist.π_cechElem]
  apply Subtype.ext
  apply AbelianDeformLineTwist.sections_injective B s 0
  let Ψ : P.obj (Opposite.op (inter B.U s)) →+ A.ring (s 0) (inter_le_chart K.U s 0) :=
    { toFun := fun y => (B.sections s 0).hom y.val
      map_zero' := map_zero _
      map_add' := fun y y' => map_add _ y.val y'.val }
  change Ψ _ = Ψ _
  rw [map_sum]
  simp only [map_zsmul]
  rw [AbelianDeformLineTwist.sum_fin_three_signs]
  have hface (k : Fin 3) :
      Ψ ((P.map (Stacks.CategoryTheory.CechComplex.interMap B.U s k.succAbove).op).hom
          (v (s ∘ k.succAbove))) =
        (A.idealSections (s 0) (inter K.U s) (inter_le_chart K.U s 0) (hAff s)).coeff
          (AbelianDeformGluing.restrictIdealCoefficient p (RingHom.ker π)
            (Stacks.CategoryTheory.CechComplex.interMap K.U s k.succAbove).le
            (etaCoeff hAff η g (s ∘ k.succAbove))) :=
    sections_restrict_coeff_of_chart B hAff s k.succAbove (v (s ∘ k.succAbove)).val _
      (hv (s ∘ k.succAbove))
  rw [hface 0, hface 1, hface 2, ← map_sub, ← map_add]
  have h1 := hδ s
  have h2 := hδ' s
  dsimp only at h1 h2
  have hL : Ψ ((cechπ B.U P 2 s).hom ((C.iCycles 2).hom (δ - δ'))) =
      Ψ ((cechπ B.U P 2 s).hom ((C.iCycles 2).hom δ)) -
        Ψ ((cechπ B.U P 2 s).hom ((C.iCycles 2).hom δ')) :=
    (congrArg (fun y => Ψ ((cechπ B.U P 2 s).hom y)) (map_sub (C.iCycles 2).hom δ δ')).trans
      ((congrArg Ψ (map_sub (cechπ B.U P 2 s).hom _ _)).trans (map_sub Ψ _ _))
  rw [hL]
  refine (congrArg₂ (· - ·) h1 h2).trans ?_
  rw [← map_sub]
  refine congrArg
    (A.idealSections (s 0) (inter K.U s) (inter_le_chart K.U s 0) (hAff s)).coeff ?_
  let := Scheme.TwoAffineOpenCover.algebraOfHom p (inter K.U s)
  rw [rIC_etaCoeff hAff η g _ _ (hAff s), rIC_etaCoeff hAff η g _ _ (hAff s),
    rIC_etaCoeff hAff η g _ _ (hAff s)]
  have hW : inter K.U s ≤ inter K.U (fun a : Fin 2 => s a.castSucc) :=
    AbelianDeformLineTwist.inter_le_tail K.U s
  let D₀ := Deta η (fun _ => s 0) (inter K.U s) (inter_le_single K.U s 0) (hAff s)
  let D₁ := Deta η (fun _ => s 1) (inter K.U s) (inter_le_single K.U s 1) (hAff s)
  let a := Scheme.Modules.GlueOfCocycle.rO (AbelianDeformLineTwist.inter_le_inf K.U s 0 1)
    (g.u (s 0) (s 1))
  let b := Scheme.Modules.GlueOfCocycle.rO (AbelianDeformLineTwist.inter_le_inf K.U s 1 2)
    (g.u (s 1) (s 2))
  let c := Scheme.Modules.GlueOfCocycle.rO (AbelianDeformLineTwist.inter_le_inf K.U s 0 2)
    (g.u (s 0) (s 2))
  have hdiff := Dz_sub_eq_Deta ξ ξ' η hη (fun a : Fin 2 => s a.castSucc) hW (hAff s) b
  have hcoc : a * b = c := g.cocycle_le (s 0) (s 1) (s 2) _ _ _
  have ha : IsUnit a := (g.isUnit (s 0) (s 1)).map _
  have hb : IsUnit b := (g.isUnit (s 1) (s 2)).map _
  have hmul := AbelianDeformLineTwist.logDeriv_mul D₀ ha hb
  rw [hcoc] at hmul
  have key : Ring.inverse b • AbelianDeformLineTwist.Dz ξ (fun a : Fin 2 => s a.castSucc)
        (inter K.U s) hW (hAff s) b -
      Ring.inverse b • AbelianDeformLineTwist.Dz ξ' (fun a : Fin 2 => s a.castSucc)
        (inter K.U s) hW (hAff s) b =
      Ring.inverse b • D₁ b - Ring.inverse c • D₀ c + Ring.inverse a • D₀ a := by
    rw [← smul_sub, hdiff, hmul, smul_sub]
    abel
  exact key

section ReducedRepresentative

open Opposite
open Stacks.CategoryTheory.CechComplex (interπ)
open Scheme.Modules.GlueOfCocycle (rO)

/-- Adding the Čech coboundary of a 0-cochain `γ` to a degree-one cycle keeps its class and adds
`γ (ij 1) - γ (ij 0)` to each component. -/
private theorem exists_cycles_components_add {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) {K : X.left.OrderedAffineCover}
    (a : (structureCech X K).cycles 1) (γ : ∀ i, Γ(X.left, K.U i)) :
    ∃ c : (structureCech X K).cycles 1,
      ((structureCech X K).homologyπ 1).hom c = ((structureCech X K).homologyπ 1).hom a ∧
      ∀ ij : Fin 2 → K.ι,
        (cechπ K.U (structureSections X) 1 ij).hom (((structureCech X K).iCycles 1).hom c) =
          HAdd.hAdd (α := Γ(X.left, inter K.U ij)) (β := Γ(X.left, inter K.U ij))
            ((cechπ K.U (structureSections X) 1 ij).hom (((structureCech X K).iCycles 1).hom a))
            (rO (leOfHom (interπ K.U ij 1)) (γ (ij 1)) -
              rO (leOfHom (interπ K.U ij 0)) (γ (ij 0))) := by
  let F := structureSections X
  let g : ∀ x : Fin 1 → K.ι, ModuleCat.of k k ⟶ F.obj (Opposite.op (inter K.U x)) := fun x =>
    ModuleCat.ofHom (X := k) (Y := ↑(F.obj (Opposite.op (inter K.U x))))
      (LinearMap.toSpanSingleton k (↑(F.obj (Opposite.op (inter K.U x))))
      ((F.map (interπ K.U x 0).op).hom (γ (x 0))))
  let c : (structureCech X K).X 0 := (Stacks.CategoryTheory.CechComplex.lift K.U F g).hom 1
  have hc : ∀ x : Fin 1 → K.ι, (cechπ K.U F 0 x).hom c =
      (F.map (interπ K.U x 0).op).hom (γ (x 0)) := fun x =>
    (ConcreteCategory.congr_hom (Stacks.CategoryTheory.CechComplex.lift_comp_π K.U F g x)
      (1 : k)).trans (LinearMap.toSpanSingleton_apply_one k
        (↑(F.obj (Opposite.op (inter K.U x)))) _)
  have hres : ∀ {U₁ U₂ U₃ : X.left.Opens} (f₁ : U₂ ⟶ U₁) (f₂ : U₃ ⟶ U₂) (h₃ : U₃ ≤ U₁)
      (s : Γ(X.left, U₁)),
      ((F.map f₂.op).hom ((F.map f₁.op).hom s) : Γ(X.left, U₃)) = rO h₃ s :=
    fun {U₁ U₂ U₃} f₁ f₂ h₃ s => by
      change (X.left.presheaf.map (homOfLE (leOfHom f₂)).op).hom
        ((X.left.presheaf.map (homOfLE (leOfHom f₁)).op).hom s) = _
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
  have hd : ∀ y : Fin 2 → K.ι,
      ((cechπ K.U F 1 y).hom (((structureCech X K).d 0 1).hom c) : Γ(X.left, inter K.U y)) =
        rO (leOfHom (interπ K.U y 1)) (γ (y 1)) - rO (leOfHom (interπ K.U y 0)) (γ (y 0)) := by
    intro y
    have e1 : ((cechπ K.U F 1 y).hom (((structureCech X K).d 0 1).hom c) :
          Γ(X.left, inter K.U y)) =
        (F.map (Stacks.CategoryTheory.CechComplex.interMap K.U y fun _ ↦ 1).op).hom
            ((cechπ K.U F 0 (fun _ ↦ y 1)).hom c) -
          (F.map (Stacks.CategoryTheory.CechComplex.interMap K.U y fun _ ↦ 0).op).hom
            ((cechπ K.U F 0 (fun _ ↦ y 0)).hom c) :=
      ConcreteCategory.congr_hom (Stacks.CategoryTheory.CechComplex.d_zero_comp_π K.U F y) c
    rw [e1, hc, hc, hres _ _ (leOfHom (interπ K.U y 1)), hres _ _ (leOfHom (interπ K.U y 0))]
    rfl
  refine ⟨a + ((structureCech X K).toCycles 0 1).hom c, ?_, fun ij => ?_⟩
  · have hu : ((structureCech X K).homologyπ 1).hom
        (((structureCech X K).toCycles 0 1).hom c) = 0 :=
      ConcreteCategory.congr_hom ((structureCech X K).toCycles_comp_homologyπ (i := 0) (j := 1)) c
    rw [map_add, hu, add_zero]
  · have he : ((structureCech X K).iCycles 1).hom (((structureCech X K).toCycles 0 1).hom c) =
        ((structureCech X K).d 0 1).hom c :=
      ConcreteCategory.congr_hom ((structureCech X K).toCycles_i 0 1) c
    rw [map_add, he, map_add]
    exact congrArg (_ + ·) (hd ij)

/-- Restriction commutes with the comorphism `appLE`. -/
private theorem appLE_rO_apply {A B : Scheme.{u}} (φ : A ⟶ B) {W V : B.Opens} (hVW : V ≤ W)
    {W' V' : A.Opens} (hV'W' : V' ≤ W') (hW : W' ≤ φ ⁻¹ᵁ W) (hV : V' ≤ φ ⁻¹ᵁ V)
    (x : Γ(B, W)) :
    (φ.appLE V V' hV).hom (rO hVW x) = rO hV'W' ((φ.appLE W W' hW).hom x) := by
  change (B.presheaf.map (homOfLE hVW).op ≫ φ.appLE V V' hV).hom x =
    (φ.appLE W W' hW ≫ A.presheaf.map (homOfLE hV'W').op).hom x
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- The first-order translation formula of a chart, restricted to a smaller open. -/
private theorem translate_rO_eq {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    (G : RelativeGroupLaw k X.hom) (v : Lie X G) {W V : X.left.Opens} (hVW : V ≤ W)
    {δ : Γ(X.left, W) → Γ(X.left, W)}
    (hδ : AbelianDeformInvariantDifferentials.IsTranslationDerivative X G v W δ)
    (hV : pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ V ≤
      G.mulRight (SquareZero.toBase k k)
        ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩ ⁻¹ᵁ V)
    (x : Γ(X.left, W)) :
    ((G.mulRight (SquareZero.toBase k k)
        ⟨(tangentPoint X G v).val, (tangentPoint X G v).property.1⟩).appLE V
        (pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ V) hV).hom (rO hVW x) =
      ((pullback.fst X.hom (SquareZero.toBase k k)).app V).hom (rO hVW x) +
        epsilonSection X (pullback.fst X.hom (SquareZero.toBase k k) ⁻¹ᵁ V) *
          ((pullback.fst X.hom (SquareZero.toBase k k)).app V).hom (rO hVW (δ x)) := by
  obtain ⟨hW, hx⟩ := hδ
  rw [appLE_rO_apply _ hVW ((pullback.fst X.hom (SquareZero.toBase k k)).preimage_mono hVW) hW,
    hx x]
  exact DualNumberThickening.res_fst_app_add_epsilon_mul X hVW x (δ x)

open AbelianDeformPolarisation in
/-- Frames of the closed-fibre glued line of `g₀` and of the pulled-back glued line of `g`
differ by units `h i` on each chart; on an overlap these units relate the two transition
functions. -/
private theorem exists_units_reduction_eq {k R : Type u} [Field k] [CommRing R] {ρ : R →+* k}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)} {j : X ⟶ X}
    {K : X.OrderedAffineCover} (P : TwistClosedFibre ρ f j K)
    (g : Scheme.Modules.UnitCocycle K.U) (g₀ : Scheme.Modules.UnitCocycle P.cover.U)
    (hg₀ : Nonempty (Scheme.Modules.glueOfCocycle g₀ ≅
      (Scheme.Modules.pullback P.reduction).obj (Scheme.Modules.glueOfCocycle g))) :
    ∃ h : ∀ i, Γ(P.fibre.left, P.cover.U i), (∀ i, IsUnit (h i)) ∧
      ∀ (t : Fin 2 → P.cover.ι)
        (hle : inter P.cover.U t ≤
          P.reduction ⁻¹ᵁ (K.U (P.index (t 0)) ⊓ K.U (P.index (t 1)))),
        (P.reduction.appLE _ (inter P.cover.U t) hle).hom (g.u (P.index (t 0)) (P.index (t 1))) *
            rO (leOfHom (interπ P.cover.U t 0)) (h (t 0)) =
          rO (le_inf (leOfHom (interπ P.cover.U t 0)) (leOfHom (interπ P.cover.U t 1)))
              (g₀.u (t 0) (t 1)) * rO (leOfHom (interπ P.cover.U t 1)) (h (t 1)) := by
  obtain ⟨φ, -⟩ := Scheme.Modules.exists_pullback_glueOfCocycle_iso P.reduction K.iSup_eq_top g
  let e := hg₀.some ≪≫ φ
  let M := Scheme.Modules.glueOfCocycle g₀
  let N := Scheme.Modules.glueOfCocycle (g.comap P.reduction)
  let n : ∀ i, Γ(M, P.cover.U i) := fun i => e.inv.app (P.cover.U i)
    (N.presheaf.map (homOfLE (P.preimage i).le).op
      (Scheme.Modules.glueFrame (g.comap P.reduction) (P.index i)))
  have hn : ∀ i, Scheme.Modules.IsFrameOn (n i) (P.cover.U i) := fun i =>
    (((Scheme.Modules.isFrameOn_glueFrame (g.comap P.reduction) (P.index i)).map
      (homOfLE (P.preimage i).le)).mono (P.preimage i).le).map_iso e.symm
  choose l hlu hl using fun i =>
    AbelianDeformPolarisationFirstOrderFramesProofs.exists_isUnit_smul_eq_of_isFrameOn
      (Scheme.Modules.isFrameOn_glueFrame g₀ i) (hn i)
  refine ⟨l, hlu, fun t hle => ?_⟩
  have h0 : inter P.cover.U t ≤ P.cover.U (t 0) := leOfHom (interπ P.cover.U t 0)
  have h1 : inter P.cover.U t ≤ P.cover.U (t 1) := leOfHom (interπ P.cover.U t 1)
  have h01 : inter P.cover.U t ≤ P.cover.U (t 0) ⊓ P.cover.U (t 1) := le_inf h0 h1
  have hhle : inter P.cover.U t ≤ P.reduction ⁻¹ᵁ K.U (P.index (t 0)) ⊓
      P.reduction ⁻¹ᵁ K.U (P.index (t 1)) :=
    le_inf (hle.trans (P.reduction.preimage_mono inf_le_left))
      (hle.trans (P.reduction.preimage_mono inf_le_right))
  have hm : M.presheaf.map (homOfLE h1).op (Scheme.Modules.glueFrame g₀ (t 1)) =
      rO h01 (g₀.u (t 0) (t 1)) •
        M.presheaf.map (homOfLE h0).op (Scheme.Modules.glueFrame g₀ (t 0)) := by
    have hh := congrArg (M.presheaf.map (homOfLE h01).op)
      (Scheme.Modules.map_glueFrame_eq_smul g₀ (t 0) (t 1))
    rw [Scheme.Modules.map_smul, AbelianDeformPolarisationStabilizerProofs.modules_map_map,
      AbelianDeformPolarisationStabilizerProofs.modules_map_map] at hh
    exact hh
  have hnf : N.presheaf.map (homOfLE (h1.trans (P.preimage (t 1)).le)).op
        (Scheme.Modules.glueFrame (g.comap P.reduction) (P.index (t 1))) =
      (P.reduction.appLE _ (inter P.cover.U t) hle).hom (g.u (P.index (t 0)) (P.index (t 1))) •
        N.presheaf.map (homOfLE (h0.trans (P.preimage (t 0)).le)).op
          (Scheme.Modules.glueFrame (g.comap P.reduction) (P.index (t 0))) := by
    have hh := congrArg (N.presheaf.map (homOfLE hhle).op)
      (Scheme.Modules.map_glueFrame_eq_smul (g.comap P.reduction) (P.index (t 0))
        (P.index (t 1)))
    rw [Scheme.Modules.map_smul, AbelianDeformPolarisationStabilizerProofs.modules_map_map,
      AbelianDeformPolarisationStabilizerProofs.modules_map_map] at hh
    exact hh
  have hnat : ∀ {A B : P.fibre.left.Opens} (hBA : B ≤ A) (s : Γ(N, A)),
      M.presheaf.map (homOfLE hBA).op (e.inv.app A s) =
        e.inv.app B (N.presheaf.map (homOfLE hBA).op s) := fun {A B} hBA s =>
    (congrFun (congrArg (fun f => (ConcreteCategory.hom f : Γ(N, A) → Γ(M, B)))
      ((e.inv.mapPresheaf).naturality (homOfLE hBA).op)) s).symm
  have hnV : M.presheaf.map (homOfLE h1).op (n (t 1)) =
      (P.reduction.appLE _ (inter P.cover.U t) hle).hom (g.u (P.index (t 0)) (P.index (t 1))) •
        M.presheaf.map (homOfLE h0).op (n (t 0)) := by
    change M.presheaf.map (homOfLE h1).op (e.inv.app _ _) =
      _ • M.presheaf.map (homOfLE h0).op (e.inv.app _ _)
    rw [hnat, hnat, AbelianDeformPolarisationStabilizerProofs.modules_map_map,
      AbelianDeformPolarisationStabilizerProofs.modules_map_map, hnf,
      Scheme.Modules.Hom.app_smul]
  have hl1 := congrArg (M.presheaf.map (homOfLE h1).op) (hl (t 1))
  have hl0 := congrArg (M.presheaf.map (homOfLE h0).op) (hl (t 0))
  rw [Scheme.Modules.map_smul] at hl1 hl0
  rw [hnV, hl0, hm, smul_smul, smul_smul] at hl1
  exact (((Scheme.Modules.isFrameOn_glueFrame g₀ (t 0)) h0 h0).1 hl1).trans (mul_comm _ _)

/-- The dual-number identity behind the reduced representative: units with first-order parts
`a`, `b` on the two charts move the translation coefficient `c` of `u₀` to `c + (b - a)`
for `u`. -/
private theorem descent_ring_identity {A : Type*} [CommRing A] (E t u u₀ h hi h₁ a b c d : A)
    (hE : E * E = 0) (hI : hi * h = 1)
    (H₁ : t * (h + E * (h * a)) = (1 + E * c) * u₀ * (h₁ + E * (h₁ * b)))
    (H₂ : u * h = u₀ * h₁) (hd : d = c + (b - a)) :
    t = (1 + E * d) * u := by
  subst hd
  linear_combination (1 - E * a) * hi * H₁ -
    (t - (1 - E * a) * (1 + E * c) * (1 + E * b) * u) * hI +
    (t * hi * h * a ^ 2 + (b * c - a * b - a * c - E * a * b * c) * u) * hE -
    (1 - E * a) * (1 + E * c) * (1 + E * b) * hi * H₂

end ReducedRepresentative

theorem exists_reduced_logDerivative_cycle_aux
    {k R : Type u} [Field k] [CommRing R] (ρ : R →+* k)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) (j : X ⟶ X)
    {K : X.OrderedAffineCover} (P : TwistClosedFibre ρ f j K)
    (g : Scheme.Modules.UnitCocycle K.U) (g₀ : Scheme.Modules.UnitCocycle P.cover.U)
    (hg₀ : Nonempty (Scheme.Modules.glueOfCocycle g₀ ≅
      (Scheme.Modules.pullback P.reduction).obj (Scheme.Modules.glueOfCocycle g)))
    (C : TranslationCocycle P.fibre P.group g₀) (v : Lie P.fibre P.group) :
    ∃ c : (structureCech P.fibre P.cover).cycles 1,
      ((structureCech P.fibre P.cover).homologyπ 1).hom c = C.onH v ∧
      (∀ (t : Fin 2 → P.cover.ι)
          (hle : inter P.cover.U t ≤
            P.reduction ⁻¹ᵁ (K.U (P.index (t 0)) ⊓ K.U (P.index (t 1)))),
          (let pv := tangentPoint P.fibre P.group v
           let proj := pullback.fst P.fibre.hom (SquareZero.toBase k k)
           let tr := P.group.mulRight (SquareZero.toBase k k) ⟨pv.val, pv.property.1⟩
           let U₀ := inter P.cover.U t
           let unit := (P.reduction.appLE _ U₀ hle).hom (g.u (P.index (t 0)) (P.index (t 1)))
           let c₀ := (cechπ P.cover.U (structureSections P.fibre) 1 t).hom
              (((structureCech P.fibre P.cover).iCycles 1).hom c)
           (tr.appLE U₀ (proj ⁻¹ᵁ U₀) (le_of_eq (C.opens_eq v U₀))).hom unit =
              (1 + epsilonSection P.fibre (proj ⁻¹ᵁ U₀) * (proj.app U₀).hom c₀) *
                (proj.app U₀).hom unit)) := by
  obtain ⟨l, hlu, hl⟩ := exists_units_reduction_eq P g g₀ hg₀
  have hδ : ∀ i, ∃ δ : Γ(P.fibre.left, P.cover.U i) → Γ(P.fibre.left, P.cover.U i),
      AbelianDeformInvariantDifferentials.IsTranslationDerivative P.fibre P.group v
        (P.cover.U i) δ := fun i =>
    ⟨_, AbelianDeformInvariantDifferentialsSupportAffine.isTranslationDerivative_transDeriv
      P.fibre P.group v (P.cover.U i) (P.cover.isAffineOpen i)⟩
  choose δ hδ using hδ
  obtain ⟨a, hla⟩ : ∃ a : ∀ i, Γ(P.fibre.left, P.cover.U i), ∀ i, δ i (l i) = l i * a i :=
    ⟨fun i => ↑(hlu i).unit⁻¹ * δ i (l i), fun i => by
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩
  obtain ⟨c, hcπ, hcomp⟩ := exists_cycles_components_add P.fibre (C.cycles v) a
  refine ⟨c, hcπ, fun t hle => ?_⟩
  have h0 : inter P.cover.U t ≤ P.cover.U (t 0) :=
    leOfHom (Stacks.CategoryTheory.CechComplex.interπ P.cover.U t 0)
  have h1 : inter P.cover.U t ≤ P.cover.U (t 1) :=
    leOfHom (Stacks.CategoryTheory.CechComplex.interπ P.cover.U t 1)
  have hV : pullback.fst P.fibre.hom (SquareZero.toBase k k) ⁻¹ᵁ inter P.cover.U t ≤
      P.group.mulRight (SquareZero.toBase k k) ⟨(tangentPoint P.fibre P.group v).val,
        (tangentPoint P.fibre P.group v).property.1⟩ ⁻¹ᵁ inter P.cover.U t :=
    le_of_eq (C.opens_eq v _)
  have hT0 := translate_rO_eq P.fibre P.group v h0 (hδ (t 0)) hV (l (t 0))
  have hT1 := translate_rO_eq P.fibre P.group v h1 (hδ (t 1)) hV (l (t 1))
  rw [hla, map_mul, map_mul] at hT0 hT1
  have hlt := hl t hle
  have H₁ := congrArg (Scheme.Hom.appLE _ _ _ hV).hom hlt
  have H₂ := congrArg ((pullback.fst P.fibre.hom (SquareZero.toBase k k)).app
    (inter P.cover.U t)).hom hlt
  rw [map_mul, map_mul, hT0, hT1] at H₁
  rw [map_mul, map_mul] at H₂
  have hC := C.on_overlap v t
  dsimp only at hC ⊢
  rw [hC] at H₁
  rw [hcomp t]
  have hI : ((pullback.fst P.fibre.hom (SquareZero.toBase k k)).app (inter P.cover.U t)).hom
        (Scheme.Modules.GlueOfCocycle.rO h0 ↑(hlu (t 0)).unit⁻¹) *
      ((pullback.fst P.fibre.hom (SquareZero.toBase k k)).app (inter P.cover.U t)).hom
        (Scheme.Modules.GlueOfCocycle.rO h0 (l (t 0))) = 1 := by
    rw [← map_mul, ← map_mul, IsUnit.val_inv_mul, map_one, map_one]
  refine descent_ring_identity _ _ _ _ _ _ _ _ _ _ _
    (DualNumberThickening.epsilonSection_mul_self P.fibre _) hI H₁ H₂ ?_
  exact (map_add _ _ _).trans (congrArg (_ + ·) (map_sub _ _ _))

end HodgeLean.Foundations.Library.Families.AbelianDeformTwistHandoff

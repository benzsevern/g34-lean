module

public import HodgeLean.Foundations.Algebraic.GrassmannianDefs
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import HodgeLean.Foundations.SegreProjectiveProofs

@[expose] public section

noncomputable section

set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Algebraic

attribute [local instance] MvPolynomial.gradedAlgebra

def GrassmannianProj_coeffToZero (k n : ℕ) :
    ULift.{0} ℤ →+* f5_pluckerGrading k n 0 where
  toFun z := ⟨algebraMap (ULift.{0} ℤ) (f5_PluckerRing k n) z,
    ⟨C z, isHomogeneous_C (f5_PluckerIndex k n) z, by simp [f5_pluckerSurj]⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

def GrassmannianProj_polyOverZero (k n : ℕ) :
    MvPolynomial (f5_PluckerIndex k n) (f5_pluckerGrading k n 0) →ₐ[f5_pluckerGrading k n 0]
      f5_PluckerRing k n :=
  MvPolynomial.aeval fun I ↦ f5_pluckerCoord k n I

lemma GrassmannianProj_polyOverZero_surjective (k n : ℕ) :
    Function.Surjective (GrassmannianProj_polyOverZero k n) := by
  intro y
  obtain ⟨p, rfl⟩ := (AlgHom.rangeRestrict_surjective (f5_pluckerHom k n)) y
  refine ⟨p.map (GrassmannianProj_coeffToZero k n), ?_⟩
  induction p using MvPolynomial.induction_on with
  | C z => simp [GrassmannianProj_polyOverZero, GrassmannianProj_coeffToZero]
  | add p q hp hq => simp [hp, hq]
  | mul_X p I hp =>
      have hX : f5_pluckerCoord k n I =
          (f5_pluckerHom k n).rangeRestrict (X I) := rfl
      simp only [map_mul, map_X, GrassmannianProj_polyOverZero, aeval_X]
      simp only [GrassmannianProj_polyOverZero] at hp
      rw [hp, hX]

lemma GrassmannianProj_zeroCast_surjective (k n : ℕ) :
    Function.Surjective (Int.castRingHom (f5_pluckerGrading k n 0)) := by
  rintro ⟨x, p, hp, rfl⟩
  have hp0 : p.totalDegree = 0 :=
    (totalDegree_zero_iff_isHomogeneous (f5_PluckerIndex k n)).2 hp
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp0
  refine ⟨(MvPolynomial.constantCoeff p).down, ?_⟩
  apply Subtype.ext
  have hcast : (Int.castRingHom (f5_pluckerGrading k n 0)) (constantCoeff p).down =
      GrassmannianProj_coeffToZero k n (constantCoeff p) := by
    cases MvPolynomial.constantCoeff p
    rfl
  calc
    _ = (GrassmannianProj_coeffToZero k n (constantCoeff p) : f5_PluckerRing k n) :=
      congrArg ((↑) : f5_pluckerGrading k n 0 → f5_PluckerRing k n) hcast
    _ = f5_pluckerSurj k n (C (constantCoeff p)) := by
      apply Subtype.ext
      change C (constantCoeff p) = f5_pluckerHom k n (C (constantCoeff p))
      simp [f5_pluckerHom]
    _ = f5_pluckerSurj k n p := congrArg (f5_pluckerSurj k n) hp0.symm

theorem GrassmannianProj_iso_of_equiv {ι ι' : Type} (e : ι ≃ ι') :
    Nonempty (Proj (homogeneousSubmodule ι (ULift.{0} ℤ)) ≅
      Proj (homogeneousSubmodule ι' (ULift.{0} ℤ))) := by
  let f : homogeneousSubmodule ι (ULift.{0} ℤ) →+*ᵍ
      homogeneousSubmodule ι' (ULift.{0} ℤ) :=
    { (rename e).toRingHom with
      map_mem := fun h => h.rename_isHomogeneous }
  let g : homogeneousSubmodule ι' (ULift.{0} ℤ) →+*ᵍ
      homogeneousSubmodule ι (ULift.{0} ℤ) :=
    { (rename e.symm).toRingHom with
      map_mem := fun h => h.rename_isHomogeneous }
  have hf : HomogeneousIdeal.irrelevant (homogeneousSubmodule ι' (ULift.{0} ℤ)) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι (ULift.{0} ℤ))).map f := by
    intro x hx
    rw [← show f (g x) = x by simp [f, g]]
    apply Ideal.mem_map_of_mem
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hx
    change GradedRing.proj (homogeneousSubmodule ι (ULift.{0} ℤ)) 0 (g x) = 0
    rw [GradedRing.proj_apply] at hx ⊢
    rw [← g.map_directSumDecompose, hx, map_zero]
  have hg : HomogeneousIdeal.irrelevant (homogeneousSubmodule ι (ULift.{0} ℤ)) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι' (ULift.{0} ℤ))).map g := by
    intro x hx
    rw [← show g (f x) = x by simp [f, g]]
    apply Ideal.mem_map_of_mem
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hx
    change GradedRing.proj (homogeneousSubmodule ι' (ULift.{0} ℤ)) 0 (f x) = 0
    rw [GradedRing.proj_apply] at hx ⊢
    rw [← f.map_directSumDecompose, hx, map_zero]
  let hom := Proj.map g hg
  let inv := Proj.map f hf
  refine ⟨⟨hom, inv, ?_, ?_⟩⟩
  · rw [← Proj.map_comp]
    have hgf : g.comp f = GradedRingHom.id _ := by
      ext x
      simp [f, g]
    simpa only [hgf] using
      (Proj.map_id (𝒜 := homogeneousSubmodule ι (ULift.{0} ℤ)))
  · rw [← Proj.map_comp]
    have hfg : f.comp g = GradedRingHom.id _ := by
      ext x
      simp [f, g]
    simpa only [hfg] using
      (Proj.map_id (𝒜 := homogeneousSubmodule ι' (ULift.{0} ℤ)))

theorem GrassmannianProj_projectiveSpaceIso {ι ι' : Type} (e : ι ≃ ι') :
    Nonempty (ProjectiveSpace ι (Spec (CommRingCat.of ℤ)) ≅
      ProjectiveSpace ι' (Spec (CommRingCat.of ℤ))) := by
  obtain ⟨φ⟩ := GrassmannianProj_iso_of_equiv e
  let L := pullback (terminal.from (Spec (CommRingCat.of ℤ)))
    (terminal.from (Proj (homogeneousSubmodule ι (ULift.{0} ℤ))))
  let R := pullback (terminal.from (Spec (CommRingCat.of ℤ)))
    (terminal.from (Proj (homogeneousSubmodule ι' (ULift.{0} ℤ))))
  change Nonempty (L ≅ R)
  let hom : L ⟶ R := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ φ.hom)
    (terminal.hom_ext _ _)
  let inv : R ⟶ L := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ φ.inv)
    (terminal.hom_ext _ _)
  refine ⟨⟨hom, inv, ?_, ?_⟩⟩
  · apply pullback.hom_ext <;> simp [hom, inv, Category.assoc]
  · apply pullback.hom_ext <;> simp [hom, inv, Category.assoc]

theorem GrassmannianProj_pullbackTerminal {S T Z : Scheme.{0}} (g : T ⟶ S)
    (a : Z ⟶ ⊤_ Scheme.{0}) :
    IsPullback (pullback.fst (terminal.from T) a)
      (pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _) (terminal.hom_ext _ _))
      g (pullback.fst (terminal.from S) a) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
  rw [pullback.lift_snd, show g ≫ terminal.from S = terminal.from T from terminal.hom_ext _ _]
  exact IsPullback.of_hasPullback _ _

theorem GrassmannianProj_projectiveSpacePullback {S T : Scheme.{0}} (d : ℕ) (g : T ⟶ S) :
    IsPullback (ProjectiveSpace.toBase (Fin (d + 1)) T)
      (pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _) (terminal.hom_ext _ _))
      g (ProjectiveSpace.toBase (Fin (d + 1)) S) :=
  GrassmannianProj_pullbackTerminal g _

theorem GrassmannianProj_isProjective_pullback_fst {X S T : Scheme.{0}}
    (f : X ⟶ S) (g : T ⟶ S) (hf : IsProjective f) :
    IsProjective (pullback.fst g f) := by
  obtain ⟨P⟩ := hf.nonempty_presentation
  have hi := P.isClosedImmersion
  have hR := GrassmannianProj_projectiveSpacePullback P.ambientDimension g
  let j : pullback g f ⟶ ProjectiveSpace (Fin (P.ambientDimension + 1)) T :=
    hR.lift (pullback.fst g f) (pullback.snd g f ≫ P.immersion)
      (pullback.condition.trans
        ((congrArg (pullback.snd g f ≫ ·) P.immersion_toBase.symm).trans
          (Category.assoc _ _ _).symm))
  have hj : j ≫ ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) T =
      pullback.fst g f := hR.lift_fst _ _ _
  have hL : IsPullback (pullback.snd g f) j P.immersion
      (pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _) (terminal.hom_ext _ _)) := by
    refine IsPullback.of_bot ?_ (hR.lift_snd _ _ _).symm hR.flip
    rw [hj, P.immersion_toBase]
    exact (IsPullback.of_hasPullback g f).flip
  have hjc : IsClosedImmersion j :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hL hi
  exact ⟨⟨⟨P.ambientDimension, j, hj⟩⟩⟩

theorem GrassmannianProj_mapIso_of_injective (k n : ℕ)
    (hinj : Function.Injective (f5_pluckerSurj k n)) :
    IsIso (Proj.map (f5_pluckerGradedHom k n) (f5_irrelevant_le k n)) := by
  let E := AlgEquiv.ofBijective (f5_pluckerSurj k n)
    ⟨hinj, AlgHom.rangeRestrict_surjective _⟩
  let g : f5_pluckerGrading k n →+*ᵍ
      homogeneousSubmodule (f5_PluckerIndex k n) (ULift.{0} ℤ) :=
    { E.symm.toRingHom with
      map_mem := by
        rintro d y ⟨x, hx, rfl⟩
        change E.symm ((f5_pluckerSurj k n) x) ∈
          homogeneousSubmodule (f5_PluckerIndex k n) (ULift.{0} ℤ) d
        rw [show E.symm ((f5_pluckerSurj k n) x) = x by
          exact E.symm_apply_apply x]
        exact hx }
  have hg : HomogeneousIdeal.irrelevant
      (homogeneousSubmodule (f5_PluckerIndex k n) (ULift.{0} ℤ)) ≤
      (HomogeneousIdeal.irrelevant (f5_pluckerGrading k n)).map g := by
    intro x hx
    rw [← show g (f5_pluckerGradedHom k n x) = x by
      change E.symm (E x) = x
      simp]
    apply Ideal.mem_map_of_mem
    rw [HomogeneousIdeal.mem_irrelevant_iff] at hx
    change GradedRing.proj (f5_pluckerGrading k n) 0 (f5_pluckerGradedHom k n x) = 0
    rw [GradedRing.proj_apply] at hx ⊢
    rw [← (f5_pluckerGradedHom k n).map_directSumDecompose, hx, map_zero]
  let m := Proj.map (f5_pluckerGradedHom k n) (f5_irrelevant_le k n)
  let mi := Proj.map g hg
  refine ⟨⟨mi, ?_, ?_⟩⟩
  · rw [← Proj.map_comp]
    have hcomp : (f5_pluckerGradedHom k n).comp g = GradedRingHom.id _ := by
      apply GradedRingHom.ext
      intro x
      change E (E.symm x) = x
      simp
    simpa only [hcomp] using (Proj.map_id (𝒜 := f5_pluckerGrading k n))
  · rw [← Proj.map_comp]
    have hcomp : g.comp (f5_pluckerGradedHom k n) = GradedRingHom.id _ := by
      apply GradedRingHom.ext
      intro x
      change E.symm (E x) = x
      simp
    simpa only [hcomp] using
      (Proj.map_id (𝒜 := homogeneousSubmodule (f5_PluckerIndex k n) (ULift.{0} ℤ)))

theorem GrassmannianProj_pluckerIso_of_injective (k n : ℕ)
    (hinj : Function.Injective (f5_pluckerSurj k n)) : IsIso (f5_plucker k n) := by
  let m := Proj.map (f5_pluckerGradedHom k n) (f5_irrelevant_le k n)
  letI : IsIso m := GrassmannianProj_mapIso_of_injective k n hinj
  let L := pullback (terminal.from (Spec (CommRingCat.of ℤ)))
    (terminal.from (Proj (homogeneousSubmodule (f5_PluckerIndex k n) (ULift.{0} ℤ))))
  let q : Proj (f5_pluckerGrading k n) ⟶ L :=
    pullback.lift (f5_grassmannian k n).hom m (terminal.hom_ext _ _)
  change IsIso q
  let qi : L ⟶ Proj (f5_pluckerGrading k n) := pullback.snd _ _ ≫ inv m
  refine ⟨⟨qi, ?_, ?_⟩⟩
  · apply (cancel_mono m).1
    rw [Category.id_comp]
    calc
      (q ≫ qi) ≫ m = q ≫ pullback.snd _ _ ≫ (inv m ≫ m) := by
        simp only [qi, Category.assoc]
      _ = q ≫ pullback.snd _ _ := by rw [IsIso.inv_hom_id]; simp
      _ = m := pullback.lift_snd _ _ _
  · apply pullback.hom_ext
    · exact specZIsTerminal.hom_ext _ _
    · simp only [Category.assoc, Category.id_comp]
      rw [show q ≫ pullback.snd _ _ = m by exact pullback.lift_snd _ _ _]
      dsimp only [qi]
      simp

def GrassmannianProj_rankZeroIndex (n : ℕ) : f5_PluckerIndex 0 n := ⟨∅, by simp⟩

def GrassmannianProj_rankZeroEquiv (n : ℕ) : f5_PluckerIndex 0 n ≃ Fin 1 where
  toFun _ := 0
  invFun _ := GrassmannianProj_rankZeroIndex n
  left_inv I := Subtype.ext (Finset.card_eq_zero.mp I.2).symm
  right_inv _ := Subsingleton.elim _ _

def GrassmannianProj_rankZeroEval (n : ℕ) : f5_MatrixRing 0 n →ₐ[ULift.{0} ℤ]
    MvPolynomial (f5_PluckerIndex 0 n) (ULift.{0} ℤ) :=
  aeval fun o => match o with
    | none => X (GrassmannianProj_rankZeroIndex n)
    | some ij => Fin.elim0 ij.1

lemma GrassmannianProj_rankZero_leftInverse (n : ℕ) :
    (GrassmannianProj_rankZeroEval n).comp (f5_pluckerHom 0 n) = AlgHom.id _ _ := by
  ext I
  have hI : I = GrassmannianProj_rankZeroIndex n := by
    apply Subtype.ext
    exact Finset.card_eq_zero.mp I.2
  subst I
  simp [GrassmannianProj_rankZeroEval, f5_pluckerHom, f5_minor,
    GrassmannianProj_rankZeroIndex]

lemma GrassmannianProj_rankZero_injective (n : ℕ) :
    Function.Injective (f5_pluckerSurj 0 n) := by
  intro p q h
  have hv := congrArg Subtype.val h
  change f5_pluckerHom 0 n p = f5_pluckerHom 0 n q at hv
  have hh := congrArg (GrassmannianProj_rankZeroEval n) hv
  simpa only [← AlgHom.comp_apply, GrassmannianProj_rankZero_leftInverse,
    AlgHom.id_apply] using hh

def GrassmannianProj_fullIndex (n : ℕ) : f5_PluckerIndex n n := ⟨Finset.univ, by simp⟩

def GrassmannianProj_fullEval (n : ℕ) : f5_MatrixRing n n →ₐ[ULift.{0} ℤ]
    MvPolynomial (f5_PluckerIndex n n) (ULift.{0} ℤ) :=
  aeval fun o => match o with
    | none => X (GrassmannianProj_fullIndex n)
    | some ij =>
        if ij.2 = Finset.univ.orderEmbOfFin (by simp) ij.1 then 1 else 0

lemma GrassmannianProj_fullEval_none (n : ℕ) :
    GrassmannianProj_fullEval n (X none) = X (GrassmannianProj_fullIndex n) := by
  exact aeval_X _ _

lemma GrassmannianProj_fullEval_some (n : ℕ) (i : Fin n) (j : Fin n) :
    GrassmannianProj_fullEval n (X (some (i, j))) =
      if j = Finset.univ.orderEmbOfFin (by simp) i then 1 else 0 := by
  exact aeval_X _ _

lemma GrassmannianProj_fullIndex_eq (n : ℕ) (I : f5_PluckerIndex n n) :
    I = GrassmannianProj_fullIndex n := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card I.1 (by simpa using I.2)

lemma GrassmannianProj_fullMinor (n : ℕ) :
    GrassmannianProj_fullEval n (f5_minor n n (GrassmannianProj_fullIndex n)) = 1 := by
  rw [f5_minor, AlgHom.map_det]
  rw [show (GrassmannianProj_fullEval n).mapMatrix (Matrix.of fun i j : Fin n =>
      (X (some (i, (GrassmannianProj_fullIndex n).1.orderEmbOfFin
        (GrassmannianProj_fullIndex n).2 j)) : f5_MatrixRing n n)) = 1 by
    apply Matrix.ext
    intro i j
    change GrassmannianProj_fullEval n
      (X (some (i, (GrassmannianProj_fullIndex n).1.orderEmbOfFin
        (GrassmannianProj_fullIndex n).2 j))) = if i = j then 1 else 0
    rw [GrassmannianProj_fullEval_some]
    by_cases h : i = j
    · subst j
      simp [GrassmannianProj_fullIndex]
    · have h' : j ≠ i := Ne.symm h
      simp [GrassmannianProj_fullIndex, h, h']]
  exact Matrix.det_one

lemma GrassmannianProj_fullEval_X (n : ℕ) (I : f5_PluckerIndex n n) :
    GrassmannianProj_fullEval n (f5_pluckerHom n n (X I)) = X I := by
  rw [GrassmannianProj_fullIndex_eq n I]
  rw [show f5_pluckerHom n n (X (GrassmannianProj_fullIndex n)) =
    X none * f5_minor n n (GrassmannianProj_fullIndex n) from aeval_X _ _]
  rw [map_mul, GrassmannianProj_fullEval_none, GrassmannianProj_fullMinor, mul_one]

lemma GrassmannianProj_full_leftInverse (n : ℕ)
    (p : MvPolynomial (f5_PluckerIndex n n) (ULift.{0} ℤ)) :
    GrassmannianProj_fullEval n (f5_pluckerHom n n p) = p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp [GrassmannianProj_fullEval]
  | add p q hp hq => simp [hp, hq]
  | mul_X p I hp => simp [hp, GrassmannianProj_fullEval_X]

lemma GrassmannianProj_full_injective (n : ℕ) :
    Function.Injective (f5_pluckerSurj n n) := by
  intro p q h
  have hv := congrArg Subtype.val h
  change f5_pluckerHom n n p = f5_pluckerHom n n q at hv
  exact GrassmannianProj_full_leftInverse n p ▸ GrassmannianProj_full_leftInverse n q ▸
    congrArg (GrassmannianProj_fullEval n) hv

def GrassmannianProj_fullEquiv (n : ℕ) : f5_PluckerIndex n n ≃ Fin 1 where
  toFun _ := 0
  invFun _ := GrassmannianProj_fullIndex n
  left_inv I := (GrassmannianProj_fullIndex_eq n I).symm
  right_inv _ := Subsingleton.elim _ _

def GrassmannianProj_oneTwoIndex (j : Fin 2) : f5_PluckerIndex 1 2 := ⟨{j}, by simp⟩

def GrassmannianProj_oneTwoEval : f5_MatrixRing 1 2 →ₐ[ULift.{0} ℤ]
    MvPolynomial (f5_PluckerIndex 1 2) (ULift.{0} ℤ) :=
  aeval fun o => match o with
    | none => 1
    | some ij => X (GrassmannianProj_oneTwoIndex ij.2)

lemma GrassmannianProj_oneTwoIndex_eq (I : f5_PluckerIndex 1 2) :
    I = GrassmannianProj_oneTwoIndex (I.1.orderEmbOfFin I.2 0) := by
  apply Subtype.ext
  change I.1 = {I.1.orderEmbOfFin I.2 0}
  rw [Finset.eq_singleton_iff_unique_mem]
  constructor
  · exact Finset.orderEmbOfFin_mem _ _ _
  · intro x hx
    have hr := Finset.range_orderEmbOfFin I.1 I.2
    obtain ⟨i, rfl⟩ := hr.ge hx
    exact congrArg _ (Subsingleton.elim i 0)

lemma GrassmannianProj_oneTwoEval_X (I : f5_PluckerIndex 1 2) :
    GrassmannianProj_oneTwoEval (f5_pluckerHom 1 2 (X I)) = X I := by
  rw [GrassmannianProj_oneTwoIndex_eq I]
  simp [GrassmannianProj_oneTwoEval, f5_pluckerHom, f5_minor,
    GrassmannianProj_oneTwoIndex]

lemma GrassmannianProj_oneTwo_leftInverse
    (p : MvPolynomial (f5_PluckerIndex 1 2) (ULift.{0} ℤ)) :
    GrassmannianProj_oneTwoEval (f5_pluckerHom 1 2 p) = p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp [GrassmannianProj_oneTwoEval]
  | add p q hp hq => simp [hp, hq]
  | mul_X p I hp => simp [hp, GrassmannianProj_oneTwoEval_X]

lemma GrassmannianProj_oneTwo_injective : Function.Injective (f5_pluckerSurj 1 2) := by
  intro p q h
  have hv := congrArg Subtype.val h
  change f5_pluckerHom 1 2 p = f5_pluckerHom 1 2 q at hv
  exact GrassmannianProj_oneTwo_leftInverse p ▸ GrassmannianProj_oneTwo_leftInverse q ▸
    congrArg GrassmannianProj_oneTwoEval hv

theorem GrassmannianProj_pointIso_of_injective (k n : ℕ)
    (hinj : Function.Injective (f5_pluckerSurj k n))
    (e : f5_PluckerIndex k n ≃ Fin 1) :
    Nonempty (f5_grassmannian k n ≅ Over.mk (𝟙 (Spec (CommRingCat.of ℤ)))) := by
  letI : IsIso (f5_plucker k n) := GrassmannianProj_pluckerIso_of_injective k n hinj
  obtain ⟨φ⟩ := GrassmannianProj_projectiveSpaceIso e
  letI : IsIso (ProjectiveSpace.toBase (Fin 1) (Spec (CommRingCat.of ℤ))) := by
    change IsIso (pullback.fst (terminal.from (Spec (CommRingCat.of ℤ)))
      (terminal.from (HodgeLean.Foundations.g3c_P 0)))
    letI : IsIso (terminal.from (HodgeLean.Foundations.g3c_P 0)) :=
      HodgeLean.Foundations.spec_g3c_isIso_terminal_from_P_zero_aux
    infer_instance
  let h : (f5_grassmannian k n).left ⟶ Spec (CommRingCat.of ℤ) :=
    f5_plucker k n ≫ φ.hom ≫ ProjectiveSpace.toBase (Fin 1) (Spec (CommRingCat.of ℤ))
  haveI : IsIso h := by dsimp [h]; infer_instance
  exact ⟨Over.isoMk (asIso h) (specZIsTerminal.hom_ext _ _)⟩

lemma GrassmannianProj_isEmpty_of_lt (k n : ℕ) (hnk : n < k) :
    IsEmpty (f5_grassmannian k n).left := by
  letI : IsEmpty (f5_PluckerIndex k n) :=
    ⟨fun I ↦ by
      have h := I.1.card_le_univ
      simp only [I.2, Fintype.card_fin] at h
      omega⟩
  constructor
  intro x
  apply x.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le]
  rintro i hi a ⟨p, hp, rfl⟩
  have hpC : p = C (constantCoeff p) := eq_C_of_isEmpty p
  have hc : constantCoeff p = 0 := by
    change p.coeff 0 = 0
    exact hp.coeff_eq_zero
      (show (0 : f5_PluckerIndex k n →₀ ℕ).degree ≠ i by simpa using hi.ne)
  rw [hpC, hc]
  simp

lemma GrassmannianProj_map_isClosedImmersion (k n : ℕ) :
    IsClosedImmersion (Proj.map (f5_pluckerGradedHom k n) (f5_irrelevant_le k n)) := by
  let ι := f5_PluckerIndex k n
  have hirr :
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι (ULift.{0} ℤ))).toIdeal ≤
        Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι (ULift.{0} ℤ))) := by
    rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
    intro r hr
    simp only [Set.mem_iUnion] at hr
    obtain ⟨d, hd0, hr⟩ := hr
    have hrpow : r ∈ Ideal.span (Set.range (MvPolynomial.X :
        ι → MvPolynomial ι (ULift.{0} ℤ))) ^ d := by
      rw [Ideal.span_pow_eq_map_homogeneousSubmodule]
      exact ⟨MvPolynomial.map MvPolynomial.C r, hr.map _, by simp⟩
    exact Ideal.pow_le_self hd0.ne' hrpow
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) _
    (Proj.iSup_basicOpen_eq_top _ _ hirr)]
  intro I
  letI : IsAffine (Proj.basicOpen (homogeneousSubmodule ι (ULift.{0} ℤ)) (X I)) :=
    Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X _ I) zero_lt_one
  letI : IsAffine (Proj.basicOpen (f5_pluckerGrading k n)
      ((f5_pluckerGradedHom k n) (X I))) :=
    Proj.isAffineOpen_basicOpen _ _
      ((f5_pluckerGradedHom k n).map_mem (isHomogeneous_X _ I)) zero_lt_one
  letI : IsAffine
      (Proj.map (f5_pluckerGradedHom k n) (f5_irrelevant_le k n) ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule ι (ULift.{0} ℤ)) (X I)) := by
    change IsAffine (Proj.basicOpen (f5_pluckerGrading k n)
      ((f5_pluckerGradedHom k n) (X I)))
    infer_instance
  let eS := Proj.basicOpenIsoSpec (f5_pluckerGrading k n)
    ((f5_pluckerGradedHom k n) (X I))
    ((f5_pluckerGradedHom k n).map_mem (isHomogeneous_X _ I)) zero_lt_one
  let eT := Proj.basicOpenIsoSpec (homogeneousSubmodule ι (ULift.{0} ℤ)) (X I)
    (isHomogeneous_X _ I) zero_lt_one
  let ePre :
      (Proj.map (f5_pluckerGradedHom k n) (f5_irrelevant_le k n) ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule ι (ULift.{0} ℤ)) (X I)).toScheme ≅
        (Proj.basicOpen (f5_pluckerGrading k n) ((f5_pluckerGradedHom k n) (X I))).toScheme :=
    Scheme.isoOfEq _ (Proj.map_preimage_basicOpen
      (f5_pluckerGradedHom k n) (f5_irrelevant_le k n) (X I))
  rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ eT.hom,
    ← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
      (ePre ≪≫ eS).inv]
  have hsurj : Function.Surjective (HomogeneousLocalization.Away.map
      (f5_pluckerGradedHom k n) (X I)) := by
    intro z
    obtain ⟨m, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
      (f5_pluckerGrading k n)
      ((f5_pluckerGradedHom k n).map_mem (isHomogeneous_X _ I)) z
    obtain ⟨p, hp, rfl⟩ := ha
    refine ⟨HomogeneousLocalization.Away.mk (homogeneousSubmodule ι (ULift.{0} ℤ))
      (isHomogeneous_X _ I) m p hp, ?_⟩
    convert HomogeneousLocalization.Away.map_mk
      (f5_pluckerGradedHom k n) (X I) (isHomogeneous_X _ I) m p hp using 1
    congr 1
  convert IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (HomogeneousLocalization.Away.map
      (f5_pluckerGradedHom k n) (X I))) hsurj using 1
  let targetAway := Proj.awayι (homogeneousSubmodule ι (ULift.{0} ℤ)) (X I)
    (isHomogeneous_X _ I) zero_lt_one
  letI : Mono targetAway := by
    dsimp [targetAway, Proj.awayι]
    infer_instance
  apply (cancel_mono targetAway).1
  simp only [Category.assoc]
  rw [show eT.hom ≫ targetAway =
      (Proj.basicOpen (homogeneousSubmodule ι (ULift.{0} ℤ)) (X I)).ι by
    simp [targetAway, eT, Proj.awayι]]
  rw [morphismRestrict_ι]
  dsimp [ePre, eS]
  simp only [Scheme.isoOfEq_inv, Category.assoc, Scheme.homOfLE_ι_assoc,
    Proj.basicOpenIsoSpec_inv_ι_assoc]
  dsimp [targetAway]
  exact Proj.awayι_comp_map (f5_pluckerGradedHom k n) (f5_irrelevant_le k n)
    zero_lt_one (X I) (isHomogeneous_X _ I)

end HodgeLean.Foundations.Algebraic

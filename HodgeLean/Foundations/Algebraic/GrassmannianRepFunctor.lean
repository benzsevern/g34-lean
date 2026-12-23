module

public import HodgeLean.Foundations.Algebraic.GrassmannianRepPoints

@[expose] public section

/-! # Grassmannian representability: the functor of points

A morphism `x : Spec A → Gr` and a point `N` of the Grassmannian functor over `A` correspond when
for every ring map `g : A → C`, if `Spec g ≫ x` is a chart morphism then the base change of `N`
along `g` is the matching chart point. Each morphism corresponds to exactly one point and each
point to exactly one morphism, naturally in `A`. This gives the natural isomorphism between the
functor of affine points of `f5_grassmannian k n` and `Module.Grassmannian.functor`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

namespace HodgeLean.Foundations.Algebraic

variable {k n : ℕ} {A : Type} [CommRing A]

/-- A morphism from `Spec A` to the Grassmannian and a point over `A` correspond.
Source: EGA I, §9.7.4; Stacks Project, Tag 089R. -/
def f5rep_Corr (x : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n)) (N : f5rep_Gr k n A) :
    Prop :=
  ∀ (C : Type) [CommRing C] (g : A →+* C) (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → C), Spec.map (CommRingCat.ofHom g) ≫ x = f5rep_chartMor I y →
      Module.Grassmannian.map g.toIntAlgHom N = f5rep_chartPoint I y

example (x : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n)) (N : f5rep_Gr k n A)
    (h : f5rep_Corr x N) (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → A)
    (hxy : Spec.map (CommRingCat.ofHom (RingHom.id A)) ≫ x = f5rep_chartMor I y) :
    Module.Grassmannian.map (RingHom.id A).toIntAlgHom N = f5rep_chartPoint I y :=
  h A (RingHom.id A) I y hxy

/-- A morphism and a point correspond on a Zariski cover.
Source: EGA I, §9.7.4; Stacks Project, Tag 089R. -/
def f5rep_CorrLoc (x : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n))
    (N : f5rep_Gr k n A) : Prop :=
  ∀ p : PrimeSpectrum A, ∃ s ∉ p.asIdeal, ∃ (I : f5_PluckerIndex k n)
    (y : f5rep_ChartVar k n I → f5rep_Loc s),
      f5rep_resH s x = f5rep_chartMor I y ∧
        Module.Grassmannian.map (f5rep_loc s) N = f5rep_chartPoint I y

example (x : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n)) (N : f5rep_Gr k n A)
    (h : f5rep_CorrLoc x N) (p : PrimeSpectrum A) : ∃ s ∉ p.asIdeal, True :=
  (h p).imp fun _ hs => ⟨hs.1, trivial⟩

theorem f5rep_isUnit_algebraMap_comp {C : Type} [CommRing C] (g : A →+* C) (s : A) :
    IsUnit (((algebraMap C (f5rep_Loc (g s))).comp g) s) :=
  IsLocalization.Away.algebraMap_isUnit (S := f5rep_Loc (g s)) (g s)

/-- The map `A_s → C_{g(s)}` induced by `g : A → C`.
Source: Atiyah–Macdonald, *Introduction to Commutative Algebra*, Prop. 3.1. -/
def f5rep_locMap {C : Type} [CommRing C] (g : A →+* C) (s : A) :
    f5rep_Loc s →+* f5rep_Loc (g s) :=
  IsLocalization.Away.lift s (f5rep_isUnit_algebraMap_comp g s)

example {C : Type} [CommRing C] (g : A →+* C) (s : A) : f5rep_locMap g s 1 = 1 := map_one _

theorem f5rep_locMap_comp {C : Type} [CommRing C] (g : A →+* C) (s : A) :
    (f5rep_locMap g s).comp (algebraMap A (f5rep_Loc s)) = (algebraMap C (f5rep_Loc (g s))).comp g :=
  IsLocalization.lift_comp _

theorem f5rep_corr_of_corrLoc {x : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n)}
    {N : f5rep_Gr k n A} (h : f5rep_CorrLoc x N) : f5rep_Corr x N := by
  intro C _ g I y hxy
  apply f5rep_Gr_ext_local
  intro q
  obtain ⟨s, hs, J, z, hx, hN⟩ := h (PrimeSpectrum.comap g q)
  refine ⟨g s, hs, ?_⟩
  have hcomp := f5rep_locMap_comp g s
  have e1 : Module.Grassmannian.map (f5rep_loc (g s)) (Module.Grassmannian.map g.toIntAlgHom N) =
      f5rep_chartPoint J (f5rep_locMap g s ∘ z) := by
    rw [← Module.Grassmannian.map_comp,
      show (f5rep_loc (g s)).comp g.toIntAlgHom = (f5rep_locMap g s).toIntAlgHom.comp (f5rep_loc s)
        from AlgHom.ext fun a => (RingHom.congr_fun hcomp a).symm,
      Module.Grassmannian.map_comp, hN, f5rep_map_chartPoint]
    rfl
  rw [e1, f5rep_map_chartPoint]
  apply f5rep_chartPoint_eq_of_chartMor_eq
  change f5rep_chartMor J (f5rep_locMap g s ∘ z) =
    f5rep_chartMor I (algebraMap C (f5rep_Loc (g s)) ∘ y)
  rw [← f5rep_SpecMap_chartMor, ← f5rep_SpecMap_chartMor, ← hx, ← hxy, f5rep_resH,
    ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hcomp]


theorem f5rep_isUnit_left (s t : A) : IsUnit (algebraMap A (f5rep_Loc (s * t)) s) :=
  isUnit_of_mul_isUnit_left (by
    rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (S := f5rep_Loc (s * t)) (s * t))

theorem f5rep_isUnit_right (s t : A) : IsUnit (algebraMap A (f5rep_Loc (s * t)) t) :=
  isUnit_of_mul_isUnit_right (by
    rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (S := f5rep_Loc (s * t)) (s * t))

/-- The map `A_s → A_{st}`.
Source: Atiyah–Macdonald, *Introduction to Commutative Algebra*, Prop. 3.1. -/
def f5rep_locLeft (s t : A) : f5rep_Loc s →+* f5rep_Loc (s * t) :=
  IsLocalization.Away.lift s (f5rep_isUnit_left s t)

example (s t : A) : f5rep_locLeft s t 1 = 1 := map_one _

/-- The map `A_t → A_{st}`.
Source: Atiyah–Macdonald, *Introduction to Commutative Algebra*, Prop. 3.1. -/
def f5rep_locRight (s t : A) : f5rep_Loc t →+* f5rep_Loc (s * t) :=
  IsLocalization.Away.lift t (f5rep_isUnit_right s t)

example (s t : A) : f5rep_locRight s t 1 = 1 := map_one _

theorem f5rep_locLeft_comp (s t : A) :
    (f5rep_locLeft s t).comp (algebraMap A (f5rep_Loc s)) = algebraMap A (f5rep_Loc (s * t)) :=
  IsLocalization.lift_comp _

theorem f5rep_locRight_comp (s t : A) :
    (f5rep_locRight s t).comp (algebraMap A (f5rep_Loc t)) = algebraMap A (f5rep_Loc (s * t)) :=
  IsLocalization.lift_comp _

theorem f5rep_locRight_eq_zero {s t : A} {z : f5rep_Loc t} (hz : f5rep_locRight s t z = 0) :
    ∃ m : ℕ, algebraMap A (f5rep_Loc t) s ^ m * z = 0 := by
  obtain ⟨j, a, ha⟩ := IsLocalization.Away.surj t z
  have h1 : algebraMap A (f5rep_Loc (s * t)) a = 0 := by
    rw [← f5rep_locRight_comp, RingHom.comp_apply, ← ha, map_mul, hz, zero_mul]
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (s * t)) _ a).mp h1
  refine ⟨m, ?_⟩
  have hu : IsUnit (algebraMap A (f5rep_Loc t) t ^ (j + m)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := f5rep_Loc t) t).pow _
  rw [← hu.mul_left_inj, zero_mul]
  calc algebraMap A (f5rep_Loc t) s ^ m * z * algebraMap A (f5rep_Loc t) t ^ (j + m)
      = algebraMap A (f5rep_Loc t) ((s * t) ^ m * a) := by
        rw [map_mul, ← ha, map_pow, map_mul, pow_add]; ring
    _ = 0 := by rw [hm, map_zero]

theorem f5rep_matMap_apply {B : Type} [CommRing B] (Y : Matrix (Fin k) (Fin n) B)
    (w : B ⊗[ℤ] (Fin n → ℤ)) (a : Fin k) :
    f5rep_matMap Y w a = ∑ j, (f5rep_basis B n).repr w j * Y a j := by
  rw [f5rep_matMap, Module.Basis.constr_apply_fintype, Finset.sum_apply]
  simp [smul_eq_mul]

theorem f5rep_locMat_map {B B' : Type} [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B']
    (σ : B →+* B') (hσ : σ.comp (algebraMap A B) = algebraMap A B')
    (Y : Matrix (Fin k) (Fin n) B) (v : A ⊗[ℤ] (Fin n → ℤ)) :
    f5rep_locMat (Y.map σ) v = σ ∘ f5rep_locMat Y v := by
  funext a
  simp only [f5rep_locMat_apply, f5rep_matMap_apply, f5rep_repr_bcVec, Function.comp_apply,
    map_sum, map_mul, Matrix.map_apply, ← hσ, RingHom.comp_apply]

theorem f5rep_locMat_compat {s t : A} {I J : f5_PluckerIndex k n}
    {y : f5rep_ChartVar k n I → f5rep_Loc s} {y' : f5rep_ChartVar k n J → f5rep_Loc t}
    (h : f5rep_chartPoint I (f5rep_locLeft s t ∘ y) = f5rep_chartPoint J (f5rep_locRight s t ∘ y'))
    (v : A ⊗[ℤ] (Fin n → ℤ)) (hv : f5rep_locMat (A := A) (f5rep_normMat I y) v = 0) :
    ∃ m : ℕ, s ^ m • f5rep_locMat (A := A) (f5rep_normMat J y') v = 0 := by
  have h1 : f5rep_bcVec (algebraMap A (f5rep_Loc (s * t))) v ∈
      (f5rep_chartPoint I (f5rep_locLeft s t ∘ y)).toSubmodule := by
    change f5rep_matMap _ _ = 0
    rw [f5rep_normMat_map, ← f5rep_locMat_apply, f5rep_locMat_map _ (f5rep_locLeft_comp s t), hv]
    funext a
    exact map_zero _
  rw [h] at h1
  change f5rep_matMap _ _ = 0 at h1
  rw [f5rep_normMat_map, ← f5rep_locMat_apply, f5rep_locMat_map _ (f5rep_locRight_comp s t)] at h1
  have hz : ∀ a, ∃ m : ℕ, algebraMap A (f5rep_Loc t) s ^ m *
      f5rep_locMat (A := A) (f5rep_normMat J y') v a = 0 := fun a =>
    f5rep_locRight_eq_zero (congrFun h1 a)
  choose m hm using hz
  classical
  refine ⟨∑ a, m a, funext fun a => ?_⟩
  rw [Pi.smul_apply, Pi.zero_apply, ← algebraMap_smul (f5rep_Loc t), smul_eq_mul, map_pow,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ a), pow_add, mul_assoc, hm a, mul_zero]


theorem f5rep_span_eq_top_of_local {P : A → Prop}
    (h : ∀ p : PrimeSpectrum A, ∃ s ∉ p.asIdeal, P s) : Ideal.span {s | P s} = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨s, hs, e⟩ := h ⟨m, hm.isPrime⟩
  exact hs (hle (Ideal.subset_span e))

theorem f5rep_exists_mem_not_mem {S : Set A} (hS : Ideal.span S = ⊤) (p : PrimeSpectrum A) :
    ∃ s ∈ S, s ∉ p.asIdeal := by
  by_contra! h
  exact p.isPrime.ne_top (eq_top_iff.mpr (hS ▸ Ideal.span_le.mpr h))

theorem f5rep_exists_corrLoc_point (x : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n)) :
    ∃ N : f5rep_Gr k n A, f5rep_CorrLoc x N := by
  classical
  set T : Set A := {s | ∃ (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → f5rep_Loc s),
    f5rep_resH s x = f5rep_chartMor I y}
  have hT : Ideal.span T = ⊤ := f5rep_span_eq_top_of_local fun p => by
    obtain ⟨s, hs, I, y, h⟩ := f5rep_exists_local_chartMor x p
    exact ⟨s, hs, I, y, h⟩
  obtain ⟨S, hST, hS⟩ := (Ideal.span_eq_top_iff_finite T).mp hT
  have hd : ∀ s : ((S : Set A)), ∃ (I : f5_PluckerIndex k n)
      (y : f5rep_ChartVar k n I → f5rep_Loc s.1), f5rep_resH s.1 x = f5rep_chartMor I y :=
    fun s => hST s.2
  choose I y hxy using hd
  have hcompat : ∀ s t : (S : Set A), ∀ v,
      f5rep_locMat (A := A) (f5rep_normMat (I s) (y s)) v = 0 →
      ∃ m : ℕ, s.1 ^ m • f5rep_locMat (A := A) (f5rep_normMat (I t) (y t)) v = 0 := by
    intro s t v hv
    apply f5rep_locMat_compat _ v hv
    apply f5rep_chartPoint_eq_of_chartMor_eq
    rw [← f5rep_SpecMap_chartMor, ← f5rep_SpecMap_chartMor, ← hxy, ← hxy, f5rep_resH, f5rep_resH,
      ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, f5rep_locLeft_comp, f5rep_locRight_comp]
  refine ⟨f5rep_gluePoint hcompat hS, fun p => ?_⟩
  obtain ⟨s, hsS, hsp⟩ := f5rep_exists_mem_not_mem hS p
  exact ⟨s, hsp, I ⟨s, hsS⟩, y ⟨s, hsS⟩, hxy ⟨s, hsS⟩, f5rep_map_gluePoint hcompat hS ⟨s, hsS⟩⟩


theorem f5rep_map_loc_comp {B : Type} [CommRing B] {s : A} (g : f5rep_Loc s →+* B)
    (N : f5rep_Gr k n A) :
    Module.Grassmannian.map (g.comp (algebraMap A (f5rep_Loc s))).toIntAlgHom N =
      Module.Grassmannian.map g.toIntAlgHom (Module.Grassmannian.map (f5rep_loc s) N) := by
  rw [← Module.Grassmannian.map_comp]
  rfl

theorem f5rep_exists_corrLoc_hom (N : f5rep_Gr k n A) :
    ∃ x : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n), f5rep_CorrLoc x N := by
  classical
  set T : Set A := {s | ∃ (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → f5rep_Loc s),
    Module.Grassmannian.map (f5rep_loc s) N = f5rep_chartPoint I y}
  have hT : Ideal.span T = ⊤ := f5rep_span_eq_top_of_local fun p =>
    f5rep_exists_local_chartPoint N p
  have hd : ∀ s : T, ∃ (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → f5rep_Loc s.1),
      Module.Grassmannian.map (f5rep_loc s.1) N = f5rep_chartPoint I y := fun s => s.2
  choose I y hN using hd
  have e : ∀ (s : T) (B : Type) [CommRing B] (g : f5rep_Loc s.1 →+* B),
      f5rep_chartPoint (I s) (g ∘ y s) =
        Module.Grassmannian.map (g.comp (algebraMap A (f5rep_Loc s.1))).toIntAlgHom N := by
    intro s B _ g
    rw [f5rep_map_loc_comp, hN, f5rep_map_chartPoint]
    rfl
  obtain ⟨x, hx⟩ := f5rep_exists_glue_hom T hT (fun s => f5rep_chartMor (I s) (y s)) (by
    intro s t
    rw [f5rep_SpecMap_chartMor, f5rep_SpecMap_chartMor]
    apply f5rep_chartMor_eq_of_chartPoint_eq
    rw [e s, e t, Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap])
  refine ⟨x, fun p => ?_⟩
  obtain ⟨s, hsT, hsp⟩ := f5rep_exists_mem_not_mem hT p
  exact ⟨s, hsp, I ⟨s, hsT⟩, y ⟨s, hsT⟩, hx ⟨s, hsT⟩, hN ⟨s, hsT⟩⟩

theorem f5rep_corr_unique_point {x : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n)}
    {N N' : f5rep_Gr k n A} (h : f5rep_Corr x N) (h' : f5rep_Corr x N') : N = N' := by
  apply f5rep_Gr_ext_local
  intro p
  obtain ⟨s, hs, I, y, hxy⟩ := f5rep_exists_local_chartMor x p
  exact ⟨s, hs, (h _ (algebraMap A (f5rep_Loc s)) I y hxy).trans
    (h' _ (algebraMap A (f5rep_Loc s)) I y hxy).symm⟩

theorem f5rep_corr_unique_hom {x x' : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n)}
    {N : f5rep_Gr k n A} (h : f5rep_Corr x N) (h' : f5rep_Corr x' N) : x = x' := by
  apply f5rep_hom_ext_local
  intro p
  obtain ⟨s, hs, I, y, hxy⟩ := f5rep_exists_local_chartMor x p
  obtain ⟨t, ht, J, z, hxz⟩ := f5rep_exists_local_chartMor x' p
  refine ⟨s * t, fun hst => (p.isPrime.mem_or_mem hst).elim hs ht, ?_⟩
  have e1 : f5rep_resH (s * t) x = f5rep_chartMor I (f5rep_locLeft s t ∘ y) := by
    rw [← f5rep_SpecMap_chartMor, ← hxy, f5rep_resH, f5rep_resH, ← Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, f5rep_locLeft_comp]
  have e2 : f5rep_resH (s * t) x' = f5rep_chartMor J (f5rep_locRight s t ∘ z) := by
    rw [← f5rep_SpecMap_chartMor, ← hxz, f5rep_resH, f5rep_resH, ← Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, f5rep_locRight_comp]
  rw [e1, e2]
  apply f5rep_chartMor_eq_of_chartPoint_eq
  rw [← h _ _ I _ e1, ← h' _ _ J _ e2]

variable (k n A) in
/-- The point of the Grassmannian functor corresponding to a morphism from `Spec A`.
Source: EGA I, §9.7.4 and §9.8; Stacks Project, Tags 089R and 089T. -/
def f5rep_toGr (x : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n)) : f5rep_Gr k n A :=
  (f5rep_exists_corrLoc_point x).choose

example (x : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n)) :
    f5rep_toGr k n A x = (f5rep_exists_corrLoc_point x).choose := rfl

theorem f5rep_corr_toGr (x : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n)) :
    f5rep_Corr x (f5rep_toGr k n A x) :=
  f5rep_corr_of_corrLoc (f5rep_exists_corrLoc_point x).choose_spec

theorem f5rep_toGr_bijective : Function.Bijective (f5rep_toGr k n A) := by
  constructor
  · intro x x' h
    exact f5rep_corr_unique_hom (f5rep_corr_toGr x) (h ▸ f5rep_corr_toGr x')
  · intro N
    obtain ⟨x, hx⟩ := f5rep_exists_corrLoc_hom N
    exact ⟨x, f5rep_corr_unique_point (f5rep_corr_toGr x) (f5rep_corr_of_corrLoc hx)⟩

theorem f5rep_toGr_natural {B : Type} [CommRing B] (f : A →+* B)
    (x : Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n)) :
    f5rep_toGr k n B (Spec.map (CommRingCat.ofHom f) ≫ x) =
      Module.Grassmannian.map f.toIntAlgHom (f5rep_toGr k n A x) := by
  refine f5rep_corr_unique_point (f5rep_corr_toGr _) ?_
  intro C _ g I y hxy
  rw [← Module.Grassmannian.map_comp]
  refine f5rep_corr_toGr x C (g.comp f) I y ?_
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact hxy


/-! ### The natural isomorphism -/

theorem f5rep_functor_obj_eq (A : Type) [CommRing A] (iA : Algebra ℤ A) :
    (Module.Grassmannian.functor (R := ℤ) (M := Fin n → ℤ) k).obj
      (@CommAlgCat.of ℤ _ A _ iA) = f5rep_Gr k n A := by
  obtain rfl := Subsingleton.elim iA (Ring.toIntAlgebra A)
  rfl

/-- The base change of points of the Grassmannian functor along a ring map.
Source: Stacks Project, Tag 089R (functoriality of the Grassmannian functor). -/
def f5rep_mapInt {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (N : f5rep_Gr k n A) :
    f5rep_Gr k n B :=
  Module.Grassmannian.map f.toIntAlgHom N

example {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (N : f5rep_Gr k n A) :
    f5rep_mapInt f N = Module.Grassmannian.map f.toIntAlgHom N := rfl

/-- The points of `Module.Grassmannian.functor` over a `ℤ`-algebra are the points over its
underlying ring.
Source: Stacks Project, Tag 089R. -/
def f5rep_castGr (A : CommAlgCat.{0} ℤ) :
    (Module.Grassmannian.functor (R := ℤ) (M := Fin n → ℤ) k).obj A ≃ f5rep_Gr k n A :=
  Equiv.cast (f5rep_functor_obj_eq (k := k) (n := n) A A.algebra)

example (A : CommAlgCat.{0} ℤ)
    (N : (Module.Grassmannian.functor (R := ℤ) (M := Fin n → ℤ) k).obj A) :
    (f5rep_castGr (k := k) A).symm (f5rep_castGr A N) = N := Equiv.symm_apply_apply _ _

theorem f5rep_castGr_map_aux (A B : Type) [CommRing A] [CommRing B] (iA : Algebra ℤ A)
    (iB : Algebra ℤ B) (f : @CommAlgCat.of ℤ _ A _ iA ⟶ @CommAlgCat.of ℤ _ B _ iB)
    (N : f5rep_Gr k n A) :
    Equiv.cast (f5rep_functor_obj_eq (k := k) (n := n) B iB)
      ((Module.Grassmannian.functor (R := ℤ) (M := Fin n → ℤ) k).map f
        ((Equiv.cast (f5rep_functor_obj_eq (k := k) (n := n) A iA)).symm N)) =
      f5rep_mapInt f.hom.toRingHom N := by
  have h1 : iA = Ring.toIntAlgebra A := Subsingleton.elim _ _
  have h2 : iB = Ring.toIntAlgebra B := Subsingleton.elim _ _
  subst h1 h2
  rfl

theorem f5rep_castGr_map {A B : CommAlgCat.{0} ℤ} (f : A ⟶ B) (N : f5rep_Gr k n A) :
    f5rep_castGr B ((Module.Grassmannian.functor (R := ℤ) (M := Fin n → ℤ) k).map f
      ((f5rep_castGr A).symm N)) = f5rep_mapInt f.hom.toRingHom N :=
  f5rep_castGr_map_aux A B A.algebra B.algebra f N

/-- The affine points of the Grassmannian over `Spec ℤ` are the morphisms from `Spec A`.
Source: EGA I, §0.1.1 (functor of points); Stacks Project, Tag 01JF. -/
def f5rep_overEquiv (A : CommAlgCat.{0} ℤ) :
    (f5_affineOver A ⟶ f5_grassmannian k n) ≃
      (Spec (CommRingCat.of A) ⟶ Proj (f5_pluckerGrading k n)) where
  toFun x := x.left
  invFun y := Over.homMk y (specZIsTerminal.hom_ext _ _)
  left_inv x := by ext; rfl
  right_inv y := rfl

example (A : CommAlgCat.{0} ℤ) (x : f5_affineOver A ⟶ f5_grassmannian k n) :
    f5rep_overEquiv A x = x.left := rfl

/-- The affine points of the Grassmannian are the points of the Grassmannian functor.
Source: EGA I, §9.7.4 and §9.8; Stacks Project, Tags 089R and 089T. -/
def f5rep_pointsEquiv (A : CommAlgCat.{0} ℤ) :
    (f5_pointsFunctor (f5_grassmannian k n)).obj A ≃
      (Module.Grassmannian.functor (R := ℤ) (M := Fin n → ℤ) k).obj A :=
  (f5rep_overEquiv A).trans ((Equiv.ofBijective _ f5rep_toGr_bijective).trans (f5rep_castGr A).symm)

example (A : CommAlgCat.{0} ℤ) (x : f5_affineOver A ⟶ f5_grassmannian k n) :
    f5rep_castGr A (f5rep_pointsEquiv A x) = f5rep_toGr k n A x.left :=
  Equiv.apply_symm_apply _ _

theorem f5rep_pointsEquiv_natural {A B : CommAlgCat.{0} ℤ} (f : A ⟶ B)
    (x : f5_affineOver A ⟶ f5_grassmannian k n) :
    f5rep_pointsEquiv B (f5_affineMap f ≫ x) =
      (Module.Grassmannian.functor (R := ℤ) (M := Fin n → ℤ) k).map f (f5rep_pointsEquiv A x) := by
  apply (f5rep_castGr B).injective
  change f5rep_castGr B ((f5rep_castGr B).symm (f5rep_toGr k n B (f5_affineMap f ≫ x).left)) =
    f5rep_castGr B ((Module.Grassmannian.functor (R := ℤ) (M := Fin n → ℤ) k).map f
      ((f5rep_castGr A).symm (f5rep_toGr k n A x.left)))
  rw [Equiv.apply_symm_apply, f5rep_castGr_map]
  exact f5rep_toGr_natural f.hom.toRingHom x.left

/-- The constructed Grassmannian represents the Grassmannian functor.
Source: EGA I, §9.7.4 and §9.8; Stacks Project, Tags 089R and 089T. -/
def f5rep_representation :
    f5_pointsFunctor (f5_grassmannian k n) ≅
      Module.Grassmannian.functor (R := ℤ) (M := Fin n → ℤ) k :=
  NatIso.ofComponents (fun A => (f5rep_pointsEquiv A).toIso) (by
    intro A B f
    ext x
    exact f5rep_pointsEquiv_natural f x)

example (A : CommAlgCat.{0} ℤ) (x : f5_affineOver A ⟶ f5_grassmannian k n) :
    (f5rep_representation (k := k) (n := n)).hom.app A x = f5rep_pointsEquiv A x := rfl

theorem f5rep_grassmannian_representation (k n : ℕ) :
    Nonempty (f5_pointsFunctor (f5_grassmannian k n) ≅
      Module.Grassmannian.functor (R := ℤ) (M := Fin n → ℤ) k) :=
  ⟨f5rep_representation⟩

end HodgeLean.Foundations.Algebraic

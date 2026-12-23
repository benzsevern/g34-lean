module

public import HodgeLean.Foundations.Algebraic.GrassmannianRepQuot

@[expose] public section

/-! # Grassmannian representability: morphisms from affine schemes

A `k × n` matrix `Y` over a ring `B` evaluates the Plücker ring at `B` (the generic matrix goes to
`Y` and `t` to `1`), with `p_J ↦ det Y_J`. When a homogeneous `f` of positive degree goes to a
unit, the evaluation induces a ring map out of the chart ring `A_{(f)}`, hence a morphism
`Spec B → D₊(f) ⊆ Proj`. This morphism does not change when `f` is multiplied by another element
going to a unit, nor when `Y` is multiplied on the left by an invertible matrix. So the chart
morphisms of a normalized matrix agree on overlaps.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace HodgeLean.Foundations.Algebraic

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k n : ℕ} {B : Type} [CommRing B]

/-- Evaluation of the generic matrix at `Y`, with `t ↦ 1`.
Source: EGA I, §9.8.1. -/
def f5rep_evalS (Y : Matrix (Fin k) (Fin n) B) : f5_MatrixRing k n →+* B :=
  eval₂Hom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom) fun o => o.elim 1 fun p => Y p.1 p.2

example (Y : Matrix (Fin k) (Fin n) B) : f5rep_evalS Y (X none) = 1 := by simp [f5rep_evalS]

/-- Evaluation of the Plücker ring at `Y`: `p_J ↦ det Y_J`.
Source: EGA I, §9.8.1. -/
def f5rep_epsP (Y : Matrix (Fin k) (Fin n) B) : f5_PluckerRing k n →+* B :=
  (f5rep_evalS Y).comp (f5_pluckerHom k n).range.val.toRingHom

example (Y : Matrix (Fin k) (Fin n) B) (x : f5_PluckerRing k n) :
    f5rep_epsP Y x = f5rep_evalS Y x.1 := rfl

theorem f5rep_epsP_apply (Y : Matrix (Fin k) (Fin n) B) (x : f5_PluckerRing k n) :
    f5rep_epsP Y x = f5rep_evalS Y x.1 := rfl

theorem f5rep_epsP_minorP (Y : Matrix (Fin k) (Fin n) B) (u : Fin k → Fin n) :
    f5rep_epsP Y (f5rep_minorP k n u) = (Matrix.of fun a c => Y a (u c)).det := by
  change f5rep_evalS Y (X none * f5rep_minorAt u) = _
  rw [map_mul, f5rep_minorAt, RingHom.map_det]
  simp only [f5rep_evalS, eval₂Hom_X', Option.elim_none, one_mul]
  congr 1
  ext a c
  simp

theorem f5rep_epsP_pluckerCoord (Y : Matrix (Fin k) (Fin n) B) (J : f5_PluckerIndex k n) :
    f5rep_epsP Y (f5_pluckerCoord k n J) = (f5rep_cols Y J).det := by
  rw [← f5rep_minorP_orderEmb, f5rep_epsP_minorP]
  rfl

theorem f5rep_epsP_surj (Y : Matrix (Fin k) (Fin n) B)
    (q : MvPolynomial (f5_PluckerIndex k n) (ULift.{0} ℤ)) :
    f5rep_epsP Y (f5_pluckerSurj k n q) =
      eval₂ ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom)
        (fun J => (f5rep_cols Y J).det) q := by
  change ((f5rep_epsP Y).comp (f5_pluckerSurj k n).toRingHom) q =
    eval₂Hom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom)
      (fun J => (f5rep_cols Y J).det) q
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, eval₂Hom_C]
    change f5rep_evalS Y (f5_pluckerHom k n (C r)) = _
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, f5rep_evalS,
      eval₂Hom_C]
    rfl
  · intro J
    simp only [RingHom.comp_apply, eval₂Hom_X']
    exact f5rep_epsP_pluckerCoord Y J


theorem f5rep_eval₂_smul_of_isHomogeneous {σ R : Type} [CommRing R] (φ : R →+* B) (v : σ → B)
    (c : B) {q : MvPolynomial σ R} {d : ℕ} (hq : q.IsHomogeneous d) :
    eval₂ φ (fun i => c * v i) q = c ^ d * eval₂ φ v q := by
  classical
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i ∈ s.support, s i = d := by
    have := hq (mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum] at this
    simpa using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem f5rep_cols_mul (g : Matrix (Fin k) (Fin k) B) (Y : Matrix (Fin k) (Fin n) B)
    (J : f5_PluckerIndex k n) : f5rep_cols (g * Y) J = g * f5rep_cols Y J := by
  ext a c
  simp [f5rep_cols, Matrix.mul_apply]

theorem f5rep_epsP_mul_left (g : Matrix (Fin k) (Fin k) B) (Y : Matrix (Fin k) (Fin n) B) {d : ℕ}
    {m : f5_PluckerRing k n} (hm : m ∈ f5_pluckerGrading k n d) :
    f5rep_epsP (g * Y) m = g.det ^ d * f5rep_epsP Y m := by
  obtain ⟨q, hq, rfl⟩ := hm
  change f5rep_epsP (g * Y) (f5_pluckerSurj k n q) = g.det ^ d * f5rep_epsP Y (f5_pluckerSurj k n q)
  rw [f5rep_epsP_surj, f5rep_epsP_surj]
  simp only [f5rep_cols_mul, Matrix.det_mul]
  exact f5rep_eval₂_smul_of_isHomogeneous _ _ _ ((mem_homogeneousSubmodule _ _).mp hq)


/-! ### Ring maps out of the chart rings -/

/-- The ring map `A_{(f)} → B` induced by the evaluation at `Y`, when `f` goes to a unit.
Source: EGA II, §2.3 (the affine opens `D₊(f)` of `Proj`). -/
def f5rep_awayHom (Y : Matrix (Fin k) (Fin n) B) {f : f5_PluckerRing k n}
    (hf : IsUnit (f5rep_epsP Y f)) : Away (f5_pluckerGrading k n) f →+* B :=
  (IsLocalization.Away.lift f hf).comp
    (algebraMap (Away (f5_pluckerGrading k n) f) (Localization.Away f))

example (Y : Matrix (Fin k) (Fin n) B) {f : f5_PluckerRing k n}
    (hf : IsUnit (f5rep_epsP Y f)) : f5rep_awayHom Y hf 1 = 1 := map_one _

theorem f5rep_awayHom_mk (Y : Matrix (Fin k) (Fin n) B) {f : f5_PluckerRing k n}
    (hf : IsUnit (f5rep_epsP Y f)) {d : ℕ} (hf' : f ∈ f5_pluckerGrading k n d) (m : ℕ)
    (a : f5_PluckerRing k n) (ha : a ∈ f5_pluckerGrading k n (m • d)) :
    f5rep_awayHom Y hf (Away.mk _ hf' m a ha) * f5rep_epsP Y f ^ m = f5rep_epsP Y a := by
  rw [f5rep_awayHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk']
  have := (IsLocalization.lift_mk'_spec (M := Submonoid.powers f)
    (S := Localization.Away f) (g := f5rep_epsP Y) (fun y => by
      obtain ⟨_, j, rfl⟩ := y
      change IsUnit (f5rep_epsP Y (f ^ j))
      rw [map_pow]; exact hf.pow j) a
    (IsLocalization.lift _ (IsLocalization.mk' (Localization.Away f) a ⟨f ^ m, _⟩))
    ⟨f ^ m, ⟨m, rfl⟩⟩).mp rfl
  rw [map_pow] at this
  rw [this, mul_comm]
  rfl

/-- Two ring maps out of a chart ring agree when they agree on the fractions `a / f ^ m`. -/
theorem f5rep_away_ringHom_ext {f : f5_PluckerRing k n} {d : ℕ}
    (hf' : f ∈ f5_pluckerGrading k n d) {φ ψ : Away (f5_pluckerGrading k n) f →+* B}
    (h : ∀ m a ha, φ (Away.mk _ hf' m a ha) = ψ (Away.mk _ hf' m a ha)) : φ = ψ := by
  ext z
  obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective _ hf' z
  exact h m a ha

/-- The awayHom is characterized by its values on fractions. -/
theorem f5rep_awayHom_eq (Y : Matrix (Fin k) (Fin n) B) {f : f5_PluckerRing k n}
    (hf : IsUnit (f5rep_epsP Y f)) {d : ℕ} (hf' : f ∈ f5_pluckerGrading k n d)
    (φ : Away (f5_pluckerGrading k n) f →+* B)
    (h : ∀ m a ha, φ (Away.mk _ hf' m a ha) * f5rep_epsP Y f ^ m = f5rep_epsP Y a) :
    φ = f5rep_awayHom Y hf := by
  refine f5rep_away_ringHom_ext hf' fun m a ha => ?_
  rw [← (hf.pow m).mul_left_inj, h, f5rep_awayHom_mk]

theorem f5rep_awayHom_mul_left (g : Matrix (Fin k) (Fin k) B) (hg : IsUnit g.det)
    (Y : Matrix (Fin k) (Fin n) B) {f : f5_PluckerRing k n} {d : ℕ}
    (hf' : f ∈ f5_pluckerGrading k n d) (hf : IsUnit (f5rep_epsP Y f))
    (hgf : IsUnit (f5rep_epsP (g * Y) f)) :
    f5rep_awayHom (g * Y) hgf = f5rep_awayHom Y hf := by
  symm
  refine f5rep_awayHom_eq _ hgf hf' _ fun m a ha => ?_
  have h := f5rep_awayHom_mk Y hf hf' m a ha
  rw [f5rep_epsP_mul_left g Y hf', f5rep_epsP_mul_left g Y ha, smul_eq_mul, ← h, pow_mul]
  ring

theorem f5rep_awayHom_comp_awayMap (Y : Matrix (Fin k) (Fin n) B) {f g x : f5_PluckerRing k n}
    {d e : ℕ} (hf' : f ∈ f5_pluckerGrading k n d) (hg' : g ∈ f5_pluckerGrading k n e)
    (hx : x = f * g) (hf : IsUnit (f5rep_epsP Y f)) (hxu : IsUnit (f5rep_epsP Y x)) :
    (f5rep_awayHom Y hxu).comp (awayMap _ hg' hx) = f5rep_awayHom Y hf := by
  have hgu : IsUnit (f5rep_epsP Y g) := by
    rw [hx, map_mul] at hxu; exact isUnit_of_mul_isUnit_right hxu
  have hx' : f5rep_epsP Y x = f5rep_epsP Y f * f5rep_epsP Y g := by rw [hx, map_mul]
  refine f5rep_awayHom_eq _ hf hf' _ fun m a ha => ?_
  have h := f5rep_awayHom_mk Y hxu (hx ▸ SetLike.mul_mem_graded hf' hg') m (a * g ^ m)
    (by rw [smul_add]; exact SetLike.mul_mem_graded ha (SetLike.pow_mem_graded m hg'))
  rw [RingHom.comp_apply, awayMap_mk, ← (hgu.pow m).mul_left_inj]
  calc _ = f5rep_awayHom Y hxu (Away.mk _ (hx ▸ SetLike.mul_mem_graded hf' hg') m (a * g ^ m)
        (by rw [smul_add]; exact SetLike.mul_mem_graded ha (SetLike.pow_mem_graded m hg'))) *
        f5rep_epsP Y x ^ m := by rw [hx', mul_pow]; ring
    _ = _ := h
    _ = _ := by rw [map_mul, map_pow]


/-! ### Morphisms into the charts -/

theorem f5rep_awayι_congr {f : f5_PluckerRing k n} {d d' : ℕ} (h : f ∈ f5_pluckerGrading k n d)
    (h' : f ∈ f5_pluckerGrading k n d') (hd : 0 < d) (hd' : 0 < d') :
    Proj.awayι (f5_pluckerGrading k n) f h hd = Proj.awayι (f5_pluckerGrading k n) f h' hd' := rfl

/-- The morphism `Spec B → D₊(f) ⊆ Proj` induced by the evaluation at `Y`.
Source: EGA II, §2.3 (the affine opens `D₊(f)` of `Proj`). -/
def f5rep_awayMor (Y : Matrix (Fin k) (Fin n) B) {f : f5_PluckerRing k n} {d : ℕ}
    (hf' : f ∈ f5_pluckerGrading k n d) (hd : 0 < d) (hf : IsUnit (f5rep_epsP Y f)) :
    Spec (CommRingCat.of B) ⟶ Proj (f5_pluckerGrading k n) :=
  Spec.map (CommRingCat.ofHom (f5rep_awayHom Y hf)) ≫ Proj.awayι _ f hf' hd

example (Y : Matrix (Fin k) (Fin n) B) {f : f5_PluckerRing k n} {d : ℕ}
    (hf' : f ∈ f5_pluckerGrading k n d) (hd : 0 < d) (hf : IsUnit (f5rep_epsP Y f)) :
    f5rep_awayMor Y hf' hd hf = Spec.map (CommRingCat.ofHom (f5rep_awayHom Y hf)) ≫
      Proj.awayι _ f hf' hd := rfl

theorem f5rep_awayMor_congr {Y Y' : Matrix (Fin k) (Fin n) B} (hY : Y = Y')
    {f : f5_PluckerRing k n} {d : ℕ} (hf' : f ∈ f5_pluckerGrading k n d) (hd : 0 < d)
    (hf : IsUnit (f5rep_epsP Y f)) (hf2 : IsUnit (f5rep_epsP Y' f)) :
    f5rep_awayMor Y hf' hd hf = f5rep_awayMor Y' hf' hd hf2 := by
  subst hY; rfl

theorem f5rep_awayMor_mul_left (g : Matrix (Fin k) (Fin k) B) (hg : IsUnit g.det)
    (Y : Matrix (Fin k) (Fin n) B) {f : f5_PluckerRing k n} {d : ℕ}
    (hf' : f ∈ f5_pluckerGrading k n d) (hd : 0 < d) (hf : IsUnit (f5rep_epsP Y f))
    (hgf : IsUnit (f5rep_epsP (g * Y) f)) :
    f5rep_awayMor (g * Y) hf' hd hgf = f5rep_awayMor Y hf' hd hf := by
  rw [f5rep_awayMor, f5rep_awayMor, f5rep_awayHom_mul_left g hg Y hf' hf hgf]

theorem f5rep_awayMor_mul (Y : Matrix (Fin k) (Fin n) B) {f g : f5_PluckerRing k n} {d e : ℕ}
    (hf' : f ∈ f5_pluckerGrading k n d) (hg' : g ∈ f5_pluckerGrading k n e) (hd : 0 < d)
    (hf : IsUnit (f5rep_epsP Y f)) (hxu : IsUnit (f5rep_epsP Y (f * g))) :
    f5rep_awayMor Y hf' hd hf =
      f5rep_awayMor Y (SetLike.mul_mem_graded hf' hg') (hd.trans_le (d.le_add_right e)) hxu := by
  rw [f5rep_awayMor, f5rep_awayMor, ← f5rep_awayHom_comp_awayMap Y hf' hg' rfl hf hxu,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]

theorem f5rep_awayMor_overlap (Y : Matrix (Fin k) (Fin n) B) {f g : f5_PluckerRing k n} {d e : ℕ}
    (hf' : f ∈ f5_pluckerGrading k n d) (hg' : g ∈ f5_pluckerGrading k n e) (hd : 0 < d)
    (he : 0 < e) (hf : IsUnit (f5rep_epsP Y f)) (hg : IsUnit (f5rep_epsP Y g)) :
    f5rep_awayMor Y hf' hd hf = f5rep_awayMor Y hg' he hg := by
  have hfg : IsUnit (f5rep_epsP Y (f * g)) := by rw [map_mul]; exact hf.mul hg
  have hgf : IsUnit (f5rep_epsP Y (g * f)) := by rw [map_mul]; exact hg.mul hf
  rw [f5rep_awayMor_mul Y hf' hg' hd hf hfg, f5rep_awayMor_mul Y hg' hf' he hg hgf]
  have hc : f * g = g * f := mul_comm f g
  have key : ∀ (x : f5_PluckerRing k n) (hx : x = g * f) (h1 : x ∈ f5_pluckerGrading k n (d + e))
      (hd1 : 0 < d + e) (hu : IsUnit (f5rep_epsP Y x)),
      f5rep_awayMor Y h1 hd1 hu = f5rep_awayMor Y (SetLike.mul_mem_graded hg' hf')
        (he.trans_le (e.le_add_right d)) hgf := by
    rintro x rfl h1 hd1 hu
    rfl
  exact key _ hc _ _ _


/-! ### Chart morphisms of normalized matrices -/

theorem f5rep_epsP_normMat_self (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → B) :
    f5rep_epsP (f5rep_normMat I y) (f5_pluckerCoord k n I) = 1 := by
  rw [f5rep_epsP_pluckerCoord]
  have : f5rep_cols (f5rep_normMat I y) I = 1 := by
    ext a b
    rw [f5rep_cols, Matrix.of_apply, f5rep_normMat_orderEmb, Matrix.one_apply]
    simp only [eq_comm]
  rw [this, Matrix.det_one]

theorem f5rep_epsP_normMat_isUnit (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → B) :
    IsUnit (f5rep_epsP (f5rep_normMat I y) (f5_pluckerCoord k n I)) := by
  rw [f5rep_epsP_normMat_self]; exact isUnit_one

/-- The morphism `Spec B → D₊(p_I)` of chart coordinates `y`.
Source: EGA I, §9.7.3; Stacks Project, Tag 089T. -/
def f5rep_chartMor (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → B) :
    Spec (CommRingCat.of B) ⟶ Proj (f5_pluckerGrading k n) :=
  f5rep_awayMor (f5rep_normMat I y) (f5rep_pluckerCoord_mem' I) Nat.one_pos
    (f5rep_epsP_normMat_isUnit I y)

example (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → B) :
    f5rep_chartMor I y = f5rep_awayMor (f5rep_normMat I y) (f5rep_pluckerCoord_mem' I)
      Nat.one_pos (f5rep_epsP_normMat_isUnit I y) := rfl

/-- The chart morphisms agree on overlaps, through the transition of coordinates. -/
theorem f5rep_chartMor_transition (I J : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → B)
    (h : IsUnit (f5rep_cols (f5rep_normMat I y) J).det) :
    f5rep_chartMor J (f5rep_transition I J y) = f5rep_chartMor I y := by
  have hJ : IsUnit (f5rep_epsP (f5rep_normMat I y) (f5_pluckerCoord k n J)) := by
    rwa [f5rep_epsP_pluckerCoord]
  have hg : IsUnit (f5rep_cols (f5rep_normMat I y) J)⁻¹.det := by
    rw [Matrix.det_nonsing_inv]; exact h.ringInverse
  rw [f5rep_chartMor, f5rep_chartMor,
    f5rep_awayMor_overlap _ (f5rep_pluckerCoord_mem' I) (f5rep_pluckerCoord_mem' J) Nat.one_pos
      Nat.one_pos _ hJ,
    f5rep_awayMor_congr (f5rep_normMat_transition I J y h) _ _ _
      (by rw [← f5rep_normMat_transition I J y h]; exact f5rep_epsP_normMat_isUnit J _),
    f5rep_awayMor_mul_left _ hg]


theorem f5rep_eval_comp_ev (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → B) :
    (eval₂Hom (Int.castRingHom B) y).comp (f5rep_ev k n I) = f5rep_evalS (f5rep_normMat I y) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [f5rep_ev, f5rep_evalS, RingHom.comp_apply, eval₂Hom_C]
    exact map_intCast (eval₂Hom (Int.castRingHom B) y) _
  · rintro (_ | ⟨a, j⟩)
    · simp [f5rep_ev, f5rep_evalS]
    · simp [f5rep_ev, f5rep_evalS, f5rep_normMat]
      rfl

theorem f5rep_awayHom_normMat (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → B) :
    f5rep_awayHom (f5rep_normMat I y) (f5rep_epsP_normMat_isUnit I y) =
      (eval₂Hom (Int.castRingHom B) y).comp (f5rep_chartToPoly k n I) := by
  symm
  refine f5rep_awayHom_eq _ _ (f5rep_pluckerCoord_mem' I) _ fun m a ha => ?_
  rw [RingHom.comp_apply, f5rep_chartToPoly_mk, f5rep_epsP_normMat_self, one_pow, mul_one,
    f5rep_evP_apply, ← RingHom.comp_apply, f5rep_eval_comp_ev]
  rfl

theorem f5rep_chartToPoly_polyToChart_apply (I : f5_PluckerIndex k n)
    (p : MvPolynomial (f5rep_ChartVar k n I) ℤ) :
    f5rep_chartToPoly k n I (f5rep_polyToChart k n I p) = p :=
  RingHom.congr_fun (f5rep_chartToPoly_polyToChart I) p

theorem f5rep_polyToChart_chartToPoly (I : f5_PluckerIndex k n) (z : f5rep_ChartRing k n I) :
    f5rep_polyToChart k n I (f5rep_chartToPoly k n I z) = z :=
  (f5rep_chartRingEquiv k n I).symm_apply_apply z

theorem f5rep_chartMor_eq (I : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → B) :
    f5rep_chartMor I y = Spec.map (CommRingCat.ofHom
      ((eval₂Hom (Int.castRingHom B) y).comp (f5rep_chartToPoly k n I))) ≫
      Proj.awayι _ _ (f5rep_pluckerCoord_mem' I) Nat.one_pos := by
  rw [f5rep_chartMor, f5rep_awayMor, f5rep_awayHom_normMat]

theorem f5rep_chartMor_injective (I : f5_PluckerIndex k n) :
    Function.Injective (f5rep_chartMor (B := B) I) := by
  intro y y' h
  rw [f5rep_chartMor_eq, f5rep_chartMor_eq, cancel_mono] at h
  have h' := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  simp only [CommRingCat.hom_ofHom] at h'
  funext v
  have := congrArg (fun φ => φ (f5rep_polyToChart k n I (X v))) h'
  simpa [f5rep_chartToPoly_polyToChart_apply] using this


/-- Every morphism from an affine scheme into the chart of index `I` is a chart morphism. -/
theorem f5rep_exists_chartMor (I : f5_PluckerIndex k n)
    (z : Spec (CommRingCat.of B) ⟶ Proj (f5_pluckerGrading k n))
    (hz : Set.range z ⊆ (Proj.basicOpen (f5_pluckerGrading k n) (f5_pluckerCoord k n I) :
      Set (Proj (f5_pluckerGrading k n)))) :
    ∃ y, f5rep_chartMor I y = z := by
  have hr : Set.range z ⊆
      Set.range (Proj.awayι _ _ (f5rep_pluckerCoord_mem' I) Nat.one_pos) := by
    rw [← Scheme.Hom.coe_opensRange (Proj.awayι _ _ (f5rep_pluckerCoord_mem' I) Nat.one_pos),
      Proj.opensRange_awayι]; exact hz
  set w := IsOpenImmersion.lift (Proj.awayι _ _ (f5rep_pluckerCoord_mem' I) Nat.one_pos) z hr
  set ψ := Spec.preimage w
  refine ⟨fun v => ψ.hom (f5rep_polyToChart k n I (X v)), ?_⟩
  rw [f5rep_chartMor_eq]
  have h1 : eval₂Hom (Int.castRingHom B) (fun v => ψ.hom (f5rep_polyToChart k n I (X v))) =
      ψ.hom.comp (f5rep_polyToChart k n I) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [eq_intCast, map_intCast]
    · intro v
      simp
  have h2 : (eval₂Hom (Int.castRingHom B)
      (fun v => ψ.hom (f5rep_polyToChart k n I (X v)))).comp (f5rep_chartToPoly k n I) = ψ.hom := by
    rw [h1, RingHom.comp_assoc]
    ext z
    simp [f5rep_polyToChart_chartToPoly]
  rw [h2, CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]

/-- If a chart morphism lands in the chart of index `J`, the `J`-minor of its normalized matrix
is a unit. -/
theorem f5rep_isUnit_of_chartMor_range (I J : f5_PluckerIndex k n) (y : f5rep_ChartVar k n I → B)
    (h : Set.range (f5rep_chartMor I y) ⊆
      (Proj.basicOpen (f5_pluckerGrading k n) (f5_pluckerCoord k n J) :
        Set (Proj (f5_pluckerGrading k n)))) :
    IsUnit (f5rep_cols (f5rep_normMat I y) J).det := by
  have htop : f5rep_chartMor I y ⁻¹ᵁ
      Proj.basicOpen (f5_pluckerGrading k n) (f5_pluckerCoord k n J) = ⊤ :=
    top_unique fun x _ => h ⟨x, rfl⟩
  rw [f5rep_chartMor, f5rep_awayMor, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ (f5rep_pluckerCoord_mem' I) Nat.one_pos
      (f5rep_pluckerCoord_mem' J) Nat.one_pos, SpecMap_preimage_basicOpen] at htop
  have hspan := (PrimeSpectrum.iSup_basicOpen_eq_top_iff (ι := Unit)
    (f := fun _ => (CommRingCat.ofHom (f5rep_awayHom (f5rep_normMat I y)
      (f5rep_epsP_normMat_isUnit I y))) (Away.isLocalizationElem (f5rep_pluckerCoord_mem' I)
        (f5rep_pluckerCoord_mem' J)))).mp (by rw [iSup_const]; exact htop)
  rw [Set.range_const, Ideal.span_singleton_eq_top] at hspan
  have hm := f5rep_awayHom_mk (f5rep_normMat I y) (f5rep_epsP_normMat_isUnit I y)
    (f5rep_pluckerCoord_mem' I) 1 (f5_pluckerCoord k n J ^ 1)
    (by simpa using f5rep_pluckerCoord_mem' J)
  have hm' : f5rep_epsP (f5rep_normMat I y) (f5_pluckerCoord k n J ^ 1) =
      (f5rep_cols (f5rep_normMat I y) J).det := by
    rw [map_pow, pow_one, f5rep_epsP_pluckerCoord]
  rw [f5rep_epsP_normMat_self, one_pow, mul_one, hm'] at hm
  rw [← hm]
  exact hspan

end HodgeLean.Foundations.Algebraic

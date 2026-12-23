module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackCenteredSheet
public import HodgeLean.Foundations.Library.Families.SmoothPullbackChartsDefs
public import HodgeLean.Foundations.Library.Families.RelativeTorusExponentialDefs
public import Mathlib.Analysis.Analytic.Constructions
import HodgeLean.Foundations.AnalyticDivisorAlgebraic3
import HodgeLean.Foundations.Library.Families.PointDerivationLift
import HodgeLean.Foundations.Library.Hilbert.ComplexPointsPullback
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # Proof targets for ambient coordinates and multiplication in a centered étale sheet -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory Set Filter Topology TopologicalSpace
open CategoryTheory.CartesianMonoidalCategory (toUnit)
open CategoryTheory.Limits
open HodgeLean.Foundations.Library.Hilbert
open scoped TensorProduct
open HodgeLean.Adapters HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

open RelativeTorusExponential (pointInPullback)

private theorem exists_finite_coefficient_eval {R : Type} [CommRing R] {r : ℕ}
    {I : Type} [Fintype I] (p : I → Polynomial (MvPolynomial (Fin r) R)) :
    ∃ (m : ℕ) (c : Fin m → R)
      (K : (i : I) → ((Fin m → ℂ) × (Fin r → ℂ)) → (Fin ((p i).natDegree + 1) → ℂ)),
      (∀ i z, AnalyticAt ℂ (K i) z) ∧
      ∀ (ψ : R →+* ℂ) (v : Fin r → ℂ) i j,
        K i (ψ ∘ c, v) j = MvPolynomial.eval₂Hom ψ v ((p i).coeff j) := by
  classical
  let C := Finset.univ.biUnion fun i : I ↦
    (Finset.range ((p i).natDegree + 1)).biUnion fun j ↦
      ((p i).coeff j).support.image ((p i).coeff j).coeff
  let E := Fintype.equivFin ↥C
  let c := fun j ↦ (E.symm j).val
  let K (i : I) (z : (Fin (Fintype.card ↥C) → ℂ) × (Fin r → ℂ))
      (j : Fin ((p i).natDegree + 1)) : ℂ :=
    ∑ d ∈ ((p i).coeff j).support,
      (if hd : (((p i).coeff j).coeff d) ∈ C then z.1 (E ⟨_, hd⟩) else 0) *
        ∏ a ∈ d.support, z.2 a ^ d a
  refine ⟨_, c, K, ?_, ?_⟩
  · intro i z
    apply AnalyticAt.pi
    intro j
    apply Finset.analyticAt_fun_sum
    intro d _
    apply AnalyticAt.mul
    · split
      · exact ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt z.1).comp analyticAt_fst
      · exact analyticAt_const
    · apply Finset.analyticAt_fun_prod
      intro a _
      exact (((ContinuousLinearMap.proj (R := ℂ) a).analyticAt z.2).comp analyticAt_snd).pow _
  · intro ψ v i j
    change K i (ψ ∘ c, v) j = (((p i).coeff j).eval₂ ψ v)
    rw [MvPolynomial.eval₂_eq]
    apply Finset.sum_congr rfl
    intro d hd
    have hC : (((p i).coeff j).coeff d) ∈ C :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_range.mpr j.isLt, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩⟩
    rw [dif_pos hC]
    simp only [Function.comp_apply, c, Equiv.symm_apply_apply]

private theorem specialize_universal_coefficients {R : Type} [CommRing R]
    (p : Polynomial R) (φ : R →+* ℂ) :
    Polynomial.mvFamilySpecialization (s2e_c11_universalCoefficientPolynomial (p.natDegree + 1))
      (fun j ↦ φ (p.coeff j)) = p.map φ := by
  ext j
  by_cases hj : j < p.natDegree + 1
  · simp only [Polynomial.mvFamilySpecialization, s2e_c11_universalCoefficientPolynomial,
      Polynomial.coeff_map, Polynomial.ofFn_coeff_eq_val_of_lt _ hj, MvPolynomial.eval_X]
  · rw [Polynomial.mvFamilySpecialization, Polynomial.coeff_map, Polynomial.coeff_map,
      s2e_c11_universalCoefficientPolynomial,
      Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : p.natDegree + 1 ≤ j), map_zero,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

private theorem exists_analytic_etale_evaluations {T R D : Type} [TopologicalSpace T]
    [CommRing R] [CommRing D] {r k : ℕ} (a : MvPolynomial (Fin r) R →+* D) (ha : a.Etale)
    (d : Fin k → D) (t₀ : T) (φ : T → D →+* ℂ)
    (hφ : ∀ x, ContinuousAt (fun t ↦ φ t x) t₀)
    (ψ : T → R →+* ℂ) (v : T → (Fin r → ℂ))
    (heval : ∀ᶠ t in 𝓝 t₀, (φ t).comp a = MvPolynomial.eval₂Hom (ψ t) (v t)) :
    ∃ (m : ℕ) (c : Fin m → R) (G : (Fin m → ℂ) × (Fin r → ℂ) → (Fin k → ℂ)),
      AnalyticAt ℂ G (ψ t₀ ∘ c, v t₀) ∧
        ∀ᶠ t in 𝓝 t₀, G (ψ t ∘ c, v t) = fun i ↦ φ t (d i) := by
  classical
  let P := MvPolynomial (Fin r) R
  letI : Algebra P D := a.toAlgebra
  letI : Algebra.Etale P D := ha.toAlgebra
  let Q := RingHom.ker (φ t₀)
  letI : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨s, hs, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := P) Q
  let E := Localization.Away s
  letI := hstd
  let F : StandardEtalePresentation P E := Nonempty.some inferInstance
  let h₀ : φ t₀ s ≠ 0 := hs
  let lift (t : T) : E →+* ℂ := if ht : φ t s ≠ 0 then
    IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr ht)
    else IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr h₀)
  have hlift {t : T} (ht : φ t s ≠ 0) (x : D) : lift t (algebraMap D E x) = φ t x := by
    unfold lift
    rw [dif_pos ht, IsLocalization.Away.lift_eq]
  have hnz : ∀ᶠ t in 𝓝 t₀, φ t s ≠ 0 := (hφ s).eventually_ne h₀
  have hliftCont (x : E) : ContinuousAt (fun t ↦ lift t x) t₀ := by
    obtain ⟨⟨y, z⟩, he⟩ := IsLocalization.surj (Submonoid.powers s) x
    obtain ⟨n, hn⟩ := z.property
    have hformula : (fun t ↦ lift t x) =ᶠ[𝓝 t₀] fun t ↦ φ t y / (φ t s)^n := by
      filter_upwards [hnz] with t ht
      have hz : (z : D) = s^n := hn.symm
      have h := congrArg (lift t) he
      rw [map_mul, hlift ht, hlift ht, hz, map_pow] at h
      exact (eq_div_iff (pow_ne_zero _ ht)).2 h
    exact ((hφ y).div ((hφ s).pow n) (pow_ne_zero _ h₀)).congr hformula.symm
  let root := fun t ↦ lift t F.x
  let base := fun t ↦ (lift t).comp ((algebraMap P E) : P →+* E)
  have hbase : ∀ᶠ t in 𝓝 t₀, base t = MvPolynomial.eval₂Hom (ψ t) (v t) := by
    filter_upwards [hnz, heval] with t ht he
    apply RingHom.ext
    intro z
    change lift t (algebraMap P E z) = _
    rw [IsScalarTower.algebraMap_apply P D E, hlift ht]
    exact DFunLike.congr_fun he z
  have hpoly (t : T) (p : Polynomial P) :
      Polynomial.eval₂ (base t) (root t) p = lift t (Polynomial.aeval F.x p) :=
    (Polynomial.hom_eval₂ (p := p) (f := algebraMap P E) (g := lift t) F.x).symm
  have hroot (t : T) : Polynomial.eval₂ (base t) (root t) F.f = 0 := by
    rw [hpoly, F.hasMap.1, map_zero]
  have hsimple : Polynomial.eval₂ (base t₀) (root t₀) F.f.derivative ≠ 0 := by
    rw [hpoly]
    exact isUnit_iff_ne_zero.mp ((F.hasMap.isUnit_derivative_f).map (lift t₀))
  have hden (t : T) : Polynomial.eval₂ (base t) (root t) F.g ≠ 0 := by
    rw [hpoly]
    exact isUnit_iff_ne_zero.mp (F.hasMap.2.map (lift t))
  choose num deg hnum using fun i ↦ F.exists_mul_aeval_x_g_pow_eq_aeval_x (algebraMap D E (d i))
  let polys : Sum Bool (Fin k) → Polynomial P := Sum.elim (fun b ↦ if b then F.g else F.f) num
  obtain ⟨m, c, K, hK, hKe⟩ := exists_finite_coefficient_eval polys
  let w : T → (Fin m → ℂ) × (Fin r → ℂ) := fun t ↦ (ψ t ∘ c, v t)
  let Eqn (i : Sum Bool (Fin k)) := Polynomial.mvFamilyEquation
    (s2e_c11_universalCoefficientPolynomial ((polys i).natDegree + 1))
  have hEqn (i : Sum Bool (Fin k)) (t : T)
      (ht : base t = MvPolynomial.eval₂Hom (ψ t) (v t)) (z : ℂ) :
      Eqn i (K i (w t), z) = Polynomial.eval₂ (base t) z (polys i) := by
    have hK' : K i (w t) = fun (j : Fin ((polys i).natDegree + 1)) ↦
        base t ((polys i).coeff j) := by
      funext j
      rw [ht]
      exact hKe (ψ t) (v t) i j
    change (Polynomial.mvFamilySpecialization _ (K i (w t))).eval z = _
    rw [hK', specialize_universal_coefficients, Polynomial.eval_map]
  let f : Sum Bool (Fin k) := .inl false
  let g : Sum Bool (Fin k) := .inl true
  have hf : polys f = F.f := rfl
  have hg : polys g = F.g := rfl
  have hroot₀ : Eqn f (K f (w t₀), root t₀) = 0 := by
    rw [hEqn f t₀ hbase.self_of_nhds, hf, hroot]
  have hK₀ : K f (w t₀) = fun (j : Fin ((polys f).natDegree + 1)) ↦
      base t₀ ((polys f).coeff j) := by
    funext j
    rw [hbase.self_of_nhds]
    exact hKe (ψ t₀) (v t₀) f j
  have hfderiv : fderiv ℂ (Eqn f) (K f (w t₀), root t₀) (0, 1) ≠ 0 := by
    have h := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1)
      (Polynomial.fderiv_mvFamilyEquation_comp_inr
        (s2e_c11_universalCoefficientPolynomial ((polys f).natDegree + 1)) (K f (w t₀), root t₀))
    change fderiv ℂ (Eqn f) (K f (w t₀), root t₀) (0, 1) = _ at h
    rw [h]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul]
    rw [hK₀, specialize_universal_coefficients, Polynomial.derivative_map, Polynomial.eval_map, hf]
    exact hsimple
  obtain ⟨τ, hτ, hτ₀, hτeq⟩ :=
    HodgeLean.Foundations.AnalyticDivisorAlgebraic3.spec_exists_analytic_implicit
      (Polynomial.analyticAt_mvFamilyEquation _ _) hroot₀ hfderiv
  have hct : ContinuousAt (fun t ↦ (K f (w t), root t)) t₀ := by
    have hKf : (fun t ↦ K f (w t)) =ᶠ[𝓝 t₀]
        fun t (j : Fin ((polys f).natDegree + 1)) ↦ base t ((polys f).coeff j) := by
      filter_upwards [hbase] with t ht
      funext j
      rw [ht]
      exact hKe (ψ t) (v t) f j
    exact ((continuousAt_pi.mpr (fun j ↦ hliftCont _)).congr hKf.symm).prodMk (hliftCont F.x)
  have htau : ∀ᶠ t in 𝓝 t₀, τ (K f (w t)) = root t := by
    filter_upwards [hct.eventually hτeq, hbase] with t ht hb
    apply ht.mp
    change Eqn f (K f (w t), root t) = 0
    rw [hEqn f t hb, hf, hroot]
  let J (i : Sum Bool (Fin k)) (z : (Fin m → ℂ) × (Fin r → ℂ)) := Eqn i (K i z, τ (K f z))
  have hτK : AnalyticAt ℂ (fun z ↦ τ (K f z)) (w t₀) :=
    hτ.comp (f := K f) (x := w t₀) (hK f _)
  have hJ (i) : AnalyticAt ℂ (J i) (w t₀) :=
    (Polynomial.analyticAt_mvFamilyEquation _ _).comp ((hK i _).prod hτK)
  have hJg : J g (w t₀) ≠ 0 := by
    change Eqn g (K g (w t₀), τ (K f (w t₀))) ≠ 0
    rw [hτ₀, hEqn g t₀ hbase.self_of_nhds, hg]
    exact hden t₀
  refine ⟨m, c, fun z i ↦ J (.inr i) z / J g z ^ deg i,
    .pi fun i ↦ (hJ (.inr i)).div ((hJ g).pow (deg i)) (pow_ne_zero _ hJg), ?_⟩
  filter_upwards [hnz, hbase, htau] with t hn hb ht
  funext i
  change Eqn (.inr i) (K (.inr i) (w t), τ (K f (w t))) /
      Eqn g (K g (w t), τ (K f (w t))) ^ deg i = φ t (d i)
  rw [ht, hEqn _ _ hb, hEqn g _ hb, hg]
  change Polynomial.eval₂ (base t) (root t) (num i) /
      Polynomial.eval₂ (base t) (root t) F.g ^ deg i = φ t (d i)
  apply (div_eq_iff (pow_ne_zero _ (hden t))).2
  have h := congrArg (lift t) (hnum i)
  rw [map_mul, hlift hn, map_pow, ← hpoly, ← hpoly] at h
  exact h.symm

/-- Evaluate any finite list of regular sections on the inverse of the selected centered
sheet by analytic functions of finitely many base evaluations, the section's coordinate values,
and the centered fibre coordinates. -/
theorem exists_ambientEtaleSheet_coordinates_aux
    {B : Type} [TopologicalSpace B] {X M : Over (Spec ↧ℂ)}
    (p : X ⟶ M) (q : B → ComplexPoint M) (hq : Continuous q)
    (s : B → ComplexPoint X) (hs : Continuous s)
    (hsp : ∀ b, Point.map p (s b) = q b)
    (W : M.left.Opens) (V : X.left.Opens) {r k : ℕ}
    (coord : Fin r → Γ(X.left, V)) (hcoord : IsEtaleCoordinateChart p W V coord)
    (sectionToEvaluate : Fin k → Γ(X.left, V))
    (U : Opens B) (b₀ : U)
    (e : OpenPartialHomeomorph (AnalyticPullback p (fun b : U ↦ q b)) (U × (Fin r → ℂ)))
    (hsection : ∀ b : U,
      (⟨(b, s b), hsp b⟩ : AnalyticPullback p (fun t : U ↦ q t)) ∈ e.source)
    (he : ∀ y ∈ e.source, y.1.2 ∈ Point.overOpen V ∧
      e y = (y.1.1, fun i ↦
        Point.evaluate V (coord i) y.1.2 - Point.evaluate V (coord i) (s y.1.1))) :
    ∃ (W₀ : M.left.affineOpens) (_ : W₀.1 ≤ W) (m : ℕ)
      (coeff : Fin m → Γ(M.left, W₀.1))
      (U₀ : Opens U) (N : Opens ((Fin m → ℂ) × (Fin r → ℂ))) (ρ : ℝ)
      (F : ((Fin m → ℂ) × (Fin r → ℂ)) × (Fin r → ℂ) → (Fin k → ℂ)),
      let c : U → (Fin m → ℂ) × (Fin r → ℂ) := fun b ↦
        (fun i ↦ Point.evaluate W₀.1 (coeff i) (q b),
          fun i ↦ Point.evaluate V (coord i) (s b))
      (∀ b : U, q b ∈ Point.overOpen W₀.1) ∧ Continuous c ∧
      b₀ ∈ U₀ ∧ c b₀ ∈ N ∧ 0 < ρ ∧
      AnalyticOnNhd ℂ F ((N : Set _) ×ˢ Metric.ball 0 ρ) ∧
      ∀ b ∈ U₀, c b ∈ N ∧ ∀ v ∈ Metric.ball 0 ρ,
        (b, v) ∈ e.target ∧
        (e.symm (b, v)).1.2 ∈ Point.overOpen V ∧
        F (c b, v) = fun i ↦ Point.evaluate V (sectionToEvaluate i) (e.symm (b, v)).1.2 := by
  classical
  obtain ⟨hV, W₀, hW₀, hVW, a, ha, haC, haX⟩ := hcoord
  let x (b : U) : AnalyticPullback p (fun t : U ↦ q t) := ⟨(b, s b), hsp b⟩
  have hsV (b : U) : s b ∈ Point.overOpen V := (he (x b) (hsection b)).1
  have hqW (b : U) : q b ∈ Point.overOpen W₀.1 := by
    rw [← hsp b]
    exact hVW (hsV b)
  have hex (b : U) : e (x b) = (b, 0) := by
    rw [(he (x b) (hsection b)).2]
    exact Prod.ext rfl (funext fun i ↦ sub_self (Point.evaluate V (coord i) (s b)))
  let z₀ : U × (Fin r → ℂ) := (b₀, 0)
  have hz₀ : z₀ ∈ e.target := by
    change (b₀, 0) ∈ e.target
    rw [← hex b₀]
    exact e.map_source (hsection b₀)
  let back (z : U × (Fin r → ℂ)) := (e.symm z).1.2
  have hbV {z} (hz : z ∈ e.target) : back z ∈ Point.overOpen V :=
    (he (e.symm z) (e.map_target hz)).1
  have hback : ContinuousAt back z₀ :=
    (continuous_snd.comp continuous_subtype_val).continuousAt.comp
      (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hz₀))
  letI : Algebra ℂ Γ(X.left, V) := overSpecAlgebra X V
  letI : Algebra ℂ Γ(M.left, W₀.1) := overSpecAlgebra M W₀.1
  let evD := a3b4a_gysin_affine_point_homeomorph X.hom V hV
  let evR := a3b4a_gysin_affine_point_homeomorph M.hom W₀.1 W₀.2
  let φ (z : U × (Fin r → ℂ)) : Γ(X.left, V) →+* ℂ :=
    if hz : z ∈ e.target then (evD ⟨back z, hbV hz⟩).toRingHom
    else (evD ⟨s b₀, hsV b₀⟩).toRingHom
  have hφ_eq {z} (hz : z ∈ e.target) (d : Γ(X.left, V)) :
      φ z d = Point.evaluate V d (back z) := by
    unfold φ
    rw [dif_pos hz]
    exact a3b4a_gysin_affine_point_homeomorph_apply X.hom V hV ⟨back z, hbV hz⟩ d
  have hφ (d : Γ(X.left, V)) : ContinuousAt (fun z ↦ φ z d) z₀ := by
    have hcont : ContinuousOn (Point.evaluate V d) (Point.overOpen V) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((continuous_affineAlgebraHom_apply _ d).comp evD.continuous).congr fun y ↦
        a3b4a_gysin_affine_point_homeomorph_apply X.hom V hV y d
    have h := ((hcont _ (hbV hz₀)).continuousAt
      ((Point.isOpen_overOpen V).mem_nhds (hbV hz₀))).comp hback
    exact h.congr (Filter.Eventually.mono (e.open_target.mem_nhds hz₀) fun _ hz ↦ (hφ_eq hz d).symm)
  let ψ (z : U × (Fin r → ℂ)) : Γ(M.left, W₀.1) →+* ℂ :=
    (evR ⟨q z.1, hqW z.1⟩).toRingHom
  have hψ (z) (d) : ψ z d = Point.evaluate W₀.1 d (q z.1) :=
    a3b4a_gysin_affine_point_homeomorph_apply M.hom W₀.1 W₀.2 ⟨q z.1, hqW z.1⟩ d
  let ctr (b : U) : Fin r → ℂ := fun i ↦ Point.evaluate V (coord i) (s b)
  let v (z : U × (Fin r → ℂ)) := ctr z.1 + z.2
  have hmap : ∀ᶠ z in 𝓝 z₀, (φ z).comp a = MvPolynomial.eval₂Hom (ψ z) (v z) := by
    filter_upwards [e.open_target.mem_nhds hz₀] with z hz
    have h := (he (e.symm z) (e.map_target hz)).2
    rw [e.right_inv hz] at h
    have hfst : z.1 = (e.symm z).1.1 := congrArg Prod.fst h
    apply MvPolynomial.ringHom_ext
    · intro d
      have hd : a (MvPolynomial.C d) = (p.left.appLE W₀.1 V hVW).hom d :=
        DFunLike.congr_fun haC d
      change φ z (a (MvPolynomial.C d)) = _
      rw [hd, hφ_eq hz, MvPolynomial.eval₂Hom_C, hψ]
      have hp : Point.map p (back z) = q z.1 :=
        (e.symm z).2.trans (congrArg (fun b : U ↦ q b) hfst.symm)
      rw [← hp, Point.evaluate_map]
      exact (Point.evaluate_res hVW (p.left.app W₀.1 d) (back z) (hbV hz)).symm
    · intro i
      change φ z (a (MvPolynomial.X i)) = _
      rw [haX, hφ_eq hz, MvPolynomial.eval₂Hom_X']
      have hi := congrFun (congrArg Prod.snd h) i
      change z.2 i = Point.evaluate V (coord i) (back z) - ctr (e.symm z).1.1 i at hi
      rw [← hfst] at hi
      change Point.evaluate V (coord i) (back z) = ctr z.1 i + z.2 i
      exact (sub_eq_iff_eq_add.mp hi.symm).trans (add_comm _ _)
  obtain ⟨m, coeff, G, hG, hev⟩ :=
    exists_analytic_etale_evaluations a ha sectionToEvaluate z₀ φ hφ ψ v hmap
  let c (b : U) : (Fin m → ℂ) × (Fin r → ℂ) :=
    (fun i ↦ Point.evaluate W₀.1 (coeff i) (q b), ctr b)
  have hc : Continuous c := by
    have cq : Continuous (fun b : U ↦ (⟨q b, hqW b⟩ : Point.overOpen W₀.1)) :=
      (hq.comp continuous_subtype_val).subtype_mk _
    have cs : Continuous (fun b : U ↦ (⟨s b, hsV b⟩ : Point.overOpen V)) :=
      (hs.comp continuous_subtype_val).subtype_mk _
    refine (continuous_pi fun i ↦ ?_).prodMk (continuous_pi fun i ↦ ?_)
    · exact ((continuous_affineAlgebraHom_apply _ (coeff i)).comp
        (evR.continuous.comp cq)).congr fun b ↦ hψ (b, 0) (coeff i)
    · exact ((continuous_affineAlgebraHom_apply _ (coord i)).comp
        (evD.continuous.comp cs)).congr fun b ↦
          a3b4a_gysin_affine_point_homeomorph_apply X.hom V hV ⟨s b, hsV b⟩ (coord i)
  let F (z : ((Fin m → ℂ) × (Fin r → ℂ)) × (Fin r → ℂ)) := G (z.1.1, z.1.2 + z.2)
  have hF : AnalyticAt ℂ F (c b₀, 0) := by
    apply hG.comp_of_eq (f := fun z : ((Fin m → ℂ) × (Fin r → ℂ)) × (Fin r → ℂ) ↦
      (z.1.1, z.1.2 + z.2))
      ((analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_snd.comp analyticAt_fst).add analyticAt_snd))
    exact Prod.ext (funext fun i ↦ (hψ z₀ (coeff i)).symm) (by simp [v, c, z₀])
  obtain ⟨A, hA, D, hD, had⟩ := mem_nhds_prod_iff.mp hF.eventually_analyticAt
  obtain ⟨N, hNA, hNo, hbN⟩ := mem_nhds_iff.mp hA
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ e.target ∧ back z ∈ Point.overOpen V ∧
      F (c z.1, z.2) = fun i ↦ Point.evaluate V (sectionToEvaluate i) (back z) := by
    filter_upwards [hev, e.open_target.mem_nhds hz₀] with z hz hzT
    refine ⟨hzT, hbV hzT, ?_⟩
    change G ((c z.1).1, v z) = _
    rw [show (c z.1).1 = ψ z ∘ coeff from funext fun i ↦ (hψ z (coeff i)).symm, hz]
    exact funext fun i ↦ hφ_eq hzT (sectionToEvaluate i)
  obtain ⟨B₁, hB₁, D₁, hD₁, hbd⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨B₂, hBB, hBo, hbB⟩ := mem_nhds_iff.mp hB₁
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hD hD₁)
  let U₀ : Opens U := ⟨B₂ ∩ c ⁻¹' N, hBo.inter (hNo.preimage hc)⟩
  refine ⟨W₀, hW₀, m, coeff, U₀, ⟨N, hNo⟩, ρ, F, hqW, hc, ⟨hbB, hbN⟩, hbN, hρ, ?_, ?_⟩
  · exact fun z hz ↦ had ⟨hNA hz.1, (hball hz.2).1⟩
  · intro b hb
    refine ⟨hb.2, fun u hu ↦ ?_⟩
    exact hbd ⟨hBB hb.1, (hball hu).2⟩

private theorem exists_affine_pullback_evaluations {T P : Over (Spec ↧ℂ)} {S : Scheme}
    [IsAffine T.left] [IsAffine S] (f : T.left ⟶ S) (π₁ π₂ : P ⟶ T)
    (hp : IsPullback π₁.left π₂.left f f)
    {I : Type} [Fintype I] (d : I → Γ(P.left, ⊤)) :
    ∃ (k : ℕ) (sections : Fin k → Γ(T.left, ⊤))
      (G : ((Fin k → ℂ) × (Fin k → ℂ)) → I → ℂ),
      (∀ i v, AnalyticAt ℂ (fun w ↦ G w i) v) ∧
      ∀ z i, G (fun j ↦ Point.evaluate ⊤ (sections j) (Point.map π₁ z),
          fun j ↦ Point.evaluate ⊤ (sections j) (Point.map π₂ z)) i =
        Point.evaluate ⊤ (d i) z := by
  classical
  let R := Γ(S, ⊤)
  let D := Γ(T.left, ⊤)
  letI : Algebra R D := f.appTop.hom.toAlgebra
  let h := isPushout_appTop_of_isPullback hp
  let ht := CommRingCat.isPushout_tensorProduct R D D
  let iso := ht.isoIsPushout _ _ h
  have hl (a : D) : iso.hom (a ⊗ₜ[R] (1 : D)) = π₁.left.appTop a :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (ht.inl_isoIsPushout_hom _ _ h)) a
  have hr (a : D) : iso.hom ((1 : D) ⊗ₜ[R] a) = π₂.left.appTop a :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (ht.inr_isoIsPushout_hom _ _ h)) a
  have hmul (a b : D) : iso.hom (a ⊗ₜ[R] b) = π₁.left.appTop a * π₂.left.appTop b := by
    rw [← hl, ← hr, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  choose n l r hterms using fun i ↦ TensorProduct.exists_sum_tmul_eq (iso.inv (d i))
  let J := (Σ i : I, Fin (n i)) ⊕ (Σ i : I, Fin (n i))
  let E := Fintype.equivFin J
  let a (i : I) (j : Fin (n i)) := E (.inl ⟨i, j⟩)
  let b (i : I) (j : Fin (n i)) := E (.inr ⟨i, j⟩)
  let sections (j : Fin (Fintype.card J)) : D :=
    Sum.elim (fun ij : Σ i : I, Fin (n i) ↦ l ij.1 ij.2)
      (fun ij : Σ i : I, Fin (n i) ↦ r ij.1 ij.2) (E.symm j)
  let G (v : (Fin (Fintype.card J) → ℂ) × (Fin (Fintype.card J) → ℂ)) (i : I) :=
    ∑ j, v.1 (a i j) * v.2 (b i j)
  refine ⟨_, sections, G, ?_, ?_⟩
  · intro i v
    apply Finset.analyticAt_fun_sum
    intro j _
    exact (((ContinuousLinearMap.proj (R := ℂ) (a i j)).analyticAt v.1).comp
      analyticAt_fst).mul
      (((ContinuousLinearMap.proj (R := ℂ) (b i j)).analyticAt v.2).comp analyticAt_snd)
  · intro z i
    have hd : d i = ∑ j, π₁.left.appTop (l i j) * π₂.left.appTop (r i j) := by
      have hi := congrArg (fun x : D ⊗[R] D ↦ iso.hom x) (hterms i)
      change iso.hom (iso.inv (d i)) = _ at hi
      rw [map_sum] at hi
      simpa only [Iso.inv_hom_id_apply, hmul] using hi
    have hmap (π : P ⟶ T) (t : D) :
        Point.evaluate ⊤ t (Point.map π z) =
          (Scheme.ΓSpecIso ↧ℂ).hom (z.left.appTop (π.left.appTop t)) := by
      rw [ComplexPoint.evaluate_top_eq_appTop, Point.map, Over.comp_left, Scheme.Hom.comp_appTop]
      rfl
    simp only [G, a, b, sections, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, hmap]
    rw [ComplexPoint.evaluate_top_eq_appTop, hd, map_sum, map_sum]
    simp only [map_mul]

/-- Restrict a base-preserving sheet to an open subset of the parameter space.
Source: Relative exponential charts along the zero section, §2, unit 4,
using the open embedding of the restricted parameter product. -/
theorem AnalyticPullback.exists_restrict_pullback_sheet
    {B E : Type} [TopologicalSpace B] [TopologicalSpace E] {X M : Over (Spec ↧ℂ)}
    (p : X ⟶ M) (q : B → ComplexPoint M) (U : Opens B) (u₀ : U)
    (e : OpenPartialHomeomorph (AnalyticPullback p q) (B × E))
    (he : ∀ z ∈ e.source, (e z).1 = z.1.1) (z₀ : AnalyticPullback p (fun b : U ↦ q b)) :
    ∃ e₀ : OpenPartialHomeomorph (AnalyticPullback p (fun b : U ↦ q b)) (U × E),
      ∀ z, let jz : AnalyticPullback p q := ⟨((z.1.1 : B), z.1.2), z.2⟩
        (z ∈ e₀.source ↔ jz ∈ e.source) ∧
          (z ∈ e₀.source → e jz = (((e₀ z).1 : B), (e₀ z).2)) := by
  let j (z : AnalyticPullback p (fun b : U ↦ q b)) : AnalyticPullback p q :=
    ⟨((z.1.1 : B), z.1.2), z.2⟩
  let j' (v : U × E) : B × E := (v.1, v.2)
  have hj' : IsOpenEmbedding j' := U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have hj : IsOpenEmbedding j := by
    have hcomp : IsEmbedding (Subtype.val ∘ j) :=
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap
        (IsOpenEmbedding.id (X := ComplexPoint X))).isEmbedding.comp IsEmbedding.subtypeVal
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp hcomp, ?_⟩
    have hr : Set.range j = (fun z : AnalyticPullback p q ↦ z.1.1) ⁻¹' (U : Set B) := by
      ext z
      constructor
      · rintro ⟨z, rfl⟩
        exact z.1.1.property
      · intro hz
        exact ⟨⟨(⟨z.1.1, hz⟩, z.1.2), z.2⟩, Subtype.ext rfl⟩
    rw [hr]
    exact U.isOpen.preimage (continuous_fst.comp continuous_subtype_val)
  letI : Nonempty (AnalyticPullback p (fun b : U ↦ q b)) := ⟨z₀⟩
  letI : Nonempty (U × E) := ⟨(u₀, (e (j z₀)).2)⟩
  let J := hj.toOpenPartialHomeomorph j
  let J' := hj'.toOpenPartialHomeomorph j'
  refine ⟨(J.trans e).trans J'.symm, fun z ↦ ?_⟩
  have hJ : J = j := hj.toOpenPartialHomeomorph_apply j
  have hJ' : J' = j' := hj'.toOpenPartialHomeomorph_apply j'
  have hsJ : J.source = Set.univ := hj.toOpenPartialHomeomorph_source j
  have htJ' : J'.target = Set.range j' := hj'.toOpenPartialHomeomorph_target j'
  have hrange (hz : j z ∈ e.source) : e (j z) ∈ Set.range j' := by
    have hb : (e (j z)).1 ∈ U := (he (j z) hz).symm ▸ z.1.1.property
    exact ⟨(⟨(e (j z)).1, hb⟩, (e (j z)).2), rfl⟩
  have hmem : z ∈ ((J.trans e).trans J'.symm).source ↔ j z ∈ e.source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.trans_apply, hsJ, hJ, htJ', Set.mem_inter_iff,
      Set.mem_univ, true_and, Set.mem_preimage]
    exact ⟨And.left, fun hz ↦ ⟨hz, hrange hz⟩⟩
  refine ⟨hmem, fun hz ↦ ?_⟩
  change e (j z) = j' (((J.trans e).trans J'.symm) z)
  simp only [OpenPartialHomeomorph.trans_apply, hJ]
  exact (hj'.toOpenPartialHomeomorph_right_inv j' (hrange (hmem.mp hz))).symm

private theorem exists_local_pullback_ratios {T P X : Over (Spec ↧ℂ)} {S : Scheme}
    [IsAffine T.left] [IsAffine S] [IsAffine P.left]
    (f : T.left ⟶ S) (π₁ π₂ : P ⟶ T) (hp : IsPullback π₁.left π₂.left f f)
    (g : P ⟶ X) (V : X.left.Opens) {r : ℕ} (coord : Fin r → Γ(X.left, V))
    (z₀ : ComplexPoint P) (hz₀ : Point.map g z₀ ∈ Point.overOpen V) :
    ∃ (k : ℕ) (sections : Fin k → Γ(T.left, ⊤))
      (G : ((Fin k → ℂ) × (Fin k → ℂ)) → Option (Fin r) → ℂ)
      (n : Fin r → ℕ) (D : P.left.Opens),
      (∀ i v, AnalyticAt ℂ (fun w ↦ G w i) v) ∧ z₀ ∈ Point.overOpen D ∧
      ∀ z ∈ Point.overOpen D,
        let v : (Fin k → ℂ) × (Fin k → ℂ) :=
          (fun j ↦ Point.evaluate ⊤ (sections j) (Point.map π₁ z),
            fun j ↦ Point.evaluate ⊤ (sections j) (Point.map π₂ z))
        G v none ≠ 0 ∧ ∀ i,
          Point.evaluate V (coord i) (Point.map g z) = G v (some i) / G v none ^ n i := by
  classical
  have hz : z₀.underlying ∈ g.left ⁻¹ᵁ V := by
    change (Point.map g z₀).underlying ∈ V at hz₀
    rwa [Point.underlying_map] at hz₀
  obtain ⟨a, ha, hza⟩ := (isAffineOpen_top P.left).exists_basicOpen_le ⟨z₀.underlying, hz⟩
    (by trivial)
  let D := P.left.basicOpen a
  let d (i : Fin r) := g.left.appLE V D ha (coord i)
  choose n u h using fun i ↦
    Point.exists_evaluate_basicOpen_eq_div (isAffineOpen_top P.left) a (d i)
  obtain ⟨k, sections, G, hG, hG_eval⟩ :=
    exists_affine_pullback_evaluations f π₁ π₂ hp (Option.elim' a u)
  refine ⟨k, sections, G, n, D, hG, hza, fun z hz ↦ ⟨?_, ?_⟩⟩
  · rw [hG_eval]
    exact (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero a z (by trivial)).mp hz
  · intro i
    rw [hG_eval, hG_eval, ← PointDerivationLift.evaluate_appLE g ha _ z hz]
    exact h i z hz

private theorem ofSection_fibre_point {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (b : B)
    (x : ComplexPoint (b1_complexFiber A (q b)).total) :
    SmoothPullbackCharts.ofSection q b (b1_fiber_complexPoints_group A (q b) x) =
      pointInPullback A q b x :=
  Subtype.ext rfl

private theorem fibre_point_injective {B : Type} [TopologicalSpace B] {M : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (b : B) :
    Function.Injective (pointInPullback A q b) := by
  intro x y h
  apply (b1_fiber_complexPoints_group A (q b)).injective
  apply Over.OverMorphism.ext
  exact congrArg (fun z ↦ z.1.2.left) h

set_option maxHeartbeats 400000 in
private theorem exists_sheet_product_ratios
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M)
    (V : A.total.left.Opens) (hV : IsAffineOpen V)
    (W₀ : M.left.affineOpens) (hqV : V ≤ A.total.hom ⁻¹ᵁ W₀.1)
    {r : ℕ} (coord : Fin r → Γ(A.total.left, V)) (b₀ : B)
    (e : OpenPartialHomeomorph (AnalyticPullback (relTorus_totalProj M A) q) (B × (Fin r → ℂ))) :
    letI : GrpObj A.total := A.group
    let unit (b : B) := SmoothPullbackCharts.ofSection q b (toUnit (Over.mk (q b).left) ≫ η[A.total])
    (∀ b, unit b ∈ e.source) →
    (∀ z ∈ e.source, z.1.2 ∈ Point.overOpen V ∧
      e z = (z.1.1, fun i ↦ Point.evaluate V (coord i) z.1.2 -
        Point.evaluate V (coord i) (unit z.1.1).1.2)) →
    ∃ (k : ℕ) (sections : Fin k → Γ(A.total.left, V))
      (G : ((Fin k → ℂ) × (Fin k → ℂ)) → Option (Fin r) → ℂ)
      (n : Fin r → ℕ) (Ω : Set (B × ((Fin r → ℂ) × (Fin r → ℂ)))),
      (∀ i v, AnalyticAt ℂ (fun w ↦ G w i) v) ∧ Ω ∈ 𝓝 (b₀, (0, 0)) ∧
      ∀ t ∈ Ω, ∃ X Y : ComplexPoint (b1_complexFiber A (q t.1)).total,
        (t.1, t.2.1) ∈ e.target ∧ (t.1, t.2.2) ∈ e.target ∧
        pointInPullback A q t.1 X = e.symm (t.1, t.2.1) ∧
        pointInPullback A q t.1 Y = e.symm (t.1, t.2.2) ∧
        pointInPullback A q t.1 (X * Y) ∈ e.source ∧
        let v : (Fin k → ℂ) × (Fin k → ℂ) :=
          (fun j ↦ Point.evaluate V (sections j) (pointInPullback A q t.1 X).1.2,
            fun j ↦ Point.evaluate V (sections j) (pointInPullback A q t.1 Y).1.2)
        G v none ≠ 0 ∧
        e (pointInPullback A q t.1 (X * Y)) = (t.1, fun i ↦
          G v (some i) / G v none ^ n i - Point.evaluate V (coord i) (unit t.1).1.2) := by
  classical
  dsimp only
  letI : GrpObj A.total := A.group
  let unit (b : B) := SmoothPullbackCharts.ofSection q b (toUnit (Over.mk (q b).left) ≫ η[A.total])
  intro hu he
  let E := Fin r → ℂ
  let Tot := Over.mk (A.total.hom ≫ M.hom)
  let f : V.toScheme ⟶ W₀.1.toScheme :=
    IsOpenImmersion.lift W₀.1.ι (V.ι ≫ A.total.hom) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact hqV x.property)
  have hf : f ≫ W₀.1.ι = V.ι ≫ A.total.hom := IsOpenImmersion.lift_fac _ _ _
  let S := W₀.1.ι ≫ M.hom
  let T := ComplexPoint.openScheme Tot V
  have hT : f ≫ S = T.hom := by
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ M.hom) hf) |>.trans
      (Category.assoc _ _ _)
  let P := Over.mk (pullback.snd f f ≫ f ≫ S)
  let π₁ : P ⟶ T := Over.homMk (pullback.fst f f)
    (by rw [← hT, ← Category.assoc, pullback.condition, Category.assoc]; rfl)
  let π₂ : P ⟶ T := Over.homMk (pullback.snd f f) (by rw [← hT]; rfl)
  let j := ComplexPoint.openInclusion Tot V
  let R := Over.mk (pullback.snd f f ≫ f ≫ W₀.1.ι)
  let j₁ : R ⟶ A.total := Over.homMk (pullback.fst f f ≫ V.ι)
    (by rw [Category.assoc, ← hf, ← Category.assoc, pullback.condition, Category.assoc]; rfl)
  let j₂ : R ⟶ A.total := Over.homMk (pullback.snd f f ≫ V.ι)
    (by rw [Category.assoc, ← hf]; rfl)
  let μR : R ⟶ A.total := CategoryTheory.CartesianMonoidalCategory.lift j₁ j₂ ≫ μ[A.total]
  let g : P ⟶ Tot := Over.homMk μR.left
    (by
      change μR.left ≫ A.total.hom ≫ M.hom = pullback.snd f f ≫ f ≫ W₀.1.ι ≫ M.hom
      rw [← Category.assoc, Over.w μR]
      exact Category.assoc _ _ _ |>.trans (congrArg (pullback.snd f f ≫ ·) (Category.assoc _ _ _)))
  let l (t : B × (E × E)) : B × E := (t.1, t.2.1)
  let r' (t : B × (E × E)) : B × E := (t.1, t.2.2)
  have hl : Continuous l := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hr : Continuous r' := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  let D : Set (B × (E × E)) := l ⁻¹' e.target ∩ r' ⁻¹' e.target
  have hD : IsOpen D := (e.open_target.preimage hl).inter (e.open_target.preimage hr)
  have hunit (b : B) : e (unit b) = (b, 0) := by
    rw [(he (unit b) (hu b)).2]
    congr 1
    funext i
    exact sub_self _
  have he_zero (b : B) : (b, (0 : E)) ∈ e.target := by
    rw [← hunit b]
    exact e.map_source (hu b)
  let t₀ : D := ⟨(b₀, (0, 0)), ⟨he_zero b₀, he_zero b₀⟩⟩
  have hbase {a : B × E} (ha : a ∈ e.target) : (e.symm a).1.1 = a.1 := by
    have h := (he (e.symm a) (e.map_target ha)).2
    rw [e.right_inv ha] at h
    exact (congrArg Prod.fst h).symm
  let lift (a : B × E) (ha : a ∈ e.target) : ComplexPoint T :=
    (ComplexPoint.openEquiv Tot V).symm
      ⟨(e.symm a).1.2, (he (e.symm a) (e.map_target ha)).1⟩
  have hlift (a : B × E) (ha : a ∈ e.target) : Point.map j (lift a ha) = (e.symm a).1.2 :=
    congrArg Subtype.val ((ComplexPoint.openEquiv Tot V).apply_symm_apply _)
  let jS := ComplexPoint.openInclusion (Over.mk M.hom) W₀.1
  let proj : T ⟶ Over.mk S := Over.homMk f hT
  have hproj : proj ≫ jS = j ≫ relTorus_totalProj M A := Over.OverMorphism.ext hf
  have hbaseLift (a : B × E) (ha : a ∈ e.target) :
      Point.map jS (Point.map proj (lift a ha)) = q a.1 := by
    rw [← Point.map_comp_apply, hproj, Point.map_comp_apply, hlift a ha]
    exact (e.symm a).2.trans (congrArg q (hbase ha))
  let p₁ (t : D) := lift (l t) t.2.1
  let p₂ (t : D) := lift (r' t) t.2.2
  have hpairBase (t : D) : Point.map proj (p₁ t) = Point.map proj (p₂ t) :=
    (ComplexPoint.isOpenEmbedding_map_open (Over.mk M.hom) W₀.1).injective
      ((hbaseLift (l t) t.2.1).trans (hbaseLift (r' t) t.2.2).symm)
  have hcLift (a : D → B × E) (ha : Continuous a) (hat : ∀ t, a t ∈ e.target) :
      Continuous (fun t ↦ lift (a t) (hat t)) := by
    apply (ComplexPoint.isOpenEmbedding_map_open Tot V).isEmbedding.continuous_iff.mpr
    have hc : Continuous (fun t ↦ e.symm (a t)) :=
      e.continuousOn_symm.comp_continuous ha hat
    exact ((continuous_snd.comp continuous_subtype_val).comp hc).congr
      (fun t ↦ (hlift (a t) (hat t)).symm)
  obtain ⟨ψ, hψ⟩ := complexPointsPullbackHomeomorph f f S
  let pair (t : D) : ComplexPoint P :=
    ψ.symm ⟨(Over.homMk (p₁ t).left (by rw [hT]; exact Over.w (p₁ t)),
      Over.homMk (p₂ t).left (by rw [hT]; exact Over.w (p₂ t))),
      Over.OverMorphism.ext (congrArg CommaMorphism.left (hpairBase t))⟩
  have hpair (t : D) :
      (Point.map π₁ (pair t), Point.map π₂ (pair t)) = (p₁ t, p₂ t) := by
    have h := (hψ (pair t)).symm.trans (congrArg Subtype.val (ψ.apply_symm_apply _))
    exact Prod.ext (Over.OverMorphism.ext (congrArg (fun w ↦ w.1.left) h))
      (Over.OverMorphism.ext (congrArg (fun w ↦ w.2.left) h))
  have hcPair : Continuous pair := by
    apply ((ComplexPointsPullback.isEmbedding_pairMap f f S).continuous_iff).mpr
    -- Changing the structure map of the open factor along its equality preserves the topology.
    let invT : T ⟶ Over.mk (f ≫ S) := Over.homMk (𝟙 _) (by rw [Category.id_comp, hT]; rfl)
    have hc := ((Point.continuous_map invT).comp
      (hcLift (l ∘ Subtype.val) (hl.comp continuous_subtype_val) (fun t ↦ t.2.1))).prodMk
      ((Point.continuous_map invT).comp
      (hcLift (r' ∘ Subtype.val) (hr.comp continuous_subtype_val) (fun t ↦ t.2.2)))
    apply hc.congr
    intro t
    apply Prod.ext
    · apply Over.OverMorphism.ext
      exact (Category.comp_id _).trans (congrArg (fun w ↦ w.1.left) (hpair t)).symm
    · apply Over.OverMorphism.ext
      exact (Category.comp_id _).trans (congrArg (fun w ↦ w.2.left) (hpair t)).symm
  let sec (t : D) : Over.mk (q t.1.1).left ⟶ R :=
    Over.homMk (pair t).left (by
      change (pair t).left ≫ (pullback.snd f f ≫ f ≫ W₀.1.ι) = _
      have hs := congrArg CommaMorphism.left (hbaseLift (r' t) t.2.2)
      have h₂ := congrArg (fun w ↦ w.2.left) (hpair t)
      change (pair t).left ≫ pullback.snd f f = (p₂ t).left at h₂
      rw [← Category.assoc, h₂]
      exact hs)
  let m (t : D) := b1_fiber_complexPoints_group A (q t.1.1)
  let X (t : D) := (m t).symm (sec t ≫ j₁)
  let Y (t : D) := (m t).symm (sec t ≫ j₂)
  have hX (t : D) : pointInPullback A q t.1.1 (X t) = e.symm (l t) := by
    rw [← ofSection_fibre_point]
    change SmoothPullbackCharts.ofSection q _ (m t ((m t).symm (sec t ≫ j₁))) = _
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    refine Prod.ext (hbase t.2.1).symm (Over.OverMorphism.ext ?_)
    change (pair t).left ≫ pullback.fst f f ≫ V.ι = (e.symm (l t)).1.2.left
    have hπ : (pair t).left ≫ pullback.fst f f = (p₁ t).left :=
      congrArg (fun w : ComplexPoint T × ComplexPoint T ↦ w.1.left) (hpair t)
    rw [← Category.assoc, hπ]
    exact congrArg CommaMorphism.left (hlift (l t) t.2.1)
  have hY (t : D) : pointInPullback A q t.1.1 (Y t) = e.symm (r' t) := by
    rw [← ofSection_fibre_point]
    change SmoothPullbackCharts.ofSection q _ (m t ((m t).symm (sec t ≫ j₂))) = _
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    refine Prod.ext (hbase t.2.2).symm (Over.OverMorphism.ext ?_)
    change (pair t).left ≫ pullback.snd f f ≫ V.ι = (e.symm (r' t)).1.2.left
    have hπ : (pair t).left ≫ pullback.snd f f = (p₂ t).left :=
      congrArg (fun w : ComplexPoint T × ComplexPoint T ↦ w.2.left) (hpair t)
    rw [← Category.assoc, hπ]
    exact congrArg CommaMorphism.left (hlift (r' t) t.2.2)
  have hmul (t : D) : m t (X t * Y t) = sec t ≫ μR := by
    rw [map_mul]
    change m t ((m t).symm (sec t ≫ j₁)) * m t ((m t).symm (sec t ≫ j₂)) = _
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, Hom.mul_def]
    change _ = sec t ≫ CategoryTheory.CartesianMonoidalCategory.lift j₁ j₂ ≫ μ[A.total]
    rw [← Category.assoc, CategoryTheory.CartesianMonoidalCategory.comp_lift]
  let out (t : D) := pointInPullback A q t.1.1 (X t * Y t)
  have hout (t : D) : (out t).1.2 = Point.map g (pair t) := by
    change (pointInPullback A q t.1.1 (X t * Y t)).1.2 = _
    rw [← ofSection_fibre_point, hmul]
    rfl
  have hcout : Continuous out := by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      (((Point.continuous_map g).comp hcPair).congr (fun t ↦ (hout t).symm))
  have hone (b : B) : pointInPullback A q b 1 = unit b := by
    rw [← ofSection_fibre_point, map_one]
    rfl
  have hinv₀ : e.symm (b₀, 0) = unit b₀ := by
    rw [← hunit b₀, e.left_inv (hu b₀)]
  have hout₀ : out t₀ = unit b₀ := by
    have hx : X t₀ = 1 := fibre_point_injective A q b₀
      ((hX t₀).trans (hinv₀.trans (hone b₀).symm))
    have hy : Y t₀ = 1 := fibre_point_injective A q b₀
      ((hY t₀).trans (hinv₀.trans (hone b₀).symm))
    change pointInPullback A q b₀ (X t₀ * Y t₀) = _
    rw [hx, hy, one_mul, hone]
  have hV₀ : Point.map g (pair t₀) ∈ Point.overOpen V := by
    rw [← hout, hout₀]
    exact (he (unit b₀) (hu b₀)).1
  letI : IsAffine V.toScheme := hV
  letI : IsAffine T.left := hV
  letI : IsAffine P.left := inferInstanceAs (IsAffine (pullback f f))
  have hp : IsPullback π₁.left π₂.left f f := by
    change IsPullback (pullback.fst f f) (pullback.snd f f) f f
    exact IsPullback.of_hasPullback f f
  obtain ⟨k, sections, G, n, Q, hG, hQ₀, hQ⟩ :=
    exists_local_pullback_ratios (T := T) (P := P) f π₁ π₂ hp g V coord (pair t₀) hV₀
  have htop : (⊤ : T.left.Opens) ≤ j.left ⁻¹ᵁ V := V.ι_preimage_self.ge
  let app := j.left.appLE V ⊤ htop
  letI : IsIso app := inferInstanceAs (IsIso (V.ι.appLE V ⊤ V.ι_preimage_self.ge))
  let d (i : Fin k) := inv app (sections i)
  have hd (z : ComplexPoint T) (i : Fin k) :
      Point.evaluate V (d i) (Point.map j z) = Point.evaluate ⊤ (sections i) z := by
    rw [← PointDerivationLift.evaluate_appLE j htop _ z (by trivial)]
    change Point.evaluate ⊤ (app (inv app (sections i))) z = _
    rw [IsIso.inv_hom_id_apply]
  let good : Set D := pair ⁻¹' Point.overOpen Q ∩ out ⁻¹' e.source
  have hcenterSource : out t₀ ∈ e.source := hout₀.symm ▸ hu b₀
  have hgood : good ∈ 𝓝 t₀ := ((Point.isOpen_overOpen Q).preimage hcPair).inter
    (e.open_source.preimage hcout) |>.mem_nhds ⟨hQ₀, hcenterSource⟩
  refine ⟨k, d, G, n, Subtype.val '' good, hG, ?_, ?_⟩
  · rw [← hD.isOpenEmbedding_subtypeVal.map_nhds_eq t₀]
    exact Filter.image_mem_map hgood
  · rintro t ⟨a, ha, rfl⟩
    refine ⟨X a, Y a, a.2.1, a.2.2, hX a, hY a, ha.2, ?_⟩
    have hv₁ (i : Fin k) : Point.evaluate V (d i) (pointInPullback A q a.1.1 (X a)).1.2 =
        Point.evaluate ⊤ (sections i) (Point.map π₁ (pair a)) := by
      rw [hX, ← hlift (l a) a.2.1, hd]
      have hπ : Point.map π₁ (pair a) = p₁ a := congrArg Prod.fst (hpair a)
      exact congrArg (fun z : ComplexPoint T ↦ Point.evaluate ⊤ (sections i) z) hπ.symm
    have hv₂ (i : Fin k) : Point.evaluate V (d i) (pointInPullback A q a.1.1 (Y a)).1.2 =
        Point.evaluate ⊤ (sections i) (Point.map π₂ (pair a)) := by
      rw [hY, ← hlift (r' a) a.2.2, hd]
      have hπ : Point.map π₂ (pair a) = p₂ a := congrArg Prod.snd (hpair a)
      exact congrArg (fun z : ComplexPoint T ↦ Point.evaluate ⊤ (sections i) z) hπ.symm
    simp only [hv₁, hv₂]
    obtain ⟨hne, hev⟩ := hQ (pair a) ha.1
    refine ⟨hne, ?_⟩
    change e (out a) = _
    rw [(he (out a) ha.2).2]
    congr 1
    funext i
    rw [hout, hev]
    rfl

/-- Express the actual relative multiplication in the selected centered sheet by an
analytic law with finitely many continuous complex parameters on a common product neighborhood. -/
theorem exists_analytic_localMultiplication_in_etaleSheet_aux
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (hq : Continuous q)
    (W : M.left.Opens) (V : A.total.left.Opens) {r : ℕ}
    (coord : Fin r → Γ(A.total.left, V))
    (hcoord : IsEtaleCoordinateChart (relTorus_totalProj M A) W V coord)
    (U : Opens B) (b₀ : U)
    (e : OpenPartialHomeomorph (AnalyticPullback (relTorus_totalProj M A) (fun b : U ↦ q b))
      (U × (Fin r → ℂ))) :
    letI : GrpObj A.total := A.group
    let unitPoint : U → AnalyticPullback (relTorus_totalProj M A) (fun b : U ↦ q b) :=
      fun b ↦ SmoothPullbackCharts.ofSection (fun t : U ↦ q t) b
        (toUnit (Over.mk (q b).left) ≫ η[A.total])
    (∀ b : U, unitPoint b ∈ e.source) →
    (∀ y ∈ e.source, y.1.2 ∈ Point.overOpen V ∧
      e y = (y.1.1, fun i ↦
        Point.evaluate V (coord i) y.1.2 - Point.evaluate V (coord i) (unitPoint y.1.1).1.2)) →
    ∃ (U₀ : Opens U) (hb₀ : b₀ ∈ U₀),
      let q₀ : U₀ → ComplexPoint M := fun b ↦ q ((b : U) : B)
      ∃ (m : ℕ) (c : U₀ → (Fin m → ℂ)) (S : ℝ)
        (L : (Fin m → ℂ) × ((Fin r → ℂ) × (Fin r → ℂ)) → (Fin r → ℂ))
        (e₀ : OpenPartialHomeomorph
          (AnalyticPullback (relTorus_totalProj M A) q₀) (U₀ × (Fin r → ℂ))),
        Continuous c ∧ 0 < S ∧
        AnalyticOnNhd ℂ L
          (Metric.ball (c ⟨b₀, hb₀⟩) S ×ˢ (Metric.ball 0 S ×ˢ Metric.ball 0 S)) ∧
        (∀ z ∈ e₀.source,
          let z' : AnalyticPullback (relTorus_totalProj M A) (fun b : U ↦ q b) :=
            ⟨((z.1.1 : U), z.1.2), z.2⟩
          z' ∈ e.source ∧ e z' = (((e₀ z).1 : U), (e₀ z).2)) ∧
        (∀ b, pointInPullback A q₀ b 1 ∈ e₀.source ∧
          e₀ (pointInPullback A q₀ b 1) = (b, 0)) ∧
        ∀ b, c b ∈ Metric.ball (c ⟨b₀, hb₀⟩) S →
          ∀ x ∈ Metric.ball (0 : Fin r → ℂ) S, ∀ y ∈ Metric.ball (0 : Fin r → ℂ) S,
            ∃ X Y : ComplexPoint (b1_complexFiber A (q₀ b)).total,
              pointInPullback A q₀ b X ∈ e₀.source ∧
              e₀ (pointInPullback A q₀ b X) = (b, x) ∧
              pointInPullback A q₀ b Y ∈ e₀.source ∧
              e₀ (pointInPullback A q₀ b Y) = (b, y) ∧
              pointInPullback A q₀ b (X * Y) ∈ e₀.source ∧
              e₀ (pointInPullback A q₀ b (X * Y)) = (b, L (c b, (x, y))) := by
  classical
  dsimp only
  letI : GrpObj A.total := A.group
  let p := relTorus_totalProj M A
  let Q (b : U) := q b
  let unit (b : U) := SmoothPullbackCharts.ofSection Q b (toUnit (Over.mk (Q b).left) ≫ η[A.total])
  intro hu he
  have hη : η[A.total].left ≫ A.total.hom = 𝟙 M.left := Over.w η[A.total]
  let ηC : Over.mk M.hom ⟶ Over.mk (A.total.hom ≫ M.hom) :=
    Over.homMk η[A.total].left (by
      change η[A.total].left ≫ A.total.hom ≫ M.hom = M.hom
      rw [← Category.assoc, hη]
      exact Category.id_comp M.hom)
  have hηC (b : U) : Point.map ηC (Q b) = (unit b).1.2 :=
    Over.OverMorphism.ext rfl
  let s (b : B) := Point.map ηC (q b)
  have hs : Continuous s := (Point.continuous_map ηC).comp hq
  have hsp (b : B) : Point.map p (s b) = q b := by
    apply Over.OverMorphism.ext
    change ((q b).left ≫ η[A.total].left) ≫ A.total.hom = (q b).left
    rw [Category.assoc, hη, Category.comp_id]
  have hcoordCopy := hcoord
  obtain ⟨hV, W₀, _, hVW, _⟩ := hcoordCopy
  obtain ⟨k, sections, G, n, Ω, hG, hΩ, hproduct⟩ :=
    exists_sheet_product_ratios M A Q V hV W₀ hVW coord b₀ e hu he
  have hsec (b : U) :
      (⟨(b, s b), hsp b⟩ : AnalyticPullback p Q) = unit b :=
    Subtype.ext (Prod.ext rfl (hηC b))
  have hs_eq (b : U) : s b = (unit b).1.2 := hηC b
  have hsheet (z : AnalyticPullback p Q) (hz : z ∈ e.source) :
      z.1.2 ∈ Point.overOpen V ∧ e z = (z.1.1, fun i ↦
        Point.evaluate V (coord i) z.1.2 - Point.evaluate V (coord i) (s z.1.1)) := by
    rw [hs_eq z.1.1]
    exact he z hz
  obtain ⟨W₁, _, m, coeff, U₁, N, ρ, F, _, hc, hb₁, hNb, hρ, hF, hEval⟩ :=
    exists_ambientEtaleSheet_coordinates_aux p q hq s hs hsp W V coord hcoord sections U b₀ e
      (fun b ↦ (hsec b).symm ▸ hu b) hsheet
  let E := Fin r → ℂ
  let base (b : U) : (Fin m → ℂ) × E :=
    (fun i ↦ Point.evaluate W₁.1 (coeff i) (q b), fun i ↦ Point.evaluate V (coord i) (s b))
  let J := Fintype.equivFin (Fin m ⊕ Fin r)
  let C (b : U) (i : Fin (Fintype.card (Fin m ⊕ Fin r))) : ℂ :=
    Sum.elim (base b).1 (base b).2 (J.symm i)
  have hC : Continuous C := continuous_pi fun i ↦ by
    change Continuous (fun b ↦ Sum.elim (base b).1 (base b).2 (J.symm i))
    cases hi : J.symm i with
    | inl j => exact (continuous_apply j).comp (continuous_fst.comp hc)
    | inr j => exact (continuous_apply j).comp (continuous_snd.comp hc)
  let a (v : Fin (Fintype.card (Fin m ⊕ Fin r)) → ℂ) :=
    (fun i ↦ v (J (Sum.inl i)), fun i ↦ v (J (Sum.inr i)))
  have ha (b : U) : a (C b) = base b := by
    ext i <;> simp only [a, C, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  let H (z : (Fin (Fintype.card (Fin m ⊕ Fin r)) → ℂ) × (E × E)) :=
    (F (a z.1, z.2.1), F (a z.1, z.2.2))
  let L (z : (Fin (Fintype.card (Fin m ⊕ Fin r)) → ℂ) × (E × E)) : E :=
    fun i ↦ G (H z) (some i) / (G (H z) none) ^ n i - (a z.1).2 i
  let z₀ : (Fin (Fintype.card (Fin m ⊕ Fin r)) → ℂ) × (E × E) := (C b₀, (0, 0))
  have hF₀ : AnalyticAt ℂ F (base b₀, 0) := hF _ ⟨hNb, Metric.mem_ball_self hρ⟩
  have han : AnalyticAt ℂ (fun z ↦ a (z : (Fin (Fintype.card (Fin m ⊕ Fin r)) → ℂ) ×
      (E × E)).1) z₀ := by
    apply AnalyticAt.prod <;> apply AnalyticAt.pi <;> intro i
    · exact ((ContinuousLinearMap.proj (R := ℂ) (J (Sum.inl i))).analyticAt z₀.1).comp analyticAt_fst
    · exact ((ContinuousLinearMap.proj (R := ℂ) (J (Sum.inr i))).analyticAt z₀.1).comp analyticAt_fst
  have hH : AnalyticAt ℂ H z₀ := by
    have h₁ : (fun z ↦ (a z.1, z.2.1)) z₀ = (base b₀, 0) := Prod.ext (ha b₀) rfl
    have h₂ : (fun z ↦ (a z.1, z.2.2)) z₀ = (base b₀, 0) := Prod.ext (ha b₀) rfl
    exact (hF₀.comp_of_eq (han.prod (analyticAt_fst.comp analyticAt_snd)) h₁).prod
      (hF₀.comp_of_eq (han.prod (analyticAt_snd.comp analyticAt_snd)) h₂)
  have hden : G (H z₀) none ≠ 0 := by
    obtain ⟨X, Y, _, _, hX, hY, _, hne, _⟩ := hproduct _ (mem_of_mem_nhds hΩ)
    have hF0 := (hEval b₀ hb₁).2 0 (Metric.mem_ball_self hρ) |>.2.2
    change G (F (a (C b₀), 0), F (a (C b₀), 0)) none ≠ 0
    rw [ha]
    have hx := hF0.trans (congrArg (fun z ↦ fun j ↦ Point.evaluate V (sections j) z.1.2) hX.symm)
    have hy := hF0.trans (congrArg (fun z ↦ fun j ↦ Point.evaluate V (sections j) z.1.2) hY.symm)
    have hxy : (F (base b₀, 0), F (base b₀, 0)) =
        (fun j ↦ Point.evaluate V (sections j) (pointInPullback A Q b₀ X).1.2,
          fun j ↦ Point.evaluate V (sections j) (pointInPullback A Q b₀ Y).1.2) :=
      Prod.ext hx hy
    exact (congrArg (fun z ↦ G z none) hxy).symm ▸ hne
  have hL : AnalyticAt ℂ L z₀ := by
    apply AnalyticAt.pi
    intro i
    have hproj : AnalyticAt ℂ (fun w : (Fin m → ℂ) × E ↦ w.2 i) (a z₀.1) :=
      ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt (a z₀.1).2).comp analyticAt_snd
    have hsub : AnalyticAt ℂ (fun z ↦ (a z.1).2 i) z₀ :=
      AnalyticAt.comp (f := fun z ↦ a z.1) (x := z₀) hproj han
    exact (((hG (some i) (H z₀)).comp hH).div (((hG none (H z₀)).comp hH).pow (n i))
      (pow_ne_zero _ hden)).sub hsub
  obtain ⟨ε, hε, hεL⟩ := Metric.mem_nhds_iff.mp hL.eventually_analyticAt
  obtain ⟨B₁, hB₁, V₁, hV₁, hrect⟩ := mem_nhds_prod_iff.mp hΩ
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp hV₁
  obtain ⟨B₂, hB₂, hB₂open, hb₂⟩ := mem_nhds_iff.mp
    (inter_mem hB₁ (U₁.isOpen.mem_nhds hb₁))
  let U₀ : Opens U := ⟨B₂, hB₂open⟩
  let b₀' : U₀ := ⟨b₀, hb₂⟩
  let S := min ρ (min δ ε)
  have hS : 0 < S := lt_min hρ (lt_min hδ hε)
  let q₀ (b : U₀) := Q b
  let c (b : U₀) := C b
  have hebase (z) (hz : z ∈ e.source) : (e z).1 = z.1.1 :=
    congrArg Prod.fst (he z hz).2
  obtain ⟨e₀, he₀⟩ := AnalyticPullback.exists_restrict_pullback_sheet p Q U₀ b₀' e hebase
    (pointInPullback A q₀ b₀' 1)
  have htransport (b : U₀) (X : ComplexPoint (b1_complexFiber A (q₀ b)).total) (v : E)
      (hx : pointInPullback A Q b X ∈ e.source) (hv : e (pointInPullback A Q b X) = (↑b, v)) :
      pointInPullback A q₀ b X ∈ e₀.source ∧ e₀ (pointInPullback A q₀ b X) = (b, v) := by
    have hz := he₀ (pointInPullback A q₀ b X)
    change (_ ↔ pointInPullback A Q b X ∈ e.source) ∧
      (_ → e (pointInPullback A Q b X) =
        (↑(e₀ (pointInPullback A q₀ b X)).1, (e₀ (pointInPullback A q₀ b X)).2)) at hz
    have hmem := hz.1.mpr hx
    have ht := (hz.2 hmem).symm.trans hv
    exact ⟨hmem, Prod.ext (Subtype.ext (congrArg (fun w : U × E ↦ w.1) ht))
      (congrArg (fun w : U × E ↦ w.2) ht)⟩
  refine ⟨U₀, hb₂, _, c, S, L, e₀, hC.comp continuous_subtype_val, hS, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hzS : z ∈ Metric.ball z₀ S := by
      change z ∈ Metric.ball (C b₀) S ×ˢ (Metric.ball 0 S ×ˢ Metric.ball 0 S) at hz
      simpa only [ball_prod_same] using hz
    exact hεL (Metric.ball_subset_ball
      (show S ≤ ε from (min_le_right ρ (min δ ε)).trans (min_le_right δ ε)) hzS)
  · intro z hz
    exact ⟨(he₀ z).1.mp hz, (he₀ z).2 hz⟩
  · intro b
    have hEq : pointInPullback A Q b 1 = unit b := by
      rw [← ofSection_fibre_point, map_one]
      rfl
    apply htransport b 1 0 (hEq.symm ▸ hu b)
    rw [hEq, (he (unit b) (hu b)).2]
    exact Prod.ext rfl (funext fun _ ↦ sub_self _)
  · intro b _ x hx y hy
    have hb := hB₂ b.2
    have huv : (x, y) ∈ V₁ := by
      apply hδV
      rw [← ball_prod_same]
      have hSδ : S ≤ δ := (min_le_right ρ (min δ ε)).trans (min_le_left δ ε)
      exact ⟨Metric.ball_subset_ball hSδ hx, Metric.ball_subset_ball hSδ hy⟩
    obtain ⟨X, Y, hTx, hTy, hX, hY, hXY, _, hLaw⟩ :=
      hproduct ((b : U), (x, y)) (hrect ⟨hb.1, huv⟩)
    have hXc : e (pointInPullback A Q b X) = (↑b, x) := (congrArg e hX).trans (e.right_inv hTx)
    have hYc : e (pointInPullback A Q b Y) = (↑b, y) := (congrArg e hY).trans (e.right_inv hTy)
    have hxρ := Metric.ball_subset_ball (min_le_left ρ (min δ ε)) hx
    have hyρ := Metric.ball_subset_ball (min_le_left ρ (min δ ε)) hy
    have hFx := ((hEval b hb.2).2 x hxρ).2.2
    have hFy := ((hEval b hb.2).2 y hyρ).2.2
    have hLxy : e (pointInPullback A Q b (X * Y)) = (↑b, L (c b, (x, y))) := by
      have hL_eval : L (c b, (x, y)) = fun i ↦
          G (F (a (C b), x), F (a (C b), y)) (some i) /
            G (F (a (C b), x), F (a (C b), y)) none ^ n i - (a (C b)).2 i := rfl
      rw [hL_eval, ha, hFx, hFy, ← hX, ← hY]
      simpa only [base, hs_eq] using hLaw
    obtain ⟨hXs, hXe⟩ := htransport b X x (hX.symm ▸ e.map_target hTx) hXc
    obtain ⟨hYs, hYe⟩ := htransport b Y y (hY.symm ▸ e.map_target hTy) hYc
    obtain ⟨hXYs, hXYe⟩ := htransport b (X * Y) (L (c b, (x, y))) hXY hLxy
    exact ⟨X, Y, hXs, hXe, hYs, hYe, hXYs, hXYe⟩

#print axioms exists_ambientEtaleSheet_coordinates_aux
#print axioms exists_analytic_localMultiplication_in_etaleSheet_aux
#print axioms exists_local_pullback_ratios
#print axioms ofSection_fibre_point
#print axioms fibre_point_injective
#print axioms exists_sheet_product_ratios
#print axioms exists_affine_pullback_evaluations
#print axioms AnalyticPullback.exists_restrict_pullback_sheet
#print axioms exists_finite_coefficient_eval
#print axioms specialize_universal_coefficients
#print axioms exists_analytic_etale_evaluations

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

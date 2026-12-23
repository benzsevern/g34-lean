module

public import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistStepsDefs
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Noetherian

/-! # The generation step at high twist from the chart presentation (H-hilb U9)

`chartKIdeal_highTwist_generate_of_charts` proves the conclusion of the step
`chartKIdeal_highTwist_generate` from three facts about the standard charts: the charts
`W i = Z_U ∩ D₊(x_i)` are affine, the chart maps `ψ i : Γ(H, U)[x] → Γ(Z, W i)` are surjective,
and the charts are compatible on overlaps (`chartOverlapCompatible`). No Serre vanishing is used:
on each chart a section of `K` is the dehomogenization of a form
(`exists_homogeneous_eq_of_X_eq_one`), which lands in `K` on the other charts after a power of
`x_i` (`exists_pow_mul_mem_of_algebraMap_mem_map` on the overlap `D(x_i / x_j)`), and `K` vanishes
along a test map once its sections on an affine cover of the range do
(`comap_eq_bot_of_affineCover_app_eq_zero`). The three chart facts are the statement
`chartOpen_affinePresentation` (module `HilbertChartPresentation`).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- An ideal sheaf `K` on `X` pulls back to zero along `φ : Y ⟶ X` once the range of `φ` is covered
by affine opens `W i` on which every section of `K` pulls back to zero.
Source: Mathlib, `AlgebraicGeometry.Scheme.IdealSheafData.le_map_iff_comap_le`,
`AlgebraicGeometry.Scheme.IdealSheafData.map_bot` and
`AlgebraicGeometry.Scheme.IdealSheafData.map_ideal` (the ideal on an affine open restricts to the
ideal on a smaller affine open), with `TopCat.Sheaf.eq_of_locally_eq'`. -/
theorem comap_eq_bot_of_affineCover_app_eq_zero {X Y : Scheme.{0}} (φ : Y ⟶ X)
    (K : X.IdealSheafData)
    {ι : Type*} (W : ι → X.affineOpens) (hcov : ∀ y : Y, ∃ i, φ y ∈ (W i : X.Opens))
    (hvan : ∀ i, ∀ g ∈ K.ideal (W i), (φ.app (W i)).hom g = 0) :
    K.comap φ = ⊥ := by
  refine eq_bot_iff.mpr (Scheme.IdealSheafData.le_map_iff_comap_le.mp ?_)
  rw [Scheme.IdealSheafData.map_bot]
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro V g hg
  rw [RingHom.mem_ker]
  have hloc : ∀ y : (φ ⁻¹ᵁ (V : X.Opens) : Set Y), ∃ (i : ι) (D : X.affineOpens),
      φ y.1 ∈ (D : X.Opens) ∧ (D : X.Opens) ≤ V ∧ (D : X.Opens) ≤ W i := by
    intro ⟨y, hy⟩
    obtain ⟨i, hi⟩ := hcov y
    obtain ⟨D, hD, hyD, hDle⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      X.isBasis_affineOpens) (show φ y ∈ (V : X.Opens) ⊓ (W i : X.Opens) from ⟨hy, hi⟩)
    exact ⟨i, ⟨D, hD⟩, hyD, hDle.trans inf_le_left, hDle.trans inf_le_right⟩
  choose i D hyD hDV hDW using hloc
  refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf (fun y => φ ⁻¹ᵁ (D y : X.Opens)) _
    (fun y => homOfLE (φ.preimage_mono (hDV y))) (fun y hy => ?_) _ 0 (fun y => ?_)
  · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyD ⟨y, hy⟩⟩
  · rw [map_zero]
    have hnat := congrArg (fun f => f.hom g)
      (φ.naturality (homOfLE (hDV y)).op)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat
    change (Y.presheaf.map (homOfLE (φ.preimage_mono (hDV y))).op).hom ((φ.app V).hom g) = 0
    refine (Eq.trans ?_ hnat.symm).trans ?_
    · rfl
    · have hmem : (X.presheaf.map (homOfLE (hDV y)).op).hom g ∈ K.ideal (D y) := by
        rw [← K.map_ideal (U := D y) (V := V) (hDV y)]
        exact Ideal.mem_map_of_mem _ hg
      rw [← K.map_ideal (U := D y) (V := W (i y)) (hDW y)] at hmem
      have hle : Ideal.map (X.presheaf.map (homOfLE (hDW y)).op).hom (K.ideal (W (i y))) ≤
          RingHom.ker (φ.app (D y)).hom := by
        refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
        rw [Ideal.mem_comap, RingHom.mem_ker]
        have h2 := congrArg (fun f => f.hom a) (φ.naturality (homOfLE (hDW y)).op)
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
        rw [h2, hvan _ a ha, map_zero]
      exact hle hmem

/-- Homogenization against a coordinate: every polynomial `P` has a homogeneous `F` with the same
value under every ring map sending `x_i` to `1`. Source: Hartshorne, Algebraic Geometry, GTM 52
(1977), §I.2, Ex. 2.9 and §II.2, Prop. 2.5(b) (homogenization and dehomogenization with respect to
`x_i`) (citation not checked against the text). -/
theorem exists_homogeneous_eq_of_X_eq_one {R : Type*} [CommRing R] {n : ℕ} (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) R) :
    ∃ e : ℕ, ∃ F : MvPolynomial (Fin (n + 1)) R, F.IsHomogeneous e ∧
      ∀ {B : Type*} [CommRing B] (ψ : MvPolynomial (Fin (n + 1)) R →+* B), ψ (X i) = 1 →
        ψ F = ψ P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, isHomogeneous_C _ _, fun _ _ => rfl⟩
  | add P Q hP hQ =>
    obtain ⟨e₁, F₁, hF₁, h₁⟩ := hP
    obtain ⟨e₂, F₂, hF₂, h₂⟩ := hQ
    refine ⟨e₁ + e₂, X i ^ e₂ * F₁ + X i ^ e₁ * F₂, ?_, fun ψ hψ => ?_⟩
    · refine IsHomogeneous.add ?_ ?_
      · simpa [add_comm] using (isHomogeneous_X_pow i e₂).mul hF₁
      · exact (isHomogeneous_X_pow i e₁).mul hF₂
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, hψ, one_pow, one_pow, one_mul, one_mul,
        h₁ ψ hψ, h₂ ψ hψ, map_add]
  | mul_X P k hP =>
    obtain ⟨e, F, hF, h₁⟩ := hP
    refine ⟨e + 1, F * X k, hF.mul (isHomogeneous_X _ _), fun ψ hψ => ?_⟩
    rw [map_mul, map_mul, h₁ ψ hψ]

/-- In a localization `B` of `A` away from `s`, an element of `A` whose image lies in the extension
of an ideal `I` lands in `I` after multiplication by a power of `s`.
Source: Mathlib, `IsLocalization.mem_map_algebraMap_iff` and `IsLocalization.eq_iff_exists`. -/
theorem exists_pow_mul_mem_of_algebraMap_mem_map {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B]
    (s : A) [IsLocalization.Away s B] (I : Ideal A) (x : A)
    (hx : algebraMap A B x ∈ I.map (algebraMap A B)) : ∃ N : ℕ, s ^ N * x ∈ I := by
  obtain ⟨⟨⟨a, ha⟩, ⟨_, k, rfl⟩⟩, hk⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) B).mp hx
  simp only at hk
  rw [← map_mul] at hk
  obtain ⟨⟨_, l, rfl⟩, hl⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s) B).mp hk
  refine ⟨l + k, ?_⟩
  simp only at hl
  rw [pow_add, mul_assoc, mul_comm (s ^ k) x, hl]
  exact I.mul_mem_left _ ha


/-- Two restrictions of sections compose to one restriction.
Source: Mathlib, `CategoryTheory.Functor.map_comp`. -/
theorem presheaf_map_homOfLE_map_homOfLE {X : Scheme.{0}} {V W D : X.Opens} (h₁ : W ≤ V)
    (h₂ : D ≤ W)
    (x : Γ(X, V)) :
    (X.presheaf.map (homOfLE h₂).op).hom ((X.presheaf.map (homOfLE h₁).op).hom x) =
      (X.presheaf.map (homOfLE (h₂.trans h₁)).op).hom x := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
  rfl

variable {S A H : Scheme.{0}} (p : A ⟶ S) [IsProjective p] (h : H ⟶ S)
  (Z : (pullback p h).IdealSheafData) (K : Z.subscheme.IdealSheafData) (U : H.affineOpens)

/-- On the overlap `D(x_i / x_j) ⊆ W j` of two charts, a homogeneous form `F` of degree `e` has
`ψ j F = (x_i / x_j)^e · ψ i F`, given the chart compatibility of `chartOverlapCompatible`.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), §II.2, Prop. 2.5(b) and §II.5, Prop. 5.15
(dehomogenization on the standard charts) (citation not checked against the text); Mathlib,
`MvPolynomial.IsHomogeneous.eval_smul`. -/
theorem chartRingHom_overlap_homogeneous (hover : chartOverlapCompatible p h Z U)
    (i j : Fin ((chartPresentation p).ambientDimension + 1)) (e : ℕ)
    (F : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
    (hF : F.IsHomogeneous e) :
    ∃ hle : Z.subscheme.basicOpen (chartRingHom p h Z U j (X i)) ≤ chartOpen p h Z U i,
      (Z.subscheme.presheaf.map (homOfLE (Z.subscheme.basicOpen_le _)).op).hom
          (chartRingHom p h Z U j F) =
        (Z.subscheme.presheaf.map (homOfLE (Z.subscheme.basicOpen_le _)).op).hom
            (chartRingHom p h Z U j (X i)) ^ e *
          (Z.subscheme.presheaf.map (homOfLE hle).op).hom (chartRingHom p h Z U i F) := by
  obtain ⟨hle, hk⟩ := hover i j
  refine ⟨hle, ?_⟩
  set rj := (Z.subscheme.presheaf.map (homOfLE (Z.subscheme.basicOpen_le
    (chartRingHom p h Z U j (X i)))).op).hom
  set ri := (Z.subscheme.presheaf.map (homOfLE hle).op).hom
  have hΦ : ∀ (Φ : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U) →+*
      Γ(Z.subscheme, Z.subscheme.basicOpen (chartRingHom p h Z U j (X i)))),
      Φ F = MvPolynomial.eval (Φ ∘ X) (MvPolynomial.map (Φ.comp C) F) := by
    intro Φ
    rw [MvPolynomial.eval_map]
    conv_lhs => rw [← MvPolynomial.eval₂_eta F]
    exact MvPolynomial.eval₂_comp_left Φ C X F
  have hC : (rj.comp (chartRingHom p h Z U j)).comp C =
      (ri.comp (chartRingHom p h Z U i)).comp C := by
    ext r
    simp only [RingHom.comp_apply]
    have ej := RingHom.congr_fun (chartRingHom_comp_C p h Z U j inf_le_left) r
    have ei := RingHom.congr_fun (chartRingHom_comp_C p h Z U i inf_le_left) r
    simp only [RingHom.comp_apply] at ej ei
    rw [ej, ei]
    exact (presheaf_map_homOfLE_map_homOfLE (X := Z.subscheme) _ _ _).trans
      (presheaf_map_homOfLE_map_homOfLE (X := Z.subscheme) _ _ _).symm
  have hX : (rj.comp (chartRingHom p h Z U j)) ∘ X =
      rj (chartRingHom p h Z U j (X i)) • ((ri.comp (chartRingHom p h Z U i)) ∘ X) := by
    funext k
    simp only [Function.comp_apply, RingHom.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [hk k, mul_comm]
  have h1 := hΦ (rj.comp (chartRingHom p h Z U j))
  have h2 := hΦ (ri.comp (chartRingHom p h Z U i))
  simp only [RingHom.comp_apply] at h1 h2
  rw [h1, h2, hC, hX, (hF.map _).eval_smul]


/-- Lifting a section of `K` on a chart to `chartKIdeal`: given affine charts with surjective chart
maps and compatible overlaps, every section `g` of `K` on the chart `W i` is `ψ i f` for a form `f`
of every degree `m ≥ m₁` whose chart images lie in `K` on every chart.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), §II.5, Lemma 5.14 and Thm. 5.17 (a section of
a quasicoherent sheaf on `D₊(x_i)` extends to a global section of its twist after multiplying by a
power of `x_i`) (citation not checked against the text). -/
theorem chartKIdeal_lift_of_charts (haff : ∀ i, IsAffineOpen (chartOpen p h Z U i))
    (hsurj : ∀ i, Function.Surjective (chartRingHom p h Z U i))
    (hover : chartOverlapCompatible p h Z U)
    (i : Fin ((chartPresentation p).ambientDimension + 1))
    (g : Γ(Z.subscheme, chartOpen p h Z U i)) (hg : g ∈ K.ideal ⟨_, haff i⟩) :
    ∃ m₁ : ℕ, ∀ m ≥ m₁, ∃ f : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1))
      Γ(H, U), f.IsHomogeneous m ∧ chartRingHom p h Z U i f = g ∧
        ∀ j, chartRingHom p h Z U j f ∈ K.ideal ⟨_, haff j⟩ := by
  obtain ⟨P, rfl⟩ := hsurj i g
  obtain ⟨e, F, hF, hFψ⟩ := exists_homogeneous_eq_of_X_eq_one i P
  have hFi : chartRingHom p h Z U i F = chartRingHom p h Z U i P :=
    hFψ (chartRingHom p h Z U i) (chartRingHom_X_self p h Z U i)
  have hN : ∀ j, ∃ N : ℕ, chartRingHom p h Z U j (X i) ^ N * chartRingHom p h Z U j F ∈
      K.ideal ⟨_, haff j⟩ := by
    intro j
    obtain ⟨hle, hcomp⟩ := chartRingHom_overlap_homogeneous p h Z U hover i j e F hF
    have := (haff j).isLocalization_basicOpen (chartRingHom p h Z U j (X i))
    refine exists_pow_mul_mem_of_algebraMap_mem_map (chartRingHom p h Z U j (X i))
      (B := Γ(Z.subscheme, Z.subscheme.basicOpen (chartRingHom p h Z U j (X i)))) _ _ ?_
    let D : Z.subscheme.affineOpens :=
      ⟨_, (haff j).basicOpen (chartRingHom p h Z U j (X i))⟩
    have hmapj := K.map_ideal (U := D) (V := ⟨_, haff j⟩)
      (Z.subscheme.basicOpen_le (chartRingHom p h Z U j (X i)))
    have hmapi := K.map_ideal (U := D) (V := ⟨_, haff i⟩) hle
    change (Z.subscheme.presheaf.map (homOfLE (Z.subscheme.basicOpen_le _)).op).hom
      (chartRingHom p h Z U j F) ∈ _
    erw [hmapj, hcomp]
    refine Ideal.mul_mem_left _ _ ?_
    rw [hFi, ← hmapi]
    exact Ideal.mem_map_of_mem _ hg
  choose N hN using hN
  refine ⟨e + Finset.univ.sup N, fun m hm => ⟨X i ^ (m - e) * F, ?_, ?_, fun j => ?_⟩⟩
  · have := (isHomogeneous_X_pow i (m - e)).mul hF
    rwa [Nat.sub_add_cancel (le_trans (Nat.le_add_right _ _) hm)] at this
  · rw [map_mul, map_pow, chartRingHom_X_self, one_pow, one_mul, hFi]
  · have hj : N j ≤ m - e := by
      have := Finset.le_sup (f := N) (Finset.mem_univ j)
      omega
    rw [map_mul, map_pow, ← Nat.sub_add_cancel hj, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hN j)

/-- The generation step of `chartKIdeal_highTwist_generate` from the chart presentation: if the
charts `W i` are affine, the chart maps `ψ i` are surjective and the charts are compatible on
overlaps, then from some twist on, a test map into `U` along which every degree-`m` element of `chartKIdeal`
restricts to zero on every chart of `Z_T` pulls `K` back to zero. The ring `Γ(H, U)` is
Noetherian, so `K` is finitely generated on every chart, and each generator lifts by
`chartKIdeal_lift_of_charts`.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), §II.5, Lemma 5.14 and Thm. 5.17 (global
generation of a twist by finitely many sections) (citation not checked against the text); Mathlib,
`isNoetherianRing_of_surjective` and `AlgebraicGeometry.IsLocallyNoetherian`. -/
theorem chartKIdeal_highTwist_generate_of_charts [IsLocallyNoetherian H]
    (haff : ∀ i, IsAffineOpen (chartOpen p h Z U i))
    (hsurj : ∀ i, Function.Surjective (chartRingHom p h Z U i))
    (hover : chartOverlapCompatible p h Z U) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (T : Scheme.{0}) (t : T ⟶ H), t ⁻¹ᵁ U.1 = ⊤ →
      (∀ i, ∀ s : homogeneousSubmodule
          (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U) m,
        (s : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) ∈
            chartKIdeal p h Z K U →
          ((pullback.fst (Z.subschemeι ≫ pullback.snd p h) t).app
              (chartOpen p h Z U i)).hom
            (chartRingHom p h Z U i
              (s : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)))
              = 0) →
        K.comap (pullback.fst (Z.subschemeι ≫ pullback.snd p h) t) = ⊥ := by
  have : IsNoetherianRing Γ(H, U) := IsLocallyNoetherian.component_noetherian U
  have hnoeth : ∀ i, IsNoetherianRing Γ(Z.subscheme, chartOpen p h Z U i) :=
    fun i => isNoetherianRing_of_surjective _ _ (chartRingHom p h Z U i) (hsurj i)
  have hfg : ∀ i, ∃ G : Finset Γ(Z.subscheme, chartOpen p h Z U i),
      Ideal.span (G : Set Γ(Z.subscheme, chartOpen p h Z U i)) = K.ideal ⟨_, haff i⟩ :=
    fun i => (hnoeth i).noetherian (K.ideal ⟨_, haff i⟩)
  choose G hG using hfg
  have hlift : ∀ i, ∀ g : G i, ∃ m₁ : ℕ, ∀ m ≥ m₁, ∃ f : MvPolynomial
      (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U), f.IsHomogeneous m ∧
        chartRingHom p h Z U i f = g ∧ ∀ j, chartRingHom p h Z U j f ∈ K.ideal ⟨_, haff j⟩ :=
    fun i g => chartKIdeal_lift_of_charts p h Z K U haff hsurj hover i g
      (hG i ▸ Ideal.subset_span g.2)
  choose m₁ hm₁ using hlift
  refine ⟨Finset.univ.sup fun i => (G i).attach.sup (m₁ i), fun m hm T t ht hvan => ?_⟩
  refine comap_eq_bot_of_affineCover_app_eq_zero _ K (fun i => ⟨_, haff i⟩) (fun y => ?_)
    (fun i g hg => ?_)
  · have hy : (pullback.fst (Z.subschemeι ≫ pullback.snd p h) t ≫
        (Z.subschemeι ≫ pullback.snd p h)) y ∈ U.1 := by
      rw [pullback.condition]
      have : pullback.snd (Z.subschemeι ≫ pullback.snd p h) t y ∈ t ⁻¹ᵁ U.1 := by
        rw [ht]; trivial
      exact this
    have hy' : pullback.fst (Z.subschemeι ≫ pullback.snd p h) t y ∈
        (Z.subschemeι ≫ pullback.snd p h) ⁻¹ᵁ U.1 := hy
    rw [← chartOpen_iSup p h Z U] at hy'
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy'
    exact ⟨i, hi⟩
  · rw [← RingHom.mem_ker]
    change g ∈ K.ideal ⟨_, haff i⟩ at hg
    rw [← hG i] at hg
    refine (Ideal.span_le.mpr ?_) hg
    intro g' hg'
    have hle : m₁ i ⟨g', hg'⟩ ≤ m := by
      refine le_trans ?_ hm
      refine le_trans ?_ (Finset.le_sup (f := fun i => (G i).attach.sup (m₁ i))
        (Finset.mem_univ i))
      exact Finset.le_sup (f := m₁ i) (Finset.mem_attach _ ⟨g', hg'⟩)
    obtain ⟨f, hfm, hfi, hfj⟩ := hm₁ i ⟨g', hg'⟩ m hle
    have hfK : f ∈ chartKIdeal p h Z K U := by
      refine Ideal.subset_span ⟨⟨m, (mem_homogeneousSubmodule m f).mpr hfm⟩, fun j => ?_⟩
      have := (K.ker_subschemeι_app ⟨_, haff j⟩).ge (hfj j)
      exact this
    have := hvan i ⟨f, (mem_homogeneousSubmodule m f).mpr hfm⟩ hfK
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rw [hfi] at this
    exact this

#print axioms comap_eq_bot_of_affineCover_app_eq_zero
#print axioms exists_homogeneous_eq_of_X_eq_one
#print axioms exists_pow_mul_mem_of_algebraMap_mem_map
#print axioms chartRingHom_overlap_homogeneous
#print axioms chartKIdeal_lift_of_charts
#print axioms chartKIdeal_highTwist_generate_of_charts

end HodgeLean.Foundations.Library.Hilbert

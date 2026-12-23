module

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianRankLocusDefs

import HodgeLean.Foundations.Algebraic.GrassmannianSheafMinor
import HodgeLean.Foundations.Library.Curves.Picard.Families.OpenCoverIdealGluing
import HodgeLean.Ported.Hironaka.Scheme.BlowUp.InverseImage
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open HodgeLean.Foundations.Algebraic
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

private theorem exists_nonzero_minor {K : Type} [Field K] {a r : ℕ}
    {ι : Type} [Fintype ι] (A : Matrix (Fin a) ι K) (hr : r ≤ A.rank) :
    ∃ (rows : Fin r ↪ Fin a) (cols : Fin r ↪ ι),
      (A.submatrix rows cols).det ≠ 0 := by
  classical
  obtain ⟨β, c, hc, hspan, hli⟩ := exists_linearIndependent' K A.col
  letI : Finite β := Finite.of_injective c hc
  letI : Fintype β := Fintype.ofFinite β
  have hcard : Fintype.card β = A.rank := by
    rw [A.rank_eq_finrank_span_cols, ← hspan]
    exact (finrank_span_eq_card hli).symm
  let j : Fin r ↪ β :=
    (Fin.castLEEmb (by rw [hcard]; exact hr)).trans (Fintype.equivFin β).symm.toEmbedding
  let cols : Fin r ↪ ι := j.trans ⟨c, hc⟩
  let B : Matrix (Fin r) (Fin a) K := fun i z => A z (cols i)
  have hrows : LinearIndependent K B.row := hli.comp j j.injective
  have hB : ∀ v, Matrix.vecMul v B = 0 → v = 0 := by
    intro v hv
    apply Matrix.vecMul_injective_iff.mpr hrows
    change Matrix.vecMul v B = Matrix.vecMul 0 B
    rwa [Matrix.zero_vecMul]
  obtain ⟨I, hI⟩ := f5sheaf_exists_isUnit_minor B hB
  refine ⟨(I.1.orderEmbOfFin I.2).toEmbedding, cols, ?_⟩
  have hdet : (A.submatrix (I.1.orderEmbOfFin I.2) cols).det =
      (f5rep_cols B I).det := by
    rw [← Matrix.det_transpose]
    rfl
  exact fun hz => hI.ne_zero (hdet.symm.trans hz)

private theorem minorIdeal_le_ker_iff {R K : Type} [CommRing R] [Field K]
    {a b c r : ℕ} (A : Matrix (Fin a) (Fin b × Fin c) R) (φ : R →+* K) :
    GrassmannianRankLocusDefs.grassmannianMinorIdeal r A ≤ RingHom.ker φ ↔
      (A.map φ).rank ≤ r := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨rows, cols, hdet⟩ := exists_nonzero_minor (A.map φ) (by omega : r + 1 ≤ _)
    have he := h (Ideal.subset_span (show (A.submatrix rows cols).det ∈
        {z | ∃ (u : Fin (r + 1) ↪ Fin a) (v : Fin (r + 1) ↪ (Fin b × Fin c)),
          z = (A.submatrix u v).det} from ⟨rows, cols, rfl⟩))
    change φ (A.submatrix rows cols).det = 0 at he
    exact hdet ((φ.map_det_submatrix A rows cols).symm.trans he)
  · intro h
    rw [GrassmannianRankLocusDefs.grassmannianMinorIdeal, Ideal.span_le]
    rintro _ ⟨rows, cols, rfl⟩
    change φ (A.submatrix rows cols).det = 0
    rw [φ.map_det_submatrix]
    by_contra hdet
    have hsub := (A.map φ).rank_submatrix_le rows cols
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hsub
    omega

private theorem minorIdeal_map {R S : Type} [CommRing R] [CommRing S]
    {a b c r : ℕ} (A : Matrix (Fin a) (Fin b × Fin c) R) (φ : R →+* S) :
    (GrassmannianRankLocusDefs.grassmannianMinorIdeal r A).map φ =
      GrassmannianRankLocusDefs.grassmannianMinorIdeal r (A.map φ) := by
  unfold GrassmannianRankLocusDefs.grassmannianMinorIdeal
  rw [Ideal.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨rows, cols, rfl⟩, rfl⟩
    exact ⟨rows, cols, φ.map_det_submatrix A rows cols⟩
  · rintro ⟨rows, cols, rfl⟩
    exact ⟨_, ⟨rows, cols, rfl⟩, φ.map_det_submatrix A rows cols⟩

private theorem minorIdeal_mul_le {R : Type} [CommRing R]
    {a b c d f r : ℕ} (A : Matrix (Fin a) (Fin b × Fin c) R)
    (B : Matrix (Fin b × Fin c) (Fin d × Fin f) R) :
    GrassmannianRankLocusDefs.grassmannianMinorIdeal r (A * B) ≤
      GrassmannianRankLocusDefs.grassmannianMinorIdeal r A := by
  classical
  let J := GrassmannianRankLocusDefs.grassmannianMinorIdeal r A
  rw [GrassmannianRankLocusDefs.grassmannianMinorIdeal, Ideal.span_le]
  rintro _ ⟨rows, cols, rfl⟩
  change ((A * B).submatrix rows cols).det ∈ J
  let detRows : (Fin (r + 1) → R) [⋀^Fin (r + 1)]→ₗ[R] R :=
    Matrix.detRowAlternating
  have hrows : ((A * B).submatrix rows cols).transpose =
      fun i => ∑ j : Fin b × Fin c, B j (cols i) • fun t => A (rows t) j := by
    ext i t
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [← Matrix.det_transpose ((A * B).submatrix rows cols), hrows]
  change detRows (fun i => ∑ j : Fin b × Fin c, B j (cols i) • fun t => A (rows t) j) ∈ J
  change detRows.toMultilinearMap
    (fun i => ∑ j : Fin b × Fin c, B j (cols i) • fun t => A (rows t) j) ∈ J
  rw [MultilinearMap.map_sum]
  apply Submodule.sum_mem
  intro select _
  change detRows (fun i => B (select i) (cols i) • fun t => A (rows t) (select i)) ∈ J
  rw [AlternatingMap.map_smul_univ]
  apply Ideal.mul_mem_left
  by_cases hs : Function.Injective select
  · change ((A.submatrix rows (⟨select, hs⟩ : Fin (r + 1) ↪ Fin b × Fin c)).transpose).det ∈ J
    rw [Matrix.det_transpose]
    exact Ideal.subset_span ⟨rows, ⟨select, hs⟩, rfl⟩
  · rw [detRows.map_eq_zero_of_not_injective]
    · exact J.zero_mem
    · intro hinj
      apply hs
      intro i j hij
      exact hinj (congrArg (fun col => fun t : Fin (r + 1) => A (rows t) col) hij)

private theorem minorIdeal_le_of_columnSpan_le {R : Type} [CommRing R]
    {a b c d f r : ℕ} (A : Matrix (Fin a) (Fin b × Fin c) R)
    (B : Matrix (Fin a) (Fin d × Fin f) R)
    (h : Submodule.span R (Set.range B.col) ≤ Submodule.span R (Set.range A.col)) :
    GrassmannianRankLocusDefs.grassmannianMinorIdeal r B ≤
      GrassmannianRankLocusDefs.grassmannianMinorIdeal r A := by
  classical
  have hcol (j : Fin d × Fin f) : B.col j ∈ LinearMap.range A.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact h (Submodule.subset_span (Set.mem_range_self j))
  choose coeff hcoeff using hcol
  let C : Matrix (Fin b × Fin c) (Fin d × Fin f) R := fun i j => coeff j i
  have hB : B = A * C := by
    ext i j
    exact (congrFun (hcoeff j) i).symm
  rw [hB]
  exact minorIdeal_mul_le A C

private theorem projector_range {R : Type} [CommRing R] {k N : ℕ}
    (Q : Matrix (Fin k) (Fin N) R) (E : Matrix (Fin N) (Fin k) R)
    (h : Q * E = 1) :
    LinearMap.range (1 - E * Q : Matrix (Fin N) (Fin N) R).mulVecLin =
      LinearMap.ker Q.mulVecLin := by
  have hsplit : Q.mulVecLin.comp E.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_one]
  have happly (v : Fin N → R) :
      (1 - E * Q : Matrix (Fin N) (Fin N) R).mulVecLin v =
        v - E.mulVecLin (Q.mulVecLin v) := by
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hsection (v : Fin k → R) : Q.mulVecLin (E.mulVecLin v) = v :=
    LinearMap.congr_fun hsplit v
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    rw [LinearMap.mem_ker, happly, map_sub, hsection, sub_self]
  · intro hv
    refine ⟨v, ?_⟩
    rw [happly, LinearMap.mem_ker.mp hv, map_zero, sub_zero]

private theorem columnSpan_products {R : Type} [CommRing R] {m n q : ℕ}
    (L : Fin q → (Fin n → R) →ₗ[R] (Fin m → R))
    (P : Matrix (Fin n) (Fin n) R) :
    Submodule.span R (Set.range (fun ji : Fin q × Fin n => L ji.1 (P.col ji.2))) =
      ⨆ j, (LinearMap.range P.mulVecLin).map (L j) := by
  rw [Matrix.range_mulVecLin]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, i⟩, rfl⟩
    exact le_iSup (fun j => (Submodule.span R (Set.range P.col)).map (L j)) j
      (Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self i)))
  · refine iSup_le fun j => ?_
    rw [Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self (j, i))

private theorem complexChart_cover (k N : ℕ) :
    (⨆ I, f5_complexChart k N I) = ⊤ := by
  let p := pullback.snd f5_complexStructure (f5_grassmannian k N).hom
  exact p.iSup_preimage_eq_top (f5rep_charts_cover k N)

private theorem complexChart_affine (k N : ℕ) (I : f5_PluckerIndex k N) :
    IsAffineOpen (f5_complexChart k N I) := by
  let p := pullback.snd f5_complexStructure (f5_grassmannian k N).hom
  change IsAffineOpen (p ⁻¹ᵁ f5_chart k N I)
  have h : IsAffineOpen (f5_chart k N I) :=
    Proj.isAffineOpen_basicOpen _ _ (f5rep_pluckerCoord_mem' I) Nat.one_pos
  have hs : IsAffineHom f5_complexStructure := by
    unfold f5_complexStructure
    infer_instance
  letI : IsAffineHom p :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f5_complexStructure (f5_grassmannian k N).hom) hs
  exact h.preimage p

private theorem chartPoint_kernel {A : Type} [CommRing A] {k N : ℕ}
    (I : f5_PluckerIndex k N) (y : f5rep_ChartVar k N I → A) :
    (f5rep_grassmannianCongr (f5rep_coordEquiv A N) (f5rep_chartPoint I y)).toSubmodule =
      LinearMap.ker (f5rep_normMat I y).mulVecLin := by
  let Q := f5rep_normMat I y
  have hmap : Q.mulVecLin.comp (f5rep_coordEquiv A N).toLinearMap = f5rep_matMap Q := by
    apply (f5rep_basis A N).ext
    intro j
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, f5rep_coordEquiv_basis,
      Matrix.mulVecLin_apply, Matrix.mulVec_single_one, f5rep_matMap_basis]
    rfl
  change (LinearMap.ker (f5rep_matMap Q)).map (f5rep_coordEquiv A N).toLinearMap =
    LinearMap.ker Q.mulVecLin
  rw [Submodule.map_equiv_eq_comap_symm, ← hmap, LinearMap.ker_comp]
  ext v
  simp only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

private theorem rank_bound_iff_quotient {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {M s : ℕ} (hs : s ≤ M) (e : V ≃ₗ[K] (Fin M → K)) (P : Submodule K V) :
    Module.finrank K (P.map e.toLinearMap) ≤ M - s ↔ s ≤ Module.finrank K (V ⧸ P) := by
  letI : Module.Finite K V := Module.Finite.equiv e.symm
  have hdim : Module.finrank K V = M :=
    e.finrank_eq.trans (Module.finrank_fin_fun K)
  have h := P.finrank_quotient_add_finrank
  rw [e.finrank_map_eq]
  rw [hdim] at h
  omega

private theorem chartMat_appLE {k N : ℕ} {T : Scheme.{0}}
    (v : T ⟶ (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left)
    (I : f5_PluckerIndex k N) (hv : ⊤ ≤ v ⁻¹ᵁ f5_complexChart k N I)
    (y : f5rep_ChartVar k N I → Γ(T, ⊤))
    (hy : v ≫ pullback.snd f5_complexStructure (f5_grassmannian k N).hom =
      T.toSpecΓ ≫ f5rep_chartMor I y) :
    (f5sheaf_chartMat I).map
      (((f5_chart k N I).topIso.hom ≫
        (pullback.snd f5_complexStructure (f5_grassmannian k N).hom).app
          (f5_chart k N I)) ≫ v.appLE (f5_complexChart k N I) ⊤ hv).hom =
      f5rep_normMat I y := by
  let V := f5_chart k N I
  let U := f5_complexChart k N I
  let p := pullback.snd f5_complexStructure (f5_grassmannian k N).hom
  let w := f5sheaf_coordMor T I y
  have hvp : v ≫ p = w ≫ V.ι := hy.trans (f5sheaf_coordMor_ι T I y).symm
  have happLE {X : Scheme.{0}} {f g : T ⟶ X} (h : f = g) (W : X.Opens)
      (hf : (⊤ : T.Opens) ≤ f ⁻¹ᵁ W) (hg : (⊤ : T.Opens) ≤ g ⁻¹ᵁ W) :
      f.appLE W ⊤ hf = g.appLE W ⊤ hg := by
    subst g
    rfl
  have hιTop : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := V.ι_preimage_self.ge
  have hι : V.topIso.hom ≫ V.ι.appLE V ⊤ hιTop = 𝟙 _ := by
    rw [Scheme.Opens.ι_appLE]
    change (f5_grassmannian k N).left.presheaf.map (eqToHom V.ι_image_top.symm).op ≫
      (f5_grassmannian k N).left.presheaf.map (homOfLE _).op = 𝟙 _
    rw [← Functor.map_comp]
    exact (f5_grassmannian k N).left.presheaf.map_id _
  have hc : p.app V ≫ v.appLE U ⊤ hv = V.ι.appLE V ⊤ hιTop ≫ w.appLE ⊤ ⊤ le_top := calc
    _ = (v ≫ p).appLE V ⊤ hv := (Scheme.Hom.comp_appLE v p V ⊤ hv).symm
    _ = (w ≫ V.ι).appLE V ⊤ _ := happLE hvp V hv _
    _ = _ := (Scheme.Hom.appLE_comp_appLE w V.ι V ⊤ ⊤ hιTop le_top).symm
  have hchart : (V.topIso.hom ≫ p.app V) ≫ v.appLE U ⊤ hv = w.appTop := by
    calc
      _ = V.topIso.hom ≫ (p.app V ≫ v.appLE U ⊤ hv) := Category.assoc _ _ _
      _ = (V.topIso.hom ≫ V.ι.appLE V ⊤ hιTop) ≫ w.appLE ⊤ ⊤ le_top := by
        rw [hc, Category.assoc]
      _ = w.appTop := by
        rw [hι, Category.id_comp]
        change w.appTop ≫ T.presheaf.map (𝟙 _) = w.appTop
        rw [T.presheaf.map_id, Category.comp_id]
  change (f5sheaf_chartMat I).map ((V.topIso.hom ≫ p.app V) ≫ v.appLE U ⊤ hv).hom = _
  rw [hchart]
  exact f5sheaf_matPullback_chartMat T I y

private noncomputable def multiplicationCoordinates (n D N M : ℕ)
    (e : homogeneousSubmodule (Fin (n + 1)) ℂ D ≃ₗ[ℂ] (Fin N → ℂ))
    (e' : homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1) ≃ₗ[ℂ] (Fin M → ℂ))
    (j : Fin (n + 1)) : (Fin N → ℂ) →ₗ[ℂ] (Fin M → ℂ) :=
  e'.toLinearMap.comp
    ((linearFormMul n D ⟨X j, isHomogeneous_X ℂ j⟩).comp e.symm.toLinearMap)

private theorem map_selMat {R S : Type} [CommRing R] [CommRing S] {k N : ℕ}
    (φ : R →+* S) (I : f5_PluckerIndex k N) :
    (f5sheaf_selMat (A := R) I).map φ = f5sheaf_selMat (A := S) I := by
  ext i j
  change φ (if i = I.1.orderEmbOfFin I.2 j then 1 else 0) =
    (if i = I.1.orderEmbOfFin I.2 j then 1 else 0)
  by_cases h : i = I.1.orderEmbOfFin I.2 j
  · rw [if_pos h, if_pos h, map_one]
  · rw [if_neg h, if_neg h, map_zero]

private theorem chartMatrix_columnSpan {R : Type} [CommRing R] (n D k N M : ℕ)
    (e : homogeneousSubmodule (Fin (n + 1)) ℂ D ≃ₗ[ℂ] (Fin N → ℂ))
    (e' : homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1) ≃ₗ[ℂ] (Fin M → ℂ))
    (I : f5_PluckerIndex k N)
    (φ : Γ((f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left,
      f5_complexChart k N I) →+* R) (ρ : ℂ →+* R)
    (hρ : ρ = φ.comp ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).hom.appLE
        ⊤ (f5_complexChart k N I) le_top).hom)
    (y : f5rep_ChartVar k N I → R)
    (hy : (f5sheaf_chartMat I).map (φ.comp ((f5_chart k N I).topIso.hom ≫
      (pullback.snd f5_complexStructure (f5_grassmannian k N).hom).app
        (f5_chart k N I)).hom) = f5rep_normMat I y) :
    Submodule.span R (Set.range
      ((GrassmannianRankLocusDefs.grassmannianRankChartMatrix n D k N M e e' I).map φ).col) =
      ⨆ j : Fin (n + 1), (LinearMap.ker (f5rep_normMat I y).mulVecLin).map
        (((multiplicationCoordinates n D N M e e' j).toMatrix'.map ρ).mulVecLin) := by
  let Q := f5rep_normMat I y
  let E := f5sheaf_selMat (A := R) I
  let P : Matrix (Fin N) (Fin N) R := 1 - E * Q
  let L (j : Fin (n + 1)) := ((multiplicationCoordinates n D N M e e' j).toMatrix'.map ρ).mulVecLin
  have hP : LinearMap.range P.mulVecLin = LinearMap.ker Q.mulVecLin :=
    projector_range Q E (f5sheaf_normMat_mul_selMat I y)
  change _ = ⨆ j, (LinearMap.ker Q.mulVecLin).map (L j)
  rw [← hP, ← columnSpan_products]
  refine congrArg (fun f : Fin (n + 1) × Fin N → (Fin M → R) =>
    Submodule.span R (Set.range f)) ?_
  funext ji a
  let V := f5_chart k N I
  let p := pullback.snd f5_complexStructure (f5_grassmannian k N).hom
  let R₀ := Γ((f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left,
    f5_complexChart k N I)
  let Q₀ : Matrix (Fin k) (Fin N) R₀ :=
    (f5sheaf_chartMat I).map (V.topIso.hom ≫ p.app V).hom
  let E₀ : Matrix (Fin N) (Fin k) R₀ := f5sheaf_selMat I
  let P₀ : Matrix (Fin N) (Fin N) R₀ := 1 - E₀ * Q₀
  have hQ : Q₀.map φ = Q := hy
  have hP' : P₀.map φ = P := by
    change (φ.mapMatrix (1 - E₀ * Q₀)) = _
    rw [map_sub, map_one]
    change 1 - ((E₀ * Q₀ : Matrix (Fin N) (Fin N) R₀).map φ) = P
    have hp : (E₀ * Q₀ : Matrix (Fin N) (Fin N) R₀).map φ = E * Q :=
      (Matrix.map_mul (L := E₀) (M := Q₀) (f := φ)).trans
        (congrArg₂ (fun (B : Matrix (Fin N) (Fin k) R) (C : Matrix (Fin k) (Fin N) R) =>
          B * C) (map_selMat φ I) hQ)
    exact congrArg (fun B : Matrix (Fin N) (Fin N) R => 1 - B) hp
  let ρ₀ : ℂ →+* R₀ := ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
    (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).hom.appLE
      ⊤ (f5_complexChart k N I) le_top).hom
  change φ (∑ i : Fin N, ρ₀
    (multiplicationCoordinates n D N M e e' ji.1 (Pi.single i 1) a) * P₀ i ji.2) = _
  change _ = ∑ i : Fin N, ρ
    (multiplicationCoordinates n D N M e e' ji.1 (Pi.single i 1) a) * P i ji.2
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  have hcoeff (z : ℂ) : φ (ρ₀ z) = ρ z :=
    congrArg (fun ω : ℂ →+* R => ω z) hρ.symm
  rw [hcoeff]
  congr 1
  exact congrArg (fun A : Matrix (Fin N) (Fin N) R => A i ji.2) hP'

private theorem point_le_ker_iff {G : Scheme.{0}}
    (v : Spec ↧ℂ ⟶ G) (U : G.affineOpens) (hv : ⊤ ≤ v ⁻¹ᵁ U.1)
    (J : G.IdealSheafData) :
    J ≤ v.ker ↔ J.ideal U ≤ RingHom.ker
      (v.appLE U.1 ⊤ hv ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom := by
  let V : (Spec ↧ℂ).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le]
  have hcomap := Scheme.IdealSheafData.ideal_comap_of_le J v U V hv
  have htop : J.comap v ≤ ⊥ ↔ (J.comap v).ideal V ≤ ⊥ := by
    refine ⟨fun h => h V, fun h => Scheme.IdealSheafData.le_of_isAffine h⟩
  rw [htop, hcomap, Ideal.map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot]
  have hker : RingHom.ker (v.appLE U.1 ⊤ hv).hom = RingHom.ker
      (v.appLE U.1 ⊤ hv ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom := by
    ext z
    simp only [RingHom.mem_ker, CommRingCat.hom_comp, RingHom.comp_apply]
    exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).1).symm
  rw [hker]

private theorem appLE_top_eq_appTop {X Y : Scheme.{0}} (f : X ⟶ Y) :
    f.appLE ⊤ ⊤ le_top = f.appTop := by
  change f.appTop ≫ X.presheaf.map (𝟙 _) = f.appTop
  rw [X.presheaf.map_id, Category.comp_id]

private theorem appLE_top_comp {T X Y : Scheme.{0}} (f : T ⟶ X) (g : X ⟶ Y)
    (U : X.Opens) (hU : ⊤ ≤ f ⁻¹ᵁ U) :
    g.appLE ⊤ U le_top ≫ f.appLE U ⊤ hU = (f ≫ g).appTop :=
  (Scheme.Hom.appLE_comp_appLE f g ⊤ U ⊤ le_top hU).trans (appLE_top_eq_appTop (f ≫ g))

private theorem chartEvaluation_coefficients {k N : ℕ}
    (g : ComplexPoint (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure))
    (I : f5_PluckerIndex k N) (hv : ⊤ ≤ g.left ⁻¹ᵁ f5_complexChart k N I) :
    RingHom.id ℂ = ((g.left.appLE (f5_complexChart k N I) ⊤ hv ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom).comp
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).hom.appLE
        ⊤ (f5_complexChart k N I) le_top).hom := by
  let S := Spec (CommRingCat.of ℂ)
  let G := f5_grassmannianOver k N S f5_complexStructure
  let U := f5_complexChart k N I
  have hw : g.left ≫ G.hom = 𝟙 S := Over.w g
  have h : G.hom.appLE ⊤ U le_top ≫ g.left.appLE U ⊤ hv = 𝟙 Γ(S, ⊤) :=
    (appLE_top_comp g.left G.hom U hv).trans
      ((congrArg (fun f : S ⟶ S => f.appTop) hw).trans (Scheme.Hom.id_appTop (X := S)))
  have hc : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      G.hom.appLE ⊤ U le_top ≫ g.left.appLE U ⊤ hv ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = 𝟙 _ := by
    rw [← Category.assoc (G.hom.appLE ⊤ U le_top), h, Category.id_comp, Iso.inv_hom_id]
  exact (congrArg CommRingCat.Hom.hom hc).symm

private theorem chartSpan_appLE (n D k N M : ℕ)
    (e : homogeneousSubmodule (Fin (n + 1)) ℂ D ≃ₗ[ℂ] (Fin N → ℂ))
    (e' : homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1) ≃ₗ[ℂ] (Fin M → ℂ))
    {T : Scheme.{0}}
    (v : T ⟶ (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left)
    (L : f5_PluckerIndex k N) (hL : ⊤ ≤ v ⁻¹ᵁ f5_complexChart k N L)
    (y : f5rep_ChartVar k N L → Γ(T, ⊤))
    (hy : v ≫ pullback.snd f5_complexStructure (f5_grassmannian k N).hom =
      T.toSpecΓ ≫ f5rep_chartMor L y) :
    let G := f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure
    let ρ := ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (v ≫ G.hom).appTop).hom
    Submodule.span Γ(T, ⊤) (Set.range
      ((GrassmannianRankLocusDefs.grassmannianRankChartMatrix n D k N M e e' L).map
        (v.appLE (f5_complexChart k N L) ⊤ hL).hom).col) =
      ⨆ j : Fin (n + 1), (LinearMap.ker (f5rep_normMat L y).mulVecLin).map
        (((multiplicationCoordinates n D N M e e' j).toMatrix'.map ρ).mulVecLin) := by
  let G := f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure
  let U := f5_complexChart k N L
  let φ := (v.appLE U ⊤ hL).hom
  let ρ := ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (v ≫ G.hom).appTop).hom
  refine chartMatrix_columnSpan n D k N M e e' L φ ρ ?_ y (chartMat_appLE v L hL y hy)
  change ρ = φ.comp ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
    G.hom.appLE ⊤ U le_top).hom
  rw [← CommRingCat.hom_comp, Category.assoc, appLE_top_comp v G.hom U hL]

set_option maxHeartbeats 400000 in
private theorem chartIdeal_appLE_eq (n D k N M r : ℕ)
    (e : homogeneousSubmodule (Fin (n + 1)) ℂ D ≃ₗ[ℂ] (Fin N → ℂ))
    (e' : homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1) ≃ₗ[ℂ] (Fin M → ℂ))
    {T : Scheme.{0}} [IsAffine T]
    (v : T ⟶ (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left)
    (I J : f5_PluckerIndex k N)
    (hI : ⊤ ≤ v ⁻¹ᵁ f5_complexChart k N I)
    (hJ : ⊤ ≤ v ⁻¹ᵁ f5_complexChart k N J) :
    (grassmannianRankChartIdeal n D k N M r e e' I).map
      (v.appLE (f5_complexChart k N I) ⊤ hI).hom =
    (grassmannianRankChartIdeal n D k N M r e e' J).map
      (v.appLE (f5_complexChart k N J) ⊤ hJ).hom := by
  let S := Spec (CommRingCat.of ℂ)
  let G := f5_grassmannianOver k N S f5_complexStructure
  let p := pullback.snd f5_complexStructure (f5_grassmannian k N).hom
  let R := Γ(T, ⊤)
  let ρ : ℂ →+* R := ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (v ≫ G.hom).appTop).hom
  let φ (L : f5_PluckerIndex k N) (hL : ⊤ ≤ v ⁻¹ᵁ f5_complexChart k N L) :=
    (v.appLE (f5_complexChart k N L) ⊤ hL).hom
  have hcoords (L : f5_PluckerIndex k N) (hL : ⊤ ≤ v ⁻¹ᵁ f5_complexChart k N L) :
      ∃ y, v ≫ p = T.toSpecΓ ≫ f5rep_chartMor L y :=
    f5sheaf_exists_coord T L (v ≫ p) (by
      rintro _ ⟨x, rfl⟩
      exact hL (Set.mem_univ x))
  obtain ⟨y, hy⟩ := hcoords I hI
  obtain ⟨z, hz⟩ := hcoords J hJ
  have hc : f5rep_chartMor I y = f5rep_chartMor J z :=
    (cancel_epi T.toSpecΓ).mp (hy.symm.trans hz)
  have hpoint : f5rep_chartPoint I y = f5rep_chartPoint J z :=
    (f5rep_toGr_chartMor I y).symm.trans
      ((congrArg (f5rep_toGr k N R) hc).trans (f5rep_toGr_chartMor J z))
  have hk : LinearMap.ker (f5rep_normMat I y).mulVecLin =
      LinearMap.ker (f5rep_normMat J z).mulVecLin :=
    (chartPoint_kernel I y).symm.trans
      ((congrArg (fun K : f5rep_Gr k N R =>
        (f5rep_grassmannianCongr (f5rep_coordEquiv R N) K).toSubmodule) hpoint).trans
        (chartPoint_kernel J z))
  have hs := congrArg (fun K : Submodule R (Fin N → R) =>
    ⨆ j : Fin (n + 1), K.map (((multiplicationCoordinates n D N M e e' j).toMatrix'.map
      ρ).mulVecLin)) hk
  let A := GrassmannianRankLocusDefs.grassmannianRankChartMatrix n D k N M e e' I
  let B := GrassmannianRankLocusDefs.grassmannianRankChartMatrix n D k N M e e' J
  let AI := A.map (φ I hI)
  let BJ := B.map (φ J hJ)
  have hspanI := chartSpan_appLE n D k N M e e' v I hI y hy
  have hspanJ := chartSpan_appLE n D k N M e e' v J hJ z hz
  have he : Submodule.span R (Set.range AI.col) = Submodule.span R (Set.range BJ.col) :=
    hspanI.trans (hs.trans hspanJ.symm)
  have hm : GrassmannianRankLocusDefs.grassmannianMinorIdeal r AI =
      GrassmannianRankLocusDefs.grassmannianMinorIdeal r BJ :=
    (minorIdeal_le_of_columnSpan_le BJ AI he.le).antisymm
      (minorIdeal_le_of_columnSpan_le AI BJ he.ge)
  exact (minorIdeal_map (r := r) A (φ I hI)).trans
    (hm.trans (minorIdeal_map (r := r) B (φ J hJ)).symm)

private theorem openIncl_appLE {G : Scheme.{0}} (U : G.Opens) :
    U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
  apply (cancel_epi U.topIso.hom).mp
  rw [Iso.hom_inv_id, Scheme.Opens.ι_appLE]
  change G.presheaf.map (eqToHom U.ι_image_top.symm).op ≫
    G.presheaf.map (homOfLE _).op = 𝟙 _
  rw [← Functor.map_comp]
  exact G.presheaf.map_id _

private theorem ofIdealTop_at_top {X : Scheme.{0}} [IsAffine X] (K : Ideal Γ(X, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop K).ideal ⟨⊤, isAffineOpen_top X⟩ = K :=
  Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply K

private theorem chartIdeal_pullback_top {T G : Scheme.{0}} [IsAffine T]
    (U : G.Opens) [IsAffine U.toScheme] (f : T ⟶ U.toScheme) (K : Ideal Γ(G, U))
    (hf : ⊤ ≤ (f ≫ U.ι) ⁻¹ᵁ U) :
    ((Scheme.IdealSheafData.ofIdealTop (K.map U.topIso.inv.hom)).comap f).ideal
      ⟨⊤, isAffineOpen_top T⟩ =
      K.map ((f ≫ U.ι).appLE U ⊤ hf).hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_le _
      f ⟨⊤, isAffineOpen_top U.toScheme⟩ ⟨⊤, isAffineOpen_top T⟩ le_top]
  rw [ofIdealTop_at_top, Ideal.map_map, ← CommRingCat.hom_comp]
  have hcomp : U.topIso.inv ≫ f.appLE ⊤ ⊤ le_top = (f ≫ U.ι).appLE U ⊤ hf :=
    ((congrArg (fun m : Γ(G, U) ⟶ Γ(U.toScheme, ⊤) =>
      m ≫ f.appLE ⊤ ⊤ le_top) (openIncl_appLE U)).symm).trans
      (Scheme.Hom.appLE_comp_appLE f U.ι U ⊤ ⊤ U.ι_preimage_self.ge le_top)
  exact congrArg (fun m : Γ(G, U) ⟶ Γ(T, ⊤) => K.map m.hom) hcomp

private theorem map_topIso_inv_injective {G : Scheme.{0}} (U : G.Opens) :
    Function.Injective (Ideal.map U.topIso.inv.hom) := by
  intro J K h
  have h' := congrArg (Ideal.map U.topIso.hom.hom) h
  simpa only [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id,
    CommRingCat.hom_id, Ideal.map_id] using h'

private theorem glue_affine_chartIdeals {G : Scheme.{0}} {ι : Type} (U : ι → G.Opens)
    (hcover : ⨆ i, U i = ⊤) (hU : ∀ i, IsAffineOpen (U i))
    (K : ∀ i, Ideal Γ(G, U i))
    (hcompat : ∀ {T : Scheme.{0}} [IsAffine T] (v : T ⟶ G) (i j : ι)
      (hi : ⊤ ≤ v ⁻¹ᵁ U i) (hj : ⊤ ≤ v ⁻¹ᵁ U j),
      (K i).map (v.appLE (U i) ⊤ hi).hom = (K j).map (v.appLE (U j) ⊤ hj).hom) :
    ∃ J : G.IdealSheafData, ∀ i, J.ideal ⟨U i, hU i⟩ = K i := by
  let C := G.openCoverOfIsOpenCover U hcover
  let J (i : C.I₀) : (C.X i).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop ((K i).map (U i).topIso.inv.hom)
  have hJ (i j : C.I₀) : (J i).comap (pullback.fst (C.f i) (C.f j)) =
      (J j).comap (pullback.snd (C.f i) (C.f j)) := by
    let W := pullback (C.f i) (C.f j)
    let f : W ⟶ (U i).toScheme := pullback.fst (C.f i) (C.f j)
    let g : W ⟶ (U j).toScheme := pullback.snd (C.f i) (C.f j)
    change (J i).comap f = (J j).comap g
    apply Scheme.IdealSheafData.ext
    funext V
    haveI : IsAffine V.1.toScheme := V.2
    haveI : IsAffine (U i).toScheme := hU i
    haveI : IsAffine (U j).toScheme := hU j
    let T := V.1.toScheme
    let fi := V.1.ι ≫ f
    let fj := V.1.ι ≫ g
    let v : T ⟶ G := fi ≫ (U i).ι
    have hv : v = fj ≫ (U j).ι := by
      change (V.1.ι ≫ f) ≫ (U i).ι = (V.1.ι ≫ g) ≫ (U j).ι
      rw [Category.assoc, Category.assoc]
      exact congrArg (fun w : W ⟶ G => V.1.ι ≫ w) pullback.condition
    have hf : ⊤ ≤ v ⁻¹ᵁ U i := by
      change ⊤ ≤ (fi ≫ (U i).ι) ⁻¹ᵁ U i
      rw [Scheme.Hom.comp_preimage, (U i).ι_preimage_self, Scheme.Hom.preimage_top]
    have hg : ⊤ ≤ v ⁻¹ᵁ U j := by
      rw [hv, Scheme.Hom.comp_preimage, (U j).ι_preimage_self, Scheme.Hom.preimage_top]
    apply map_topIso_inv_injective V.1
    let Vtop : T.affineOpens := ⟨⊤, isAffineOpen_top T⟩
    have hpull (L : W.IdealSheafData) :
        (L.comap V.1.ι).ideal Vtop = (L.ideal V).map V.1.topIso.inv.hom := by
      rw [Scheme.IdealSheafData.ideal_comap_of_le _ _ V Vtop V.1.ι_preimage_self.ge]
      exact congrArg (fun z => (L.ideal V).map z) (congrArg CommRingCat.Hom.hom
        (openIncl_appLE V.1))
    rw [← hpull, ← hpull, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp]
    change ((J i).comap fi).ideal Vtop = ((J j).comap fj).ideal Vtop
    refine (chartIdeal_pullback_top (U i) fi (K i) hf).trans
      (?_ : _ = ((J j).comap fj).ideal Vtop)
    refine Eq.trans ?_ (chartIdeal_pullback_top (U j) fj (K j) (hv ▸ hg)).symm
    have hEq := hcompat v i j hf hg
    have hMaps {f₁ f₂ : T ⟶ G} (h : f₁ = f₂)
        (h₁ : ⊤ ≤ f₁ ⁻¹ᵁ U j) (h₂ : ⊤ ≤ f₂ ⁻¹ᵁ U j) :
        f₁.appLE (U j) ⊤ h₁ = f₂.appLE (U j) ⊤ h₂ := by
      subst f₂
      rfl
    rw [← hMaps hv hg (hv ▸ hg)]
    exact hEq
  let F := HodgeLean.Foundations.Curves.Picard.Families.OpenCoverIdealGluing.gluedIdeal C J hJ
  refine ⟨F, fun i => ?_⟩
  haveI : IsAffine (U i).toScheme := hU i
  let V : G.affineOpens := ⟨U i, hU i⟩
  let Vtop : (U i).toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hF := HodgeLean.Foundations.Curves.Picard.Families.OpenCoverIdealGluing.gluedIdeal_comap C J hJ i
  have hh := congrArg (fun L : (U i).toScheme.IdealSheafData => L.ideal Vtop) hF
  change (F.comap (U i).ι).ideal Vtop = (J i).ideal Vtop at hh
  rw [Scheme.IdealSheafData.ideal_comap_of_le _ _ V Vtop (U i).ι_preimage_self.ge,
    openIncl_appLE] at hh
  change (F.ideal V).map (U i).topIso.inv.hom =
    (Scheme.IdealSheafData.ofIdealTop ((K i).map (U i).topIso.inv.hom)).ideal Vtop at hh
  rw [ofIdealTop_at_top] at hh
  exact map_topIso_inv_injective (U i) hh

/-- The minors of the chart multiplication matrices define one ideal sheaf.
Source: Stacks Project, Tag 07Z6, Lemmas 15.8.1–2 and 15.8.4(3). -/
theorem exists_grassmannianRankIdeal_aux (n D k N M s : ℕ)
    (e : homogeneousSubmodule (Fin (n + 1)) ℂ D ≃ₗ[ℂ] (Fin N → ℂ))
    (e' : homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1) ≃ₗ[ℂ] (Fin M → ℂ)) :
    ∃ (hU : ∀ I : f5_PluckerIndex k N, IsAffineOpen (f5_complexChart k N I))
      (J : (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left.IdealSheafData), ∀ I : f5_PluckerIndex k N,
        J.ideal ⟨f5_complexChart k N I, hU I⟩ =
          grassmannianRankChartIdeal n D k N M (M - s) e e' I := by
  refine ⟨complexChart_affine k N, ?_⟩
  exact glue_affine_chartIdeals (f5_complexChart k N) (complexChart_cover k N)
    (complexChart_affine k N) (grassmannianRankChartIdeal n D k N M (M - s) e e')
    (chartIdeal_appLE_eq n D k N M (M - s) e e')

/-- A complex point factors through the determinantal ideal exactly when the
next quotient has dimension at least the prescribed rank.
Source: Stacks Project, Tag 07Z6, Lemma 15.8.4(3), and Mathlib,
Submodule.finrank_quotient_add_finrank. -/
theorem grassmannianRankIdeal_le_pointKer_iff_aux (n D k N M s : ℕ)
    (e : homogeneousSubmodule (Fin (n + 1)) ℂ D ≃ₗ[ℂ] (Fin N → ℂ))
    (e' : homogeneousSubmodule (Fin (n + 1)) ℂ (D + 1) ≃ₗ[ℂ] (Fin M → ℂ))
    (hs : s ≤ M)
    (hU : ∀ I : f5_PluckerIndex k N, IsAffineOpen (f5_complexChart k N I))
    (J : (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure).left.IdealSheafData)
    (hJ : ∀ I : f5_PluckerIndex k N,
        J.ideal ⟨f5_complexChart k N I, hU I⟩ =
          grassmannianRankChartIdeal n D k N M (M - s) e e' I)
    (g : ComplexPoint (f5_grassmannianOver k N (Spec ↧ℂ) f5_complexStructure)) :
    J ≤ g.left.ker ↔
      s ≤ Module.finrank ℂ
        (_ ⧸ nextDegreeProducts n D
          ((f5rep_complexEquiv g).toSubmodule.comap e.toLinearMap)) := by
  let S := Spec (CommRingCat.of ℂ)
  let p := pullback.snd f5_complexStructure (f5_grassmannian k N).hom
  let x : S := IsLocalRing.closedPoint ℂ
  obtain ⟨I, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((complexChart_cover k N).ge (Set.mem_univ (g.left x)))
  let U := f5_complexChart k N I
  have hv : ⊤ ≤ g.left ⁻¹ᵁ U := (Scheme.preimage_eq_top_of_closedPoint_mem g.left hx).ge
  let ψ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
  let φ := (g.left.appLE U ⊤ hv ≫ ψ).hom
  obtain ⟨y, hy⟩ := f5sheaf_exists_coord S I (g.left ≫ p) (by
    rintro _ ⟨z, rfl⟩
    exact hv (Set.mem_univ z))
  let yc := ψ.hom ∘ y
  have hyc : g.left ≫ p = f5rep_chartMor I yc := by
    rw [hy, ← SpecMap_ΓSpecIso_hom]
    exact f5rep_SpecMap_chartMor ψ.hom I y
  have hm := congrArg (fun A : Matrix (Fin k) (Fin N) Γ(S, ⊤) => A.map ψ.hom)
    (chartMat_appLE g.left I hv y hy)
  have hq : (f5sheaf_chartMat I).map (φ.comp ((f5_chart k N I).topIso.hom ≫
      p.app (f5_chart k N I)).hom) = f5rep_normMat I yc := by
    rw [Matrix.map_map, ← f5rep_normMat_map] at hm
    exact hm
  let K := (f5rep_complexEquiv g).toSubmodule
  let P := nextDegreeProducts n D (K.comap e.toLinearMap)
  have hk : K = LinearMap.ker (f5rep_normMat I yc).mulVecLin := by
    let F (w : S ⟶ (f5_grassmannian k N).left) :=
      (f5rep_grassmannianCongr (f5rep_coordEquiv ℂ N) (f5rep_toGr k N ℂ w)).toSubmodule
    have h₀ : K = F (g.left ≫ p) :=
      congrArg (fun B : Module.Grassmannian ℂ (Fin N → ℂ) k => B.toSubmodule)
        (f5rep_complexEquiv_apply g)
    refine h₀.trans ((congrArg F hyc).trans ?_)
    change (f5rep_grassmannianCongr (f5rep_coordEquiv ℂ N)
      (f5rep_toGr k N ℂ (f5rep_chartMor I yc))).toSubmodule = _
    rw [f5rep_toGr_chartMor]
    exact chartPoint_kernel I yc
  let A := GrassmannianRankLocusDefs.grassmannianRankChartMatrix n D k N M e e' I
  have hspan := chartMatrix_columnSpan n D k N M e e' I φ (RingHom.id ℂ)
    (chartEvaluation_coefficients g I hv) yc hq
  have hprod : Submodule.span ℂ (Set.range (A.map φ).col) = P.map e'.toLinearMap := by
    rw [hspan, ← hk]
    change _ = (⨆ j : Fin (n + 1), (K.comap e.toLinearMap).map
      (linearFormMul n D ⟨X j, isHomogeneous_X ℂ j⟩)).map e'.toLinearMap
    rw [Submodule.map_iSup]
    refine congrArg (fun f : Fin (n + 1) → Submodule ℂ (Fin M → ℂ) => ⨆ j, f j) ?_
    funext j
    have hmul : ((multiplicationCoordinates n D N M e e' j).toMatrix'.map
        (RingHom.id ℂ)).mulVecLin = multiplicationCoordinates n D N M e e' j := by
      have hId : (multiplicationCoordinates n D N M e e' j).toMatrix'.map
          (RingHom.id ℂ) = (multiplicationCoordinates n D N M e e' j).toMatrix' := by
        ext a b
        rfl
      rw [hId]
      exact LinearMap.ext (multiplicationCoordinates n D N M e e' j).toMatrix'_mulVec
    rw [hmul, multiplicationCoordinates, Submodule.map_comp, Submodule.map_comp]
    have he : K.map e.symm.toLinearMap = K.comap e.toLinearMap :=
      Submodule.map_equiv_eq_comap_symm e.symm K
    exact congrArg (fun B => (B.map (linearFormMul n D ⟨X j, isHomogeneous_X ℂ j⟩)).map
      e'.toLinearMap) he
  rw [point_le_ker_iff g.left ⟨U, hU I⟩ hv, hJ I]
  change GrassmannianRankLocusDefs.grassmannianMinorIdeal (M - s) A ≤ RingHom.ker φ ↔ _
  rw [minorIdeal_le_ker_iff, Matrix.rank_eq_finrank_span_cols, hprod]
  exact rank_bound_iff_quotient hs e' P

#print axioms exists_grassmannianRankIdeal_aux
#print axioms grassmannianRankIdeal_le_pointKer_iff_aux

end HodgeLean.Foundations.Library.Hilbert

module

public import HodgeLean.Foundations.Library.Hilbert.HilbertChartAffine
public import HodgeLean.Foundations.Library.Hilbert.HilbertHighTwistStepsDefs

/-! # The charts of a projective family over an affine open agree on overlaps (H-hilb U9)

Overlap half of `chartOpen_affinePresentation`. In `Proj ℤ[x₀, …, x_d]` the locus of `D₊(x_j)`
where `x_i / x_j` is invertible lies in `D₊(x_i)` (`basicOpen_awayToSection_chartCoordinate_le`,
from Mathlib's `Proj.awayι_preimage_basicOpen`), and `x_k / x_j = (x_k / x_i) (x_i / x_j)` in
`ℤ[x]_{(x_j x_i)}` (`awayMap_chartCoordinate_mul`). Pulling both back along `chartProjMap` gives
`chartOverlapCompatible` (`chartOverlapCompatible_holds`).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial ComplexProjectiveSpace

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra





/-- The coordinate `x_i` is homogeneous of degree one. -/
theorem X_mem_universalGrading {n : ℕ} (i : Fin (n + 1)) :
    (X i : UniversalRing n) ∈ UniversalGrading n 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X _ i)

set_option backward.isDefEq.respectTransparency.types false in
/-- Mathlib's localization element `x_i / x_j` of `ℤ[x]_{(x_j)}` is the chart coordinate. -/
theorem isLocalizationElem_eq_chartCoordinate {n : ℕ} (i j : Fin (n + 1)) :
    HomogeneousLocalization.Away.isLocalizationElem (X_mem_universalGrading j)
      (X_mem_universalGrading i) = ComplexProjectiveSpace.chartCoordinate j i := by
  rw [HomogeneousLocalization.ext_iff_val]
  unfold ComplexProjectiveSpace.chartCoordinate
  simp

/-- In `Proj ℤ[x₀, …, x_n]`, the locus of `D₊(x_j)` where `x_i / x_j` is invertible lies in
`D₊(x_i)`. -/
theorem basicOpen_awayToSection_chartCoordinate_le {n : ℕ} (i j : Fin (n + 1)) :
    (Proj (UniversalGrading n)).basicOpen
        ((Proj.awayToSection (UniversalGrading n) (X j)).hom
          (ComplexProjectiveSpace.chartCoordinate j i)) ≤
      Proj.basicOpen (UniversalGrading n) (X i) := by
  set D := Proj.basicOpen (UniversalGrading n) (X j)
  have hpre := Proj.awayι_preimage_basicOpen (UniversalGrading n) (X_mem_universalGrading j)
    Nat.one_pos (X_mem_universalGrading i) Nat.one_pos
  rw [isLocalizationElem_eq_chartCoordinate] at hpre
  have h1 : D.ι ⁻¹ᵁ (Proj (UniversalGrading n)).basicOpen
      ((Proj.awayToSection (UniversalGrading n) (X j)).hom
        (ComplexProjectiveSpace.chartCoordinate j i)) =
      D.ι ⁻¹ᵁ Proj.basicOpen (UniversalGrading n) (X i) := by
    rw [← Scheme.Opens.toSpecΓ_preimage_basicOpen]
    have e : Proj.basicOpenToSpec (UniversalGrading n) (X j) ≫
        Proj.awayι (UniversalGrading n) (X j) (X_mem_universalGrading j) Nat.one_pos = D.ι := by
      rw [← Proj.basicOpenIsoSpec_hom _ _ (X_mem_universalGrading j) Nat.one_pos, Proj.awayι,
        Iso.hom_inv_id_assoc]
    rw [← e, Scheme.Hom.comp_preimage, hpre]
    rfl
  have hle : (Proj (UniversalGrading n)).basicOpen
      ((Proj.awayToSection (UniversalGrading n) (X j)).hom
        (ComplexProjectiveSpace.chartCoordinate j i)) ≤ D :=
    Scheme.basicOpen_le _ _
  have h2 := congrArg (D.ι ''ᵁ ·) h1
  simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at h2
  rw [← inf_eq_right.mpr hle, h2]
  exact inf_le_right

set_option backward.isDefEq.respectTransparency.types false in
/-- In `ℤ[x]_{(x_j x_i)}`: `x_k / x_j = (x_k / x_i) (x_i / x_j)`. -/
theorem awayMap_chartCoordinate_mul {n : ℕ} (i j k : Fin (n + 1)) :
    HomogeneousLocalization.awayMap (UniversalGrading n) (X_mem_universalGrading i)
        (rfl : (X j * X i : UniversalRing n) = X j * X i)
          (ComplexProjectiveSpace.chartCoordinate j k) =
      HomogeneousLocalization.awayMap (UniversalGrading n) (X_mem_universalGrading j)
          (mul_comm (X j) (X i) : (X j * X i : UniversalRing n) = X i * X j)
          (ComplexProjectiveSpace.chartCoordinate i k) *
        HomogeneousLocalization.awayMap (UniversalGrading n) (X_mem_universalGrading i)
          (rfl : (X j * X i : UniversalRing n) = X j * X i)
            (ComplexProjectiveSpace.chartCoordinate j i) := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul]
  unfold ComplexProjectiveSpace.chartCoordinate HomogeneousLocalization.Away.mk
  rw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk,
    HomogeneousLocalization.val_awayMap_mk, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr ?_
  rw [Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩


/-- Restricting the pullback of a section `t` of `D₊(x_a)` to an open over `D₊(x_a x_b)` is the
pullback of the image of `t` in `ℤ[x]_{(x_a x_b)}`. -/
theorem appLE_awayToSection_res {n : ℕ} {Z : Scheme.{0}} (π : Z ⟶ Proj (UniversalGrading n))
    (a b : Fin (n + 1)) {x : UniversalRing n} (hx : x = X a * X b) {W B : Z.Opens}
    (hW : W ≤ π ⁻¹ᵁ Proj.basicOpen (UniversalGrading n) (X a)) (hBW : B ≤ W)
    (hB : B ≤ π ⁻¹ᵁ Proj.basicOpen (UniversalGrading n) x)
    (t : HomogeneousLocalization.Away (UniversalGrading n) (X a : UniversalRing n)) :
    (Z.presheaf.map (homOfLE hBW).op).hom
        ((π.appLE _ W hW).hom ((Proj.awayToSection (UniversalGrading n) (X a)).hom t)) =
      (π.appLE _ B hB).hom ((Proj.awayToSection (UniversalGrading n) x).hom
        (HomogeneousLocalization.awayMap (UniversalGrading n)
          (X_mem_universalGrading b) hx t)) := by
  have e : Proj.awayToSection (UniversalGrading n) (X a) ≫ π.appLE _ W hW ≫
      Z.presheaf.map (homOfLE hBW).op =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap (UniversalGrading n)
        (X_mem_universalGrading b) hx) ≫ Proj.awayToSection (UniversalGrading n) x ≫
        π.appLE _ B hB := by
    rw [Proj.awayMap_awayToSection_assoc, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  exact congrArg (fun φ => φ.hom t) e

section Charts

variable {S A H : Scheme.{0}} (p : A ⟶ S) [IsProjective p] (h : H ⟶ S)
  (Z : (pullback p h).IdealSheafData) (U : H.affineOpens)


/-- The charts of a projective family over an affine open are compatible on overlaps: on
`W j ∩ {x_i / x_j ≠ 0}`, which lies in `W i`, `x_k / x_j = (x_k / x_i) (x_i / x_j)`.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), §II.2, Prop. 2.5(b) and §II.7, the gluing of
the standard affine charts of `ℙⁿ` along `D₊(x_i x_j)` (citation not checked against the text). -/
theorem chartOverlapCompatible_holds : chartOverlapCompatible p h Z U := by
  intro i j
  have hWa : ∀ a, chartOpen p h Z U a ≤
      chartProjMap p h Z ⁻¹ᵁ Proj.basicOpen (UniversalGrading _) (X a) := fun a => inf_le_right
  have hψ : ∀ a b, chartRingHom p h Z U a (X b) =
      ((chartProjMap p h Z).appLE _ (chartOpen p h Z U a) (hWa a)).hom
        ((Proj.awayToSection _ (X a)).hom (ComplexProjectiveSpace.chartCoordinate a b)) :=
    fun a b => MvPolynomial.eval₂Hom_X' _ _ b
  have hB : Z.subscheme.basicOpen (chartRingHom p h Z U j (X i)) =
      chartOpen p h Z U j ⊓ chartProjMap p h Z ⁻¹ᵁ (Proj (UniversalGrading _)).basicOpen
        ((Proj.awayToSection _ (X j)).hom (ComplexProjectiveSpace.chartCoordinate j i)) := by
    rw [hψ j i]
    exact Scheme.basicOpen_appLE _ _ _ _ _
  have hBW : Z.subscheme.basicOpen (chartRingHom p h Z U j (X i)) ≤ chartOpen p h Z U j :=
    Z.subscheme.basicOpen_le _
  have hBi : Z.subscheme.basicOpen (chartRingHom p h Z U j (X i)) ≤
      chartProjMap p h Z ⁻¹ᵁ Proj.basicOpen (UniversalGrading _) (X i) := by
    rw [hB]
    exact inf_le_right.trans
      ((chartProjMap p h Z).preimage_mono (basicOpen_awayToSection_chartCoordinate_le i j))
  have hBx : Z.subscheme.basicOpen (chartRingHom p h Z U j (X i)) ≤
      chartProjMap p h Z ⁻¹ᵁ Proj.basicOpen (UniversalGrading _) (X j * X i) := by
    rw [Proj.basicOpen_mul, Scheme.Hom.preimage_inf]
    exact le_inf (hBW.trans (hWa j)) hBi
  have hle : Z.subscheme.basicOpen (chartRingHom p h Z U j (X i)) ≤ chartOpen p h Z U i :=
    le_inf (hBW.trans inf_le_left) hBi
  refine ⟨hle, fun k => ?_⟩
  have e1 := (congrArg (Z.subscheme.presheaf.map (homOfLE hBW).op).hom (hψ j k)).trans
    (appLE_awayToSection_res (chartProjMap p h Z) j i rfl (hWa j) hBW hBx _)
  have e2 := (congrArg (Z.subscheme.presheaf.map (homOfLE hle).op).hom (hψ i k)).trans
    (appLE_awayToSection_res (chartProjMap p h Z) i j (mul_comm (X j) (X i)) (hWa i) hle hBx _)
  have e3 := (congrArg (Z.subscheme.presheaf.map (homOfLE hBW).op).hom (hψ j i)).trans
    (appLE_awayToSection_res (chartProjMap p h Z) j i rfl (hWa j) hBW hBx _)
  refine e1.trans (Eq.trans ?_ (congrArg₂ (· * ·) e2 e3).symm)
  rw [awayMap_chartCoordinate_mul, map_mul, map_mul]

end Charts

end HodgeLean.Foundations.Library.Hilbert

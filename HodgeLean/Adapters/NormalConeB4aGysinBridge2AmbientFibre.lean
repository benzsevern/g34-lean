module

public import HodgeLean.Adapters.NormalConeB4aGysinBridge2LineParameter
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2RegularHypersurface
public import HodgeLean.Adapters.NormalConeB4aGysinBridge2SquareDerivative
public import HodgeLean.Adapters.NormalConeB4aGysinClass
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open

@[expose] public section

/-! # Reformulated bridge of A3-B4a: the special fibre of a smooth family

For `h : Z ⟶ 𝔸¹` smooth with `Z` and its fibre `Z_s` smooth over `ℂ`, the local ring of `Z_s` at a
point `y` has dimension one less than that of `Z` at its image, and the germ of `t − s` is not in
the square of the maximal ideal. In a holomorphic chart of `Z` given by regular coordinates, the
function `t − s` therefore has nonzero derivative at every point of the fibre. Source: Hartshorne,
*Algebraic Geometry*, Theorem III.10.2 and Proposition III.10.4; Matsumura, *Commutative Ring
Theory*, Theorem 14.2. -/

noncomputable section
namespace HodgeLean.Adapters
open CategoryTheory Limits AlgebraicGeometry IsLocalRing Point Topology Filter

/-- The special fibre of a smooth family has codimension one and `t − s` is a regular
parameter. -/
theorem a3b4g_fibre_codim_one {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q) (s : ℂ)
    [Smooth (pullback.fst h (a3b2_point ℂ s) ≫ q)] (y : (pullback h (a3b2_point ℂ s) : Scheme.{0})) :
    ringKrullDim ((pullback h (a3b2_point ℂ s)).presheaf.stalk y) + 1 =
        ringKrullDim (Z.presheaf.stalk (pullback.fst h (a3b2_point ℂ s) y)) ∧
      Z.presheaf.germ ⊤ (pullback.fst h (a3b2_point ℂ s) y) trivial
        (h.appTop (a3b4g_lineParameter s)) ∉
        maximalIdeal (Z.presheaf.stalk (pullback.fst h (a3b2_point ℂ s) y)) ^ 2 := by
  haveI : Smooth q := a3b4a_gysin_ambient_smooth h hq
  let pZ := pullback.fst h (a3b2_point ℂ s)
  let A := Z.presheaf.stalk (pZ y)
  let B := (pullback h (a3b2_point ℂ s)).presheaf.stalk y
  haveI : IsRegularLocalRing A := Smooth.isRegularLocalRing_stalk_complex (f := q) _
  haveI : IsRegularLocalRing B := Smooth.isRegularLocalRing_stalk_complex (f := pZ ≫ q) y
  letI : Algebra A B := (pZ.stalkMap y).hom.toAlgebra
  have hφ : Function.Surjective (algebraMap A B) := a3b4g_fibre_stalkMap_surjective h s y
  have hker := a3b4g_fibre_stalkMap_ker h s y
  have hτ := a3b4g_lineParameter_isSMulRegular h s (pZ y)
  have hτm : Z.presheaf.germ ⊤ (pZ y) trivial (h.appTop (a3b4g_lineParameter s)) ∈
      maximalIdeal A := by
    intro hu
    have h0 : algebraMap A B (Z.presheaf.germ ⊤ (pZ y) trivial
        (h.appTop (a3b4g_lineParameter s))) = 0 := by
      rw [← RingHom.mem_ker]
      change _ ∈ RingHom.ker (pZ.stalkMap y).hom
      rw [hker]
      exact Ideal.mem_span_singleton_self _
    have := hu.map (algebraMap A B)
    rw [h0] at this
    exact not_isUnit_zero this
  exact a3b4g_regular_quotient_not_mem_sq hφ _ hker hτ hτm

/-- Membership in the square of the maximal ideal is detected after an open immersion. -/
theorem a3b4g_germ_mem_sq_of_openImmersion {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (x : X) (W : Y.Opens) (hx : f x ∈ W) (σ : Γ(Y, W))
    (h : X.presheaf.germ (f ⁻¹ᵁ W) x hx (f.app W σ) ∈ maximalIdeal (X.presheaf.stalk x) ^ 2) :
    Y.presheaf.germ W (f x) hx σ ∈ maximalIdeal (Y.presheaf.stalk (f x)) ^ 2 := by
  let e : Y.presheaf.stalk (f x) ≃+* X.presheaf.stalk x :=
    (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  have he : e (Y.presheaf.germ W (f x) hx σ) = X.presheaf.germ (f ⁻¹ᵁ W) x hx (f.app W σ) :=
    Scheme.Hom.germ_stalkMap_apply f W x hx σ
  have hmem := Ideal.mem_map_of_mem e.symm h
  rw [Ideal.map_pow, map_ringEquiv_maximalIdeal e.symm, ← he, RingEquiv.symm_apply_apply] at hmem
  exact hmem

set_option backward.isDefEq.respectTransparency false in
/-- In a holomorphic chart of `Z` given by regular coordinates, `t − s` has nonzero derivative at
the points of the fibre over `s`. -/
theorem a3b4g_lineParameter_fderiv_ne_zero {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of ℂ)}
    (h : Z ⟶ a3b2_line ℂ) [Smooth h] (hq : h ≫ a3b2_lineToBase ℂ = q) (s : ℂ)
    [Smooth (pullback.fst h (a3b2_point ℂ s) ≫ q)] (Z₁ : Z.Opens) {M : ℕ}
    [SmoothOfRelativeDimension M (ComplexPoint.openScheme (Over.mk q) Z₁).hom]
    [LocallyOfFiniteType (ComplexPoint.openScheme (Over.mk q) Z₁).hom]
    (x₁ : ComplexPoint (ComplexPoint.openScheme (Over.mk q) Z₁))
    (y : ComplexPoint (Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q)))
    (hxy : Point.map (ComplexPoint.openInclusion (Over.mk q) Z₁) x₁ =
      Point.map (Over.homMk (pullback.fst h (a3b2_point ℂ s)) rfl :
        Over.mk (pullback.fst h (a3b2_point ℂ s) ≫ q) ⟶ Over.mk q) y) :
    fderiv ℂ (fun a => Point.evaluate (X := Over.mk q) ⊤ (h.appLE ⊤ ⊤ le_top (a3b4g_lineParameter s))
      (Point.map (ComplexPoint.openInclusion (Over.mk q) Z₁)
        ((chartAt (Fin M → ℂ) x₁).symm a))) (chartAt (Fin M → ℂ) x₁ x₁) ≠ 0 := by
  intro hd
  let Y₁ := ComplexPoint.openScheme (Over.mk q) Z₁
  let ι := ComplexPoint.openInclusion (Over.mk q) Z₁
  let σ : Γ(Z, ⊤) := h.appLE ⊤ ⊤ le_top (a3b4g_lineParameter s)
  have hfun : (fun a => Point.evaluate (X := Over.mk q) ⊤ σ (Point.map ι ((chartAt (Fin M → ℂ) x₁).symm a))) =
      fun a => Point.evaluate (X := Y₁) (ι.left ⁻¹ᵁ ⊤) (ι.left.app ⊤ σ)
        ((chartAt (Fin M → ℂ) x₁).symm a) := by
    funext a
    exact Point.evaluate_map ι ⊤ σ _
  have hval : Point.evaluate (X := Y₁) (ι.left ⁻¹ᵁ ⊤) (ι.left.app ⊤ σ) x₁ = 0 := by
    rw [← Point.evaluate_map, hxy, a3b4g_evaluate_lineSection h hq s ⊤ _ trivial]
    exact sub_eq_zero.mpr (a3b4a_lineCoord_fibre h hq s y)
  have hsq := a3b4g_germ_mem_sq_of_fderiv_eq_zero Y₁ x₁ (ι.left ⁻¹ᵁ ⊤) trivial (ι.left.app ⊤ σ) hval
    (by rw [← hfun]; exact hd)
  haveI : IsOpenImmersion ι.left := inferInstanceAs (IsOpenImmersion Z₁.ι)
  have hZ := a3b4g_germ_mem_sq_of_openImmersion ι.left x₁.underlying ⊤ trivial σ hsq
  have hcod := (a3b4g_fibre_codim_one h hq s y.underlying).2
  have hu : ι.left x₁.underlying = pullback.fst h (a3b2_point ℂ s) y.underlying := by
    have := congrArg Point.underlying hxy
    exact this
  apply hcod
  have hσ : σ = h.appTop (a3b4g_lineParameter s) :=
    congrArg (fun φ => φ (a3b4g_lineParameter s))
      (congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_eq_app h (U := ⊤)))
  rw [← hσ]
  have key : ∀ p (_ : ι.left x₁.underlying = p),
      Z.presheaf.germ ⊤ p trivial σ ∈ maximalIdeal (Z.presheaf.stalk p) ^ 2 := by
    rintro p rfl
    exact hZ
  exact key _ hu

end HodgeLean.Adapters

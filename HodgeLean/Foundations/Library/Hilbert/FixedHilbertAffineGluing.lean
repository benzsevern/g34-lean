module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertZariskiSheafProofs

/-! # Universality of a fixed Hilbert family extends from affine test schemes

PAPER: weil-qsqrt3-v1.5.tex l.357 (relative Hilbert schemes, citing Voisin II §3.3.2 pp.90-94).
Paper silent; standard source Nitsure, FGA Explained (2005), ch.5 §5.1 (the Hilbert functor is a
Zariski sheaf, so representability may be tested on affine schemes), citation not checked against
the text.

For a scheme `X` over `ℂ` with twists and a polynomial `P`, and an element `Z` of the fixed
Hilbert presheaf over `H : Over (Spec ℂ)`:
* if two maps `g g' : T ⟶ H` from affine test schemes are equal whenever they pull `Z` back to
  the same ideal, the same holds for every test scheme (`fixedHilbert_hom_eq_of_affine`);
* if `Z` is universal for affine test schemes (every family over an affine `T` is the pullback
  of `Z` along a unique map `T ⟶ H`), it is universal for every `T : Over (Spec ℂ)`
  (`fixedHilbert_universal_of_affine`).

Route: the affine cover of `T.left`; maps glue by `Scheme.Cover.glueMorphisms` and ideals are
compared on `productCover` with `idealSheafData_eq_of_comap_openCover` (unit U6, first half).
Scope: arbitrary `X`, twists, `P` and `H`; no finiteness or Noetherian assumption. This is the
affine-to-all step of `fixedHilbert_universal_of_affineNoetherian` (unit U6, second half, in
`FixedHilbertAffineNoetherian.lean`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap ideal_pullback_comp)

namespace HodgeLean.Foundations.Library.Hilbert

open FixedHilbertZariskiSheafProofs (coverObj coverArrow productCover)

/-- Two maps into `H` that pull an ideal `Z` back to the same ideal are equal, once this holds for
maps from affine test schemes. Source: Hartshorne, Algebraic Geometry (GTM 52, 1977), Ch. II, proof
of Thm. 3.3, Step 3 (morphisms of schemes glue along open covers, here the uniqueness half),
citation not checked against the text. -/
theorem fixedHilbert_hom_eq_of_affine (X : Over (Spec ↧ℂ)) {H : Over (Spec ↧ℂ)}
    (Z : (Product X H).IdealSheafData)
    (hZ : ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] (g g' : T ⟶ H),
      Z.comap (productMap X g) = Z.comap (productMap X g') → g = g')
    {T : Over (Spec ↧ℂ)} (g g' : T ⟶ H)
    (h : Z.comap (productMap X g) = Z.comap (productMap X g')) : g = g' := by
  let 𝒰 := T.left.affineCover
  ext1
  refine 𝒰.hom_ext _ _ fun i => ?_
  haveI : IsAffine (coverObj T 𝒰 i).left := inferInstanceAs (IsAffine (𝒰.X i))
  have e := hZ (coverObj T 𝒰 i) (coverArrow T 𝒰 i ≫ g) (coverArrow T 𝒰 i ≫ g') (by
    rw [ideal_pullback_comp, ideal_pullback_comp, h])
  exact congrArg CommaMorphism.left e

/-- Universality of a fixed Hilbert family for affine test schemes extends to every test scheme over
`ℂ`. Source: Nitsure, Construction of Hilbert and Quot schemes, in FGA Explained (AMS, 2005), ch.5
§5.1 (the Hilbert functor is a Zariski sheaf; representability is local), citation not checked
against the text. -/
theorem fixedHilbert_universal_of_affine (X : Over (Spec ↧ℂ)) (twist : ℕ → X.left.Modules)
    (P : Polynomial ℚ) (H : Over (Spec ↧ℂ))
    (Z : (fixedHilbertPresheaf X twist P).obj (Opposite.op H))
    (hZ : ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left]
      (D : (fixedHilbertPresheaf X twist P).obj (Opposite.op T)),
      ∃! g : T ⟶ H, Z.val.comap (productMap X g) = D.val)
    (T : Over (Spec ↧ℂ)) (D : (fixedHilbertPresheaf X twist P).obj (Opposite.op T)) :
    ∃! g : T ⟶ H, Z.val.comap (productMap X g) = D.val := by
  have huniq : ∀ {Y : Over (Spec ↧ℂ)} (g g' : Y ⟶ H),
      Z.val.comap (productMap X g) = Z.val.comap (productMap X g') → g = g' := by
    intro Y g g' h
    refine fixedHilbert_hom_eq_of_affine X Z.val (fun T _ g g' h => ?_) g g' h
    obtain ⟨g₀, -, hg₀⟩ := hZ T ((fixedHilbertPresheaf X twist P).map g.op Z)
    exact (hg₀ g rfl).trans (hg₀ g' h.symm).symm
  let 𝒰 := T.left.affineCover
  let Di : ∀ i, (fixedHilbertPresheaf X twist P).obj (Opposite.op (coverObj T 𝒰 i)) :=
    fun i => (fixedHilbertPresheaf X twist P).map (coverArrow T 𝒰 i).op D
  have hex : ∀ i, ∃ g : coverObj T 𝒰 i ⟶ H, Z.val.comap (productMap X g) = (Di i).val := by
    intro i
    haveI : IsAffine (coverObj T 𝒰 i).left := inferInstanceAs (IsAffine (𝒰.X i))
    exact (hZ (coverObj T 𝒰 i) (Di i)).exists
  choose gi hgi using hex
  have hcompat : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ (gi i).left =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ (gi j).left := by
    intro i j
    let V : Over (Spec ↧ℂ) := Over.mk (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ T.hom)
    let a : V ⟶ coverObj T 𝒰 i := Over.homMk (pullback.fst (𝒰.f i) (𝒰.f j)) rfl
    let b : V ⟶ coverObj T 𝒰 j := Over.homMk (pullback.snd (𝒰.f i) (𝒰.f j)) (by
      change pullback.snd (𝒰.f i) (𝒰.f j) ≫ 𝒰.f j ≫ T.hom =
        pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ T.hom
      rw [pullback.condition_assoc])
    have hab : a ≫ coverArrow T 𝒰 i = b ≫ coverArrow T 𝒰 j := by
      ext1
      exact pullback.condition
    have e : a ≫ gi i = b ≫ gi j := by
      apply huniq
      rw [ideal_pullback_comp, ideal_pullback_comp, hgi i, hgi j]
      change (D.val.comap (productMap X (coverArrow T 𝒰 i))).comap (productMap X a) =
        (D.val.comap (productMap X (coverArrow T 𝒰 j))).comap (productMap X b)
      rw [← ideal_pullback_comp, ← ideal_pullback_comp, hab]
    exact congrArg CommaMorphism.left e
  let gl : T.left ⟶ H.left := 𝒰.glueMorphisms (fun i => (gi i).left) hcompat
  have hgl : ∀ i, 𝒰.f i ≫ gl = (gi i).left := fun i =>
    𝒰.ι_glueMorphisms (fun i => (gi i).left) hcompat i
  let g : T ⟶ H := Over.homMk gl (by
    refine 𝒰.hom_ext _ _ fun i => ?_
    change 𝒰.f i ≫ gl ≫ H.hom = 𝒰.f i ≫ T.hom
    rw [← Category.assoc, hgl i]
    exact Over.w (gi i))
  have hg : ∀ i, coverArrow T 𝒰 i ≫ g = gi i := by
    intro i
    ext1
    exact hgl i
  have heq : Z.val.comap (productMap X g) = D.val := by
    refine HodgeLean.Foundations.Library.IdealSheaf.idealSheafData_eq_of_comap_openCover
      (productCover X T 𝒰) fun i => ?_
    change (Z.val.comap (productMap X g)).comap (productMap X (coverArrow T 𝒰 i)) =
      D.val.comap (productMap X (coverArrow T 𝒰 i))
    rw [← ideal_pullback_comp, hg i, hgi i]
    rfl
  exact ⟨g, heq, fun g' hg' => huniq g' g (hg'.trans heq.symm)⟩

/-- Contract example: the conclusion of `fixedHilbert_universal_of_affine` at an affine test
scheme agrees with its hypothesis there. -/
example (X : Over (Spec ↧ℂ)) (twist : ℕ → X.left.Modules) (P : Polynomial ℚ)
    (H : Over (Spec ↧ℂ)) (Z : (fixedHilbertPresheaf X twist P).obj (Opposite.op H))
    (hZ : ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left]
      (D : (fixedHilbertPresheaf X twist P).obj (Opposite.op T)),
      ∃! g : T ⟶ H, Z.val.comap (productMap X g) = D.val) :
    ∃! g : H ⟶ H, Z.val.comap (productMap X g) = Z.val :=
  fixedHilbert_universal_of_affine X twist P H Z hZ H Z

#print axioms fixedHilbert_hom_eq_of_affine
#print axioms fixedHilbert_universal_of_affine

end HodgeLean.Foundations.Library.Hilbert

module

public import HodgeLean.Foundations.Library.Families.RelativeTorusTrivializationDefs
public import HodgeLean.Foundations.Library.Families.BundleTriviality
public import HodgeLean.Foundations.Library.Hilbert.ComplexPointsPullback

@[expose] public section

/-! # Fibres of `A(ℂ) → M(ℂ)` and the assembly of the pulled-back trivialization

- `relTorus_fibreHomeomorph`: for `σ : M(ℂ)`, the inclusion `relTorus_fibreIncl` is a
  homeomorphism from the complex points of the fibre `A_σ` onto the fibre of `A(ℂ) → M(ℂ)` over
  `σ` (from `complexPointsPullbackHomeomorph` at `A ×_M Spec ℂ`).
- `relTorus_totalProj_surjective`: `A(ℂ) → M(ℂ)` is surjective (the unit of each fibre).
- (c) `relTorus_pullback_trivialization_of_steps`: the conclusion of
  `relTorus_pullback_trivialization` from local triviality of `A(ℂ) → M(ℂ)` (step (a′)) and the
  normalized triviality of locally trivial maps over `B` (step (b)), both taken as hypotheses. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bundle
open scoped CategoryTheory.MonObj
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.Families

/-- **Fibres of `A(ℂ) → M(ℂ)`.** The complex points of the fibre `A_σ` are homeomorphic, through
`relTorus_fibreIncl`, to the fibre of `A(ℂ) → M(ℂ)` over `σ`. Source:
`Hilbert.complexPointsPullbackHomeomorph` at `A ×_M Spec ℂ`; Hartshorne, Algebraic Geometry, 1977,
II.3.3 (universal property of the fibre product; citation not checked against the text). -/
theorem relTorus_fibreHomeomorph (M : Over (Spec (CommRingCat.of ℂ)))
    (A : RelativeAbelianScheme M.left) (σ : ComplexPoint M) :
    ∃ incl : ComplexPoint (b1_complexFiber A σ).total ≃ₜ
        Point.map (relTorus_totalProj M A) ⁻¹' {σ},
      ∀ P, (incl P : ComplexPoint (Over.mk (A.total.hom ≫ M.hom))) = relTorus_fibreIncl M A σ P := by
  obtain ⟨Ψ, hΨ⟩ := Hilbert.complexPointsPullbackHomeomorph A.total.hom σ.left M.hom
  have hσ : σ.left ≫ M.hom = 𝟙 _ := Over.w σ
  let e : (b1_complexFiber A σ).total ≅
      Over.mk (pullback.snd A.total.hom σ.left ≫ σ.left ≫ M.hom) :=
    Over.isoMk (Iso.refl _) (by
      show 𝟙 _ ≫ pullback.snd A.total.hom σ.left ≫ σ.left ≫ M.hom =
        pullback.snd A.total.hom σ.left
      rw [hσ, Category.comp_id, Category.id_comp])
  let star : ComplexPoint (Over.mk (σ.left ≫ M.hom)) :=
    Over.homMk (𝟙 _) (by
      show 𝟙 _ ≫ σ.left ≫ M.hom = 𝟙 _
      rw [hσ, Category.id_comp])
  haveI : Unique (ComplexPoint (Over.mk (σ.left ≫ M.hom))) :=
    { default := star
      uniq := fun y ↦ by
        have hy : y.left ≫ σ.left ≫ M.hom = 𝟙 _ := Over.w y
        exact Over.OverMorphism.ext ((Category.comp_id _).symm.trans
          ((congrArg (fun t ↦ y.left ≫ t) hσ).symm.trans hy)) }
  have hstar : Point.map (Over.homMk σ.left rfl :
      Over.mk (σ.left ≫ M.hom) ⟶ Over.mk M.hom) star = σ :=
    Over.OverMorphism.ext (Category.id_comp _)
  let E₂ := Ψ.trans (Homeomorph.subtype (Homeomorph.prodUnique _ _)
    (q := fun x ↦ x ∈ Point.map (relTorus_totalProj M A) ⁻¹' {σ}) (fun xy ↦ by
      rw [Subsingleton.elim xy.2 star, hstar]
      exact Iff.rfl))
  refine ⟨(Point.isoMapHomeomorph e).trans E₂, fun P ↦ ?_⟩
  show ((Ψ (Point.map e.hom P)).1).1 = _
  rw [hΨ]
  exact Over.OverMorphism.ext (by
    show P.left ≫ 𝟙 _ ≫ pullback.fst A.total.hom σ.left = P.left ≫ pullback.fst A.total.hom σ.left
    exact congrArg (P.left ≫ ·) (Category.id_comp (pullback.fst A.total.hom σ.left)))

/-- **Surjectivity of `A(ℂ) → M(ℂ)`.** Every complex point of `M` is the image of a complex point
of `A` (the unit of the fibre).
Source: `relTorus_fibreHomeomorph`. -/
theorem relTorus_totalProj_surjective (M : Over (Spec (CommRingCat.of ℂ)))
    (A : RelativeAbelianScheme M.left) :
    Function.Surjective (Point.map (relTorus_totalProj M A)) := fun σ ↦ by
  obtain ⟨incl, -⟩ := relTorus_fibreHomeomorph M A σ
  exact ⟨(incl 1).1, (incl 1).2⟩

/-- **(c) Assembly.** Given local triviality of `A(ℂ) → M(ℂ)` (step (a′)) and the normalized
triviality of locally trivial maps over `B` at `b₀` (step (b)), the pulled-back family over `B`
is trivial, with fibre transports `φ b : A_{q b₀}(ℂ) ≃ₜ A_{q b}(ℂ)`, `φ b₀ = id`: the conclusion
of `relTorus_pullback_trivialization`.
Source: `BundleTriviality.pullback_locallyTrivial`, `BundleTriviality.sliceHomeomorph`,
`relTorus_fibreHomeomorph`; Husemoller, Fibre Bundles, 3rd ed. (1994), Ch. 2, §5 (induced
bundles; citation not checked against the text). -/
theorem relTorus_pullback_trivialization_of_steps (M : Over (Spec (CommRingCat.of ℂ)))
    (A : RelativeAbelianScheme M.left) {B : Type} [TopologicalSpace B] (q : B → ComplexPoint M)
    (hq : Continuous q) (b₀ : B)
    (hloc : ∀ σ : ComplexPoint M, ∃ e : Trivialization
        (Point.map (relTorus_totalProj M A) ⁻¹' {σ}) (Point.map (relTorus_totalProj M A)),
        σ ∈ e.baseSet)
    (htriv : ∀ {Z : Type} [TopologicalSpace Z] (pr : Z → B),
      (∀ b, ∃ e : Trivialization (pr ⁻¹' {b}) pr, b ∈ e.baseSet) →
        ∃ Φ : B × pr ⁻¹' {b₀} ≃ₜ Z, (∀ b y, pr (Φ (b, y)) = b) ∧ ∀ y, Φ (b₀, y) = y) :
    ∃ (φ : ∀ b, ComplexPoint (b1_complexFiber A (q b₀)).total ≃ₜ
        ComplexPoint (b1_complexFiber A (q b)).total)
      (Φ : B × ComplexPoint (b1_complexFiber A (q b₀)).total ≃ₜ
        {x : B × ComplexPoint (Over.mk (A.total.hom ≫ M.hom)) //
          Point.map (relTorus_totalProj M A) x.2 = q x.1}),
      φ b₀ = Homeomorph.refl _ ∧
      ∀ b y, (Φ (b, y)).1 = (b, relTorus_fibreIncl M A (q b) (φ b y)) := by
  choose incl hincl using fun σ ↦ relTorus_fibreHomeomorph M A σ
  let pr := fun x : {x : B × ComplexPoint (Over.mk (A.total.hom ≫ M.hom)) //
      Point.map (relTorus_totalProj M A) x.2 = q x.1} ↦ x.1.1
  obtain ⟨Φ₀, hpr, hb₀⟩ := htriv pr
    (BundleTriviality.pullback_locallyTrivial _ (relTorus_totalProj_surjective M A) hloc q hq)
  let K := fun b ↦ BundleTriviality.pullbackFibreHomeomorph
    (Point.map (relTorus_totalProj M A)) q b
  let R := fun b ↦ BundleTriviality.sliceHomeomorph pr Φ₀ hpr b
  let J₀ := (incl (q b₀)).trans (K b₀).symm
  refine ⟨fun b ↦ ((J₀.trans (R b)).trans (K b)).trans (incl (q b)).symm,
    ((Homeomorph.refl B).prodCongr J₀).trans Φ₀, ?_, ?_⟩
  · refine Homeomorph.ext fun y ↦ ?_
    show ((incl (q b₀)).symm (K b₀ (R b₀ (J₀ y))) : _) = y
    have h0 : R b₀ (J₀ y) = J₀ y := Subtype.ext (hb₀ (J₀ y))
    rw [h0]
    show (incl (q b₀)).symm (K b₀ ((K b₀).symm (incl (q b₀) y))) = y
    rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  · intro b y
    rw [← hincl (q b)]
    show (Φ₀ (b, J₀ y)).1 =
      (b, ((incl (q b) ((incl (q b)).symm (K b (R b (J₀ y))))) : ComplexPoint _))
    rw [Homeomorph.apply_symm_apply]
    exact Prod.ext (hpr b (J₀ y)) rfl

end HodgeLean.Foundations.Library.Families

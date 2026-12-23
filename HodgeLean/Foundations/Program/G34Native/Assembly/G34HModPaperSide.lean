module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModFamilyBaseChange
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_ThetaAdaptedFrame
public import HodgeLean.Ported.FLT.Definitions.Def_AlgebraicGeometry_PolarisedAbelianSchemeOfType

/-! # The paper's side of the rows 47/48 transport: classifying map and fibre identification at ℳ

Two named statements for the row-47/48 application at the paper's `ℳ` (count rule
`state/count-rules/rows-47-48.md`, ADDED CONDITIONS):

- (a) `G34PDBridge.g34HMod_paperClassifyingMap_eq_comp`: the paper's classifying map at `ℳ`
  (`paperClassifyingMap`: `m ↦` the point of Route P's theta-type moduli classifying `obj m` with its
  frame forgotten) is `q' · ≫ c`, for `q'` a theta lift of `obj` into the cover (B3's input) and `c`
  with the point identity of `forgetFrame_classifyingMap` (HM-A2c-2).
- (b) `G34PDBridge.g34HModFamilyFibreIso_fibreIso_congr`: at `q' · ≫ c` the paper's fibre
  identification `paperFibreIso` is the pasting iso `b1_complexFiber_baseChangeIso` followed by the
  cover's `fibreIso'`.

DECIDED: branch 1 (canonical identification). G34 v1.5 l.150 gives `𝒜` as "a universal abelian
scheme f: 𝒜 → ℳ", and l.371 defines `A_z` as "the fibre of 𝒜 over the image of z". The paper makes
no free choice of fibre identification, so its identification at `q m` is the pasting iso followed by
the cover's, transported along `q m = q' m ≫ c` (`paperFibreIso`).

`c` and its point identity are binders (the conclusion shape of `forgetFrame_classifyingMap` at
`𝒪 := ℂ`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily

namespace G34PDBridge

/-- **The paper's classifying map at `ℳ`.** For a family `obj` of framed polarised abelian varieties
over `ℂ` whose polarised objects are of theta type, `m ↦` the complex point of the theta-type fine
moduli `M` (Route P's A2u-2P base) classifying `obj m` with its frame forgotten.
Source: G34 v1.5 §2.1 (subsec:moduli l.150, `weil-qsqrt3-v1.5.tex`; ℳ with
its universal abelian scheme) and Thm. thm:transfer l.371 ("the image of z"); FLT port at 6e837e75,
`PolarisedAbelianScheme.Satisfying.IsFineModuli` (the point map `pt`). -/
def paperClassifyingMap {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (m : B) : ComplexPoint (Over.mk πM) :=
  Over.homMk (pt ℂ (𝟙 _) ⟨(obj m).toPolarisedAbelianScheme, hQ m⟩).1
    (pt ℂ (𝟙 _) ⟨(obj m).toPolarisedAbelianScheme, hQ m⟩).2

/-- **(a) The paper's classifying map factors through the cover (count rule rows 47/48).** If `q'`
lifts the framed points of `obj` to the cover `Hθ` (B3's theta lift: `(q' m).left ≫ ι` is the framed
point of `obj m`) and `c` has the point identity of `forgetFrame_classifyingMap`, then the paper's
classifying map at `M` is `q' · ≫ c`.
Source: G34 v1.5 §2.1 (subsec:moduli l.150) and Thm. thm:transfer l.371
(`weil-qsqrt3-v1.5.tex`; checked against source); `forgetFrame_classifyingMap`
(HM-A2c-2, its point identity). -/
theorem g34HMod_paperClassifyingMap_eq_comp {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1) :
    paperClassifyingMap pt obj hQ = fun m ↦ q' m ≫ c := by
  funext m
  exact Over.OverMorphism.ext (hc ℂ (𝟙 _) (obj m) (hQ m) (q' m).left (hq' m)).symm

/-- **The paper's fibre identification at `ℳ` (branch 1).** At a classifying map `q` with
`q m = q' m ≫ c`, the fibre of `relativeA` over `q m` is identified with `(F).univ m` by the equality
of points, the pasting iso and the cover's identification `fibreIso'`. The paper defines `A_z` as the
fibre of `𝒜` over the image of `z` and makes no other choice.
Source: G34 v1.5 Thm. thm:transfer l.371 (`weil-qsqrt3-v1.5.tex`; checked
against source); `b1_complexFiber_baseChangeIso`; Mathlib `eqToIso`. -/
def paperFibreIso (M M' : Over (Spec (CommRingCat.of ℂ))) (c : M' ⟶ M)
    (relativeA : RelativeAbelianScheme M.left) (q' : B → ComplexPoint M')
    (fibreIso' : ∀ m : B, (b1_complexFiber (S := M') (b1_baseChange relativeA c.left) (q' m)).total ≅
      ((F).univ m).X)
    (q : B → ComplexPoint M) (hq : ∀ m, q m = q' m ≫ c) (m : B) :
    (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X :=
  eqToIso (congrArg (fun t ↦ (b1_complexFiber relativeA t).total) (hq m)) ≪≫
    b1_complexFiber_baseChangeIso relativeA c (q' m) ≪≫ fibreIso' m

/-- **(b) The paper's fibre identification is the pasting iso followed by the cover's (count rule rows
47/48, branch 1).** At `q := q' · ≫ c` the paper's `paperFibreIso` is
`b1_complexFiber_baseChangeIso relativeA c (q' m) ≪≫ fibreIso' m`, the fibre identification in the
conclusion of `g34HModFamilyFibreIso_of_baseChange`.
Source: G34 v1.5 §2.1 (subsec:moduli l.150, "a universal abelian scheme") and Thm. thm:transfer l.371
("the fibre of 𝒜 over the image of z"; `weil-qsqrt3-v1.5.tex`, checked
against source). -/
theorem g34HModFamilyFibreIso_fibreIso_congr (M M' : Over (Spec (CommRingCat.of ℂ)))
    (c : M' ⟶ M) (relativeA : RelativeAbelianScheme M.left) (q' : B → ComplexPoint M')
    (fibreIso' : ∀ m : B, (b1_complexFiber (S := M') (b1_baseChange relativeA c.left) (q' m)).total ≅
      ((F).univ m).X) :
    paperFibreIso M M' c relativeA q' fibreIso' (fun m ↦ q' m ≫ c) (fun _ ↦ rfl) =
      fun m ↦ b1_complexFiber_baseChangeIso relativeA c (q' m) ≪≫ fibreIso' m := by
  funext m
  simp only [paperFibreIso, eqToIso_refl, Iso.refl_trans]

end G34PDBridge

end HodgeLean.Foundations.Program.G34Native

module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PDBridgeDefs
public import HodgeLean.Foundations.Library.Hilbert.ComplexPointsPullback
import HodgeLean.Foundations.Program.RelativeAbelianSchemeAPI

/-! # HM-A2c: the H-mod family comparison along a base change of the moduli

`G34PDBridge.G34HModFamilyFibreIso M A q fibreIso` reads `M` and `A` only through the fibre
product `B ×_{M(ℂ)} A(ℂ)`, the complex fibres `A_{q m}` and `fibreIso`. Along a base change
`c : M' ⟶ M` all three are unchanged (pullback pasting), so:

- `b1_complexFiber_baseChangeIso`: the complex fibre of `c^*A` at `σ` is the complex fibre of `A`
  at `σ ≫ c` (Mathlib `pullbackLeftPullbackSndIso`);
- `G34PDBridge.g34HModFamilyFibreIso_of_baseChange`: the comparison for `(M', c^*A, q', fibreIso')`
  gives the comparison for `(M, A, q' · ≫ c, pasting ≪≫ fibreIso')` (cover to the paper's `ℳ`);
- `G34PDBridge.g34HModFamilyFibreIso_iff_baseChange`: the two are equivalent when `q'` is
  continuous;
- `G34PDBridge.continuous_of_g34HModFamilyFibreIso`: the comparison forces `q` continuous.

DEPARTS from the plain form: the iff carries the binder `hq' : Continuous q'`. Without it the iff is
false: the left side forces `q'` continuous, while the right side reads `q'` only through
`q' · ≫ c` (for `c` the fold map `M ⊔ M ⟶ M` a jumping `q'` breaks the left side and not the
right).

Route: the subtypes `{x : B × (c^*A)(ℂ) // …}` and `{x : B × A(ℂ) // …}` are homeomorphic over
`B` by `(b, a') ↦ (b, pr₁ a')`; continuity of the inverse is `isEmbedding_pairMap`
(`Library/Hilbert/ComplexPointsPullback.lean`, the analytic topology on a fibre product).
Assembly instrument: assumes nothing about H-mod; it transports the comparison.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program

/-- **The complex fibre of a base change at a point is the complex fibre at the composite point**
(pullback pasting). For `c : M' ⟶ M` and a complex point `σ` of `M'`, the fibre of `A` at
`σ ≫ c` is the fibre of `c^*A` at `σ`.
Source: Mathlib `CategoryTheory.Limits.pullbackLeftPullbackSndIso` (pasting of pullback squares);
Hartshorne, *Algebraic Geometry* (1977), II.3.3 (citation not checked against the text). -/
def b1_complexFiber_baseChangeIso {M M' : Over (Spec ↧ℂ)} (A : RelativeAbelianScheme M.left)
    (c : M' ⟶ M) (σ : ComplexPoint M') :
    (b1_complexFiber A (σ ≫ c)).total ≅
      (b1_complexFiber (S := M') (b1_baseChange A c.left) σ).total :=
  Over.isoMk (pullbackLeftPullbackSndIso A.total.hom c.left σ.left).symm
    (pullbackLeftPullbackSndIso_inv_snd_snd A.total.hom c.left σ.left)

end HodgeLean.Foundations.Program

open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.G34Native.G34PaperFamilyFibreComparison

/-- The pullback-pasting isomorphism intertwines the inversion of both chosen fibre group laws.
Source: Severn, G34 v1.5, §2.1 `subsec:moduli`, TeX 149–151 (checked against source), and
`b1_baseChange` and Mathlib `CategoryTheory.Limits.pullbackLeftPullbackSndIso`. -/
theorem b1_complexFiber_baseChangeIso_inv_comm_aux {M M' : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (c : M' ⟶ M) (σ : ComplexPoint M') :
    let X := (b1_complexFiber A (σ ≫ c)).total
    let Y := (b1_complexFiber (S := M') (b1_baseChange A c.left) σ).total
    let e := b1_complexFiber_baseChangeIso A c σ
    ι[X] ≫ e.hom = e.hom ≫ ι[Y] := by
  let X := (b1_complexFiber A (σ ≫ c)).total
  let Y := (b1_complexFiber (S := M') (b1_baseChange A c.left) σ).total
  let e : X ≅ Y := b1_complexFiber_baseChangeIso A c σ
  change ι[X] ≫ e.hom = e.hom ≫ ι[Y]
  obtain ⟨i, hi, hiFst⟩ := b1_baseChange_comp_iso A c.left σ.left
  have heFst : e.inv.left ≫ pullback.fst A.total.hom (σ.left ≫ c.left) =
      pullback.fst (pullback.snd A.total.hom c.left) σ.left ≫ pullback.fst A.total.hom c.left :=
    pullbackLeftPullbackSndIso_hom_fst A.total.hom c.left σ.left
  have heSnd : e.inv.left ≫ pullback.snd A.total.hom (σ.left ≫ c.left) =
      i.hom.left ≫ pullback.snd A.total.hom (σ.left ≫ c.left) :=
    (Over.w e.inv).trans (Over.w i.hom).symm
  have he : e.inv = i.hom :=
    Over.OverMorphism.ext (pullback.hom_ext (heFst.trans hiFst.symm) heSnd)
  have hInv : ι[Y] ≫ e.inv = e.inv ≫ ι[X] := by
    rw [he]
    letI : IsMonHom i.hom := hi
    exact GrpObj.inv_hom i.hom
  apply (cancel_mono e.inv).mp
  rw [Category.assoc, e.hom_inv_id, Category.comp_id, Category.assoc, hInv, e.hom_inv_id_assoc]

#print axioms b1_complexFiber_baseChangeIso_inv_comm_aux

/-- The pullback-pasting isomorphism intertwines the inversion of both chosen fibre group laws.
Source: Severn, G34 v1.5, §2.1 `subsec:moduli`, TeX 149–151 (checked against source), and
`b1_baseChange` and Mathlib `CategoryTheory.Limits.pullbackLeftPullbackSndIso`. -/
theorem b1_complexFiber_baseChangeIso_inv_comm {M M' : Over (Spec ↧ℂ)}
    (A : RelativeAbelianScheme M.left) (c : M' ⟶ M) (σ : ComplexPoint M') :
    let X := (b1_complexFiber A (σ ≫ c)).total
    let Y := (b1_complexFiber (S := M') (b1_baseChange A c.left) σ).total
    let e := b1_complexFiber_baseChangeIso A c σ
    ι[X] ≫ e.hom = e.hom ≫ ι[Y] :=
  b1_complexFiber_baseChangeIso_inv_comm_aux A c σ

#print axioms b1_complexFiber_baseChangeIso_inv_comm

end HodgeLean.Foundations.Program.G34Native.G34PaperFamilyFibreComparison

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily

namespace G34HModFamilyBaseChange

/-- **The pair of projections on complex points of a fibre product, with a second structure map.**
For `f : X ⟶ S`, `g : Y ⟶ S` and `qY = g ≫ qS`, the map `(X ×_S Y)(ℂ) ⟶ X(ℂ) × Y(ℂ)` is a
topological embedding (here `Y` keeps its own structure map `qY`).
Source: `HodgeLean.Foundations.Library.Hilbert.ComplexPointsPullback.isEmbedding_pairMap`. -/
theorem isEmbedding_pullbackPair {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)
    (qS : S ⟶ Spec (CommRingCat.of ℂ)) (qY : Y ⟶ Spec (CommRingCat.of ℂ)) (hY : g ≫ qS = qY) :
    IsEmbedding (fun z : ComplexPoint (Over.mk (pullback.snd f g ≫ qY)) ↦
      (Point.map (Over.homMk (pullback.fst f g)
          ((pullback.condition_assoc (f := f) (g := g) qS).trans
            (congrArg (pullback.snd f g ≫ ·) hY)) :
          Over.mk (pullback.snd f g ≫ qY) ⟶ Over.mk (f ≫ qS)) z,
        Point.map (Over.homMk (pullback.snd f g) rfl :
          Over.mk (pullback.snd f g ≫ qY) ⟶ Over.mk qY) z)) := by
  subst hY
  exact HodgeLean.Foundations.Library.Hilbert.ComplexPointsPullback.isEmbedding_pairMap f g qS

/-- A morphism into `X ×_S Y` with second component `σ` has first component over `σ`.
Source: Mathlib `pullback.condition`. -/
theorem pullback_fst_comp_eq {X Y S Z : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) (p : Z ⟶ pullback f g)
    (σ : Z ⟶ Y) (h : p ≫ pullback.snd f g = σ) : (p ≫ pullback.fst f g) ≫ f = σ ≫ g := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, h]

/-- The first projections of the pasted pullback square agree through the pasting iso.
Source: Mathlib `pullbackLeftPullbackSndIso_hom_fst`. -/
theorem pullback_fst_pasting {W X Y Z Z' : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z) (g' : W ⟶ Y)
    (p : Z' ⟶ pullback (pullback.snd f g) g') :
    (p ≫ pullback.fst (pullback.snd f g) g') ≫ pullback.fst f g =
      (p ≫ (pullbackLeftPullbackSndIso f g g').hom) ≫ pullback.fst f (g' ≫ g) := by
  rw [Category.assoc, Category.assoc, pullbackLeftPullbackSndIso_hom_fst]

variable (M M' : Over (Spec (CommRingCat.of ℂ))) (c : M' ⟶ M) (A : RelativeAbelianScheme M.left)

/-- The projection `c^*A ⟶ A` of total spaces, over `ℂ`.
Source: Mathlib `pullback.fst`, `pullback.condition`. -/
def totalFst : Over.mk ((b1_baseChange A c.left).total.hom ≫ M'.hom) ⟶
    Over.mk (A.total.hom ≫ M.hom) :=
  Over.homMk (pullback.fst A.total.hom c.left)
    ((pullback.condition_assoc (f := A.total.hom) (g := c.left) M.hom).trans
      (congrArg (pullback.snd A.total.hom c.left ≫ ·) (Over.w c)))

/-- The pair `(pr₁, structure map)` on complex points of `c^*A` is a topological embedding.
Source: `isEmbedding_pullbackPair`. -/
theorem isEmbedding_pair :
    IsEmbedding (fun a : ComplexPoint (Over.mk ((b1_baseChange A c.left).total.hom ≫ M'.hom)) ↦
      (Point.map (totalFst M M' c A) a,
        Point.map (G34PDBridge.totalProj M' (b1_baseChange A c.left)) a)) :=
  isEmbedding_pullbackPair A.total.hom c.left M.hom M'.hom (Over.w c)

/-- A complex point of `A` over `σ ≫ c` lifts to a complex point of `c^*A` over `σ`.
Source: Mathlib `pullback.lift`. -/
def liftPoint (a : ComplexPoint (Over.mk (A.total.hom ≫ M.hom))) (σ : ComplexPoint M')
    (h : Point.map (G34PDBridge.totalProj M A) a = σ ≫ c) :
    ComplexPoint (Over.mk ((b1_baseChange A c.left).total.hom ≫ M'.hom)) :=
  Over.homMk (pullback.lift a.left σ.left (congrArg CommaMorphism.left h))
    ((pullback.lift_snd_assoc _ _ _ _).trans (Over.w σ))

/-- `pr₁` of the lift is the given point.
Source: Mathlib `pullback.lift_fst`. -/
theorem totalFst_liftPoint (a : ComplexPoint (Over.mk (A.total.hom ≫ M.hom)))
    (σ : ComplexPoint M') (h : Point.map (G34PDBridge.totalProj M A) a = σ ≫ c) :
    Point.map (totalFst M M' c A) (liftPoint M M' c A a σ h) = a :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

/-- The lift lies over `σ`.
Source: Mathlib `pullback.lift_snd`. -/
theorem totalProj_liftPoint (a : ComplexPoint (Over.mk (A.total.hom ≫ M.hom)))
    (σ : ComplexPoint M') (h : Point.map (G34PDBridge.totalProj M A) a = σ ≫ c) :
    Point.map (G34PDBridge.totalProj M' (b1_baseChange A c.left)) (liftPoint M M' c A a σ h) = σ :=
  Over.OverMorphism.ext (pullback.lift_snd _ _ _)

/-- `pr₁` of a complex point of `c^*A` over `σ` lies over `σ ≫ c`.
Source: Mathlib `pullback.condition`. -/
theorem totalProj_totalFst
    (a : ComplexPoint (Over.mk ((b1_baseChange A c.left).total.hom ≫ M'.hom))) (σ : ComplexPoint M')
    (h : Point.map (G34PDBridge.totalProj M' (b1_baseChange A c.left)) a = σ) :
    Point.map (G34PDBridge.totalProj M A) (Point.map (totalFst M M' c A) a) = σ ≫ c := by
  have hl : a.left ≫ pullback.snd A.total.hom c.left = σ.left := congrArg CommaMorphism.left h
  exact Over.OverMorphism.ext (pullback_fst_comp_eq A.total.hom c.left a.left σ.left hl)

/-- The complex points of `c^*A` over `σ` that `pr₁` sends to `a` are the lift of `a`.
Source: Mathlib `pullback.hom_ext`. -/
theorem eq_liftPoint
    (a' : ComplexPoint (Over.mk ((b1_baseChange A c.left).total.hom ≫ M'.hom)))
    (a : ComplexPoint (Over.mk (A.total.hom ≫ M.hom))) (σ : ComplexPoint M')
    (h : Point.map (G34PDBridge.totalProj M A) a = σ ≫ c)
    (h₁ : Point.map (totalFst M M' c A) a' = a)
    (h₂ : Point.map (G34PDBridge.totalProj M' (b1_baseChange A c.left)) a' = σ) :
    a' = liftPoint M M' c A a σ h :=
  (isEmbedding_pair M M' c A).injective (Prod.ext
    (h₁.trans (totalFst_liftPoint M M' c A a σ h).symm)
    (h₂.trans (totalProj_liftPoint M M' c A a σ h).symm))

/-- The fibre-product subtype of `G34PDBridge.G34HModFamilyFibreIso`: `B ×_{M(ℂ)} A(ℂ)`.
Source: `G34PDBridge.G34HModFamilyFibreIso`. -/
abbrev FibreProduct (N : Over (Spec (CommRingCat.of ℂ))) (A : RelativeAbelianScheme N.left)
    (q : B → ComplexPoint N) : Type :=
  {x : B × ComplexPoint (Over.mk (A.total.hom ≫ N.hom)) //
    Point.map (G34PDBridge.totalProj N A) x.2 = q x.1}

/-- **`B ×_{M'(ℂ)} (c^*A)(ℂ) ≃ₜ B ×_{M(ℂ)} A(ℂ)`** over `B`, by `(b, a') ↦ (b, pr₁ a')`, for a
continuous classifying map `q'` (pullback pasting on complex points).
Source: `isEmbedding_pair`; Mathlib `Homeomorph`. -/
def fibreProductHomeomorph (q' : B → ComplexPoint M') (hq' : Continuous q') :
    FibreProduct M' (b1_baseChange A c.left) q' ≃ₜ FibreProduct M A (fun m ↦ q' m ≫ c) where
  toFun y := ⟨(y.1.1, Point.map (totalFst M M' c A) y.1.2),
    totalProj_totalFst M M' c A y.1.2 (q' y.1.1) y.2⟩
  invFun z := ⟨(z.1.1, liftPoint M M' c A z.1.2 (q' z.1.1) z.2),
    totalProj_liftPoint M M' c A z.1.2 (q' z.1.1) z.2⟩
  left_inv y := Subtype.ext (Prod.ext rfl
    (eq_liftPoint M M' c A y.1.2 _ (q' y.1.1) (totalProj_totalFst M M' c A y.1.2 (q' y.1.1) y.2)
      rfl y.2).symm)
  right_inv z := Subtype.ext (Prod.ext rfl (totalFst_liftPoint M M' c A z.1.2 (q' z.1.1) z.2))
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((Point.continuous_map _).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := by
    refine ((continuous_fst.comp continuous_subtype_val).prodMk ?_).subtype_mk _
    refine (isEmbedding_pair M M' c A).isInducing.continuous_iff.mpr ?_
    have he : ((fun a ↦ (Point.map (totalFst M M' c A) a,
        Point.map (G34PDBridge.totalProj M' (b1_baseChange A c.left)) a)) ∘
          fun z : FibreProduct M A (fun m ↦ q' m ≫ c) ↦
            liftPoint M M' c A z.1.2 (q' z.1.1) z.2) =
        fun z ↦ (z.1.2, q' z.1.1) :=
      funext fun z ↦ Prod.ext (totalFst_liftPoint M M' c A z.1.2 (q' z.1.1) z.2)
        (totalProj_liftPoint M M' c A z.1.2 (q' z.1.1) z.2)
    rw [he]
    exact (continuous_snd.comp continuous_subtype_val).prodMk
      (hq'.comp (continuous_fst.comp continuous_subtype_val))

/-- The homeomorphism acts by `pr₁` on the second coordinate.
Source: `fibreProductHomeomorph`. -/
theorem fibreProductHomeomorph_apply (q' : B → ComplexPoint M') (hq' : Continuous q')
    (y : FibreProduct M' (b1_baseChange A c.left) q') :
    (fibreProductHomeomorph M M' c A q' hq' y).1 = (y.1.1, Point.map (totalFst M M' c A) y.1.2) :=
  rfl

/-- `fibreIncl` lands over its point.
Source: Mathlib `pullback.condition`; `b1_complexFiberPointMap`. -/
theorem totalProj_fibreIncl (N : Over (Spec (CommRingCat.of ℂ))) (A : RelativeAbelianScheme N.left)
    (σ : ComplexPoint N) (P : ComplexPoint (b1_complexFiber A σ).total) :
    Point.map (G34PDBridge.totalProj N A) (G34PDBridge.fibreIncl N A σ P) = σ := by
  have hP : P.left ≫ pullback.snd A.total.hom σ.left = 𝟙 _ := Over.w P
  exact Over.OverMorphism.ext
    ((pullback_fst_comp_eq A.total.hom σ.left P.left (𝟙 _) hP).trans (Category.id_comp _))

/-- **`pr₁` of a fibre point of `c^*A` is the fibre point of `A` through the pasting iso.**
Source: Mathlib `pullbackLeftPullbackSndIso_hom_fst`. -/
theorem totalFst_fibreIncl (σ : ComplexPoint M')
    (P : ComplexPoint (b1_complexFiber (S := M') (b1_baseChange A c.left) σ).total) :
    Point.map (totalFst M M' c A) (G34PDBridge.fibreIncl M' (b1_baseChange A c.left) σ P) =
      G34PDBridge.fibreIncl M A (σ ≫ c)
        (Point.map (b1_complexFiber_baseChangeIso A c σ).inv P) := by
  exact Over.OverMorphism.ext (pullback_fst_pasting A.total.hom c.left σ.left P.left)

end G34HModFamilyBaseChange

namespace G34PDBridge

/-- **The H-mod family comparison forces the classifying map to be continuous.** The fibre product
`B ×_{M(ℂ)} A(ℂ)` maps onto `B` through `Ψ`, so `q m` is the image of `Ψ (m, 0)` in `M(ℂ)`.
Source: `G34PDBridge.G34HModFamilyFibreIso`; upstream `AlgebraicGeometry.Point.continuous_map`
(HodgeConjecture at `2ead713`). -/
theorem continuous_of_g34HModFamilyFibreIso {M : Over (Spec (CommRingCat.of ℂ))}
    {relativeA : RelativeAbelianScheme M.left} {q : B → ComplexPoint M}
    {fibreIso : ∀ m : B, (b1_complexFiber relativeA (q m)).total ≅ ((F).univ m).X}
    (h : G34HModFamilyFibreIso M relativeA q fibreIso) : Continuous q := by
  obtain ⟨θ, Ψ, h1, -⟩ := h
  have hq : q = fun m ↦ Point.map (totalProj M relativeA) (Ψ (m, 0)).1.2 := by
    funext m
    have hmem := (Ψ (m, 0)).2
    have hfst : (Ψ (m, 0)).1.1 = m := congrArg Prod.fst (h1 m 0)
    rw [hfst] at hmem
    exact hmem.symm
  rw [hq]
  exact (Point.continuous_map _).comp (continuous_snd.comp (continuous_subtype_val.comp
    (Ψ.continuous.comp (continuous_id.prodMk continuous_const))))

/-- **The H-mod family comparison is invariant under base change of the moduli (count rule rows
47/48).** For a continuous classifying map `q'`, `G34HModFamilyFibreIso` at a base change `c^*A`
over `M'` is equivalent to it at `A` over `M` with `q' · ≫ c`: it reads only `B ×_{M(ℂ)} A(ℂ)`,
the fibres at `q m` and `fibreIso`. DEPARTS from the plain form by the binder `hq'` (without it the
iff is false; see the module docstring).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), thm:transfer l.371 (the fibre
of 𝒜 over the image of z; checked against source); `G34PDBridge.G34HModFamilyFibreIso`; Mathlib
pullback pasting (`pullbackLeftPullbackSndIso`). -/
theorem g34HModFamilyFibreIso_iff_baseChange (M M' : Over (Spec (CommRingCat.of ℂ)))
    (c : M' ⟶ M) (relativeA : RelativeAbelianScheme M.left) (q' : B → ComplexPoint M')
    (fibreIso' : ∀ m : B, (b1_complexFiber (S := M') (b1_baseChange relativeA c.left) (q' m)).total ≅
      ((F).univ m).X) (hq' : Continuous q') :
    G34HModFamilyFibreIso M' (b1_baseChange relativeA c.left) q' fibreIso' ↔
      G34HModFamilyFibreIso M relativeA (fun m ↦ q' m ≫ c)
        (fun m ↦ b1_complexFiber_baseChangeIso relativeA c (q' m) ≪≫ fibreIso' m) := by
  let Φ := G34HModFamilyBaseChange.fibreProductHomeomorph M M' c relativeA q' hq'
  -- `Φ` sends the fibre point of `c^*A` to the fibre point of `A` through the pasting iso.
  have key : ∀ (m : B) (y : G34HModFamilyBaseChange.FibreProduct M' (b1_baseChange relativeA c.left) q')
      (x : G34Torus) (θ : ∀ m : B, G34Torus ≃ₜ ComplexPoint ((F).univ m).X),
      y.1 = (m, fibreIncl M' (b1_baseChange relativeA c.left) (q' m)
        (Point.map (fibreIso' m).inv (θ m x))) →
      (Φ y).1 = (m, fibreIncl M relativeA (q' m ≫ c)
        (Point.map (b1_complexFiber_baseChangeIso relativeA c (q' m) ≪≫ fibreIso' m).inv
          (θ m x))) := by
    intro m y x θ hy
    rw [G34HModFamilyBaseChange.fibreProductHomeomorph_apply, hy, Iso.trans_inv,
      Point.map_comp_apply]
    exact Prod.ext rfl (G34HModFamilyBaseChange.totalFst_fibreIncl M M' c relativeA (q' m) _)
  constructor
  · rintro ⟨θ, Ψ', h1, h2⟩
    exact ⟨θ, Ψ'.trans Φ, fun m x ↦ key m (Ψ' (m, x)) x θ (h1 m x), h2⟩
  · rintro ⟨θ, Ψ, h1, h2⟩
    refine ⟨θ, Ψ.trans Φ.symm, fun m x ↦ ?_, h2⟩
    let y : G34HModFamilyBaseChange.FibreProduct M' (b1_baseChange relativeA c.left) q' :=
      ⟨(m, fibreIncl M' (b1_baseChange relativeA c.left) (q' m)
        (Point.map (fibreIso' m).inv (θ m x))),
        G34HModFamilyBaseChange.totalProj_fibreIncl M' (b1_baseChange relativeA c.left) (q' m) _⟩
    have hy : Φ y = Ψ (m, x) := Subtype.ext ((key m y x θ rfl).trans (h1 m x).symm)
    have hsymm : Φ.symm (Ψ (m, x)) = y := Φ.symm_apply_eq.mpr hy.symm
    change (Φ.symm (Ψ (m, x))).1 = _
    rw [hsymm]

/-- **Cover to the paper's moduli: the H-mod family comparison descends along a base change**
(count rule rows 47/48, Route F). `G34HModFamilyFibreIso` at the cover `(M', c^*A, q', fibreIso')`
gives it at `(M, A, q' · ≫ c, pasting ≪≫ fibreIso')`. No continuity binder: the hypothesis forces
`q'` continuous (`continuous_of_g34HModFamilyFibreIso`).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), subsec:moduli l.150 and
thm:transfer l.371 (checked against source); `g34HModFamilyFibreIso_iff_baseChange`. -/
theorem g34HModFamilyFibreIso_of_baseChange (M M' : Over (Spec (CommRingCat.of ℂ)))
    (c : M' ⟶ M) (relativeA : RelativeAbelianScheme M.left) (q' : B → ComplexPoint M')
    (fibreIso' : ∀ m : B, (b1_complexFiber (S := M') (b1_baseChange relativeA c.left) (q' m)).total ≅
      ((F).univ m).X)
    (h : G34HModFamilyFibreIso M' (b1_baseChange relativeA c.left) q' fibreIso') :
    G34HModFamilyFibreIso M relativeA (fun m ↦ q' m ≫ c)
      (fun m ↦ b1_complexFiber_baseChangeIso relativeA c (q' m) ≪≫ fibreIso' m) :=
  (g34HModFamilyFibreIso_iff_baseChange M M' c relativeA q' fibreIso'
    (continuous_of_g34HModFamilyFibreIso h)).1 h

end G34PDBridge

end HodgeLean.Foundations.Program.G34Native

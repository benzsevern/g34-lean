module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModPaperSide

/-! # Route (ii) of rows 47/48: the fibre identification of the carrier over the cover, and its transport

PAPER: weil-qsqrt3-v1.5.tex subsec:moduli l.150 (ℳ with a universal abelian scheme 𝒜) and thm:transfer l.371
("let A_z be the fibre of 𝒜 over the image of z"). The carrier over the cover `Hθ` carries the family
`b1_baseChange 𝒜 c.left`, so the transport to the paper's `(ℳ, 𝒜, q, fibreIso)` is
`g34HModFamilyFibreIso_of_baseChange`, with no comparison to FLT's framed family over `H`.

- `classifyingFibreIso`: the fibre of `𝒜` over the paper's classifying point of `obj m`, identified with
  `(F).univ m` by a given fibre identification `e𝒜` at `ℂ` followed by B3's `objIso m`. At the application `𝒜` is
  `gluedFamily` and `e𝒜` its canonical fibre identification `gluedFamily_fibreIso`, which respects the group law,
  the level structure and the polarization and is the only such identification (`gluedFamily_fibreIso_spec`).
- `forgetFrameFibreIso`: the cover carrier's fibre identification at `q' m`, the pasting iso
  `b1_complexFiber_baseChangeIso` (inverted), the equality of points (a), then `classifyingFibreIso`.
- `g34HModFamilyFibreIso_paper_of_cover`: `G34HModFamilyFibreIso` at the cover data
  (`Over.mk (ι ≫ πH)`, `b1_baseChange 𝒜 c.left`, `q'`, `forgetFrameFibreIso`) gives it at the paper's data
  (`Over.mk πM`, `𝒜`, `paperClassifyingMap`, `classifyingFibreIso`).

All inputs are binders or.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily

namespace G34HModForgetFrameCarrier

/-- **The fibre of `𝒜` over the paper's classifying point.** For a relative abelian scheme `𝒜` over the theta-type
fine moduli `M` with identifications `e𝒜` of its base change along the point of each object with that object (at
the application: `gluedFamily_fibreIso`, the canonical one), and B3's identifications `objIso m` of the framed
objects `obj m` with the G34 fibres, the fibre of `𝒜` over the point classifying `obj m` (frame forgotten) is
identified with `(F).univ m`. No choice is made here.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), Thm. thm:transfer l.371 ("the fibre of 𝒜 over
the image of z") and §2.1 subsec:moduli l.150 (checked against source);
`PolarisedAbelianScheme.Satisfying.IsFineModuli.gluedFamily_fibreIso` (HM-A2c-2 round 3, at the application). -/
def classifyingFibreIso {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)] {M : Scheme.{0}}
    {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (𝒜 : RelativeAbelianScheme (Over.mk πM).left)
    (e𝒜 : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S),
      (b1_baseChange 𝒜 (pt S s X).1).total ≅ Over.mk X.val.f)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X) (m : B) :
    (b1_complexFiber (S := Over.mk πM) 𝒜 (G34PDBridge.paperClassifyingMap pt obj hQ m)).total ≅
      ((F).univ m).X :=
  e𝒜 ℂ (𝟙 _) ⟨(obj m).toPolarisedAbelianScheme, hQ m⟩ ≪≫ objIso m

/-- **The fibre identification of the carrier over the cover.** At the cover point `q' m` (B3's theta lift of
`obj m`), the fibre of `b1_baseChange 𝒜 c.left` is the fibre of `𝒜` at `q' m ≫ c` (pasting iso), which is the
paper's classifying point of `obj m` by (a), where `classifyingFibreIso` identifies it with `(F).univ m`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), Thm. thm:transfer l.371 (checked against
source); `b1_complexFiber_baseChangeIso`; `G34PDBridge.g34HMod_paperClassifyingMap_eq_comp` ((a)). -/
def forgetFrameFibreIso {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (𝒜 : RelativeAbelianScheme (Over.mk πM).left)
    (e𝒜 : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S),
      (b1_baseChange 𝒜 (pt S s X).1).total ≅ Over.mk X.val.f)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X) (m : B) :
    (b1_complexFiber (S := Over.mk (ι ≫ πH)) (b1_baseChange 𝒜 c.left) (q' m)).total ≅ ((F).univ m).X :=
  (b1_complexFiber_baseChangeIso 𝒜 c (q' m)).symm ≪≫
    eqToIso (congrArg (fun t ↦ (b1_complexFiber 𝒜 t).total)
      (congrFun (G34PDBridge.g34HMod_paperClassifyingMap_eq_comp ι c hc obj hQ q' hq') m).symm) ≪≫
    classifyingFibreIso 𝒜 e𝒜 obj hQ objIso m

/-- **Moving the classifying map along an equality.** If `q₁ = q₂`, then `G34HModFamilyFibreIso` at `q₂` with the
fibre identifications precomposed by the equality of fibres gives it at `q₁`.
Source: Mathlib `eqToIso_refl` (transport along `rfl`); `G34PDBridge.G34HModFamilyFibreIso`. -/
theorem g34HModFamilyFibreIso_of_eq_point (M : Over (Spec (CommRingCat.of ℂ)))
    (relativeA : RelativeAbelianScheme M.left) (q₁ q₂ : B → ComplexPoint M) (h : q₁ = q₂)
    (fibreIso : ∀ m : B, (b1_complexFiber relativeA (q₁ m)).total ≅ ((F).univ m).X)
    (h₂ : G34PDBridge.G34HModFamilyFibreIso M relativeA q₂
      (fun m ↦ eqToIso (congrArg (fun t ↦ (b1_complexFiber relativeA t).total) (congrFun h m).symm) ≪≫
        fibreIso m)) :
    G34PDBridge.G34HModFamilyFibreIso M relativeA q₁ fibreIso := by
  subst h
  simpa only [eqToIso_refl, Iso.refl_trans] using h₂

/-- **Route (ii) transport (rows 47/48).** `G34HModFamilyFibreIso` at the carrier over the cover (base
`Over.mk (ι ≫ πH)`, family `b1_baseChange 𝒜 c.left`, classifying map `q'`, fibre identification
`forgetFrameFibreIso`) gives `G34HModFamilyFibreIso` at the paper's data: base `Over.mk πM`, family `𝒜`, classifying
map `paperClassifyingMap pt obj hQ` and fibre identification `classifyingFibreIso` (the fibre of `𝒜` over the image
of `m`).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.150 and Thm. thm:transfer
l.371 (checked against source); `G34PDBridge.g34HModFamilyFibreIso_of_baseChange` (HM-A2c),
`G34PDBridge.g34HMod_paperClassifyingMap_eq_comp` ((a)). -/
theorem g34HModFamilyFibreIso_paper_of_cover {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
    {H : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)}
    {ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH}
    {Hθ : Scheme.{0}} (ι : Hθ ⟶ H) {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (𝒜 : RelativeAbelianScheme (Over.mk πM).left)
    (e𝒜 : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S),
      (b1_baseChange 𝒜 (pt S s X).1).total ≅ Over.mk X.val.f)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (hc : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (X : FramedPolarisedAbelianScheme g N n S)
      (hX : PolarisedAbelianScheme.ThetaTypeLocally δ S X.toPolarisedAbelianScheme)
      (y : Spec (CommRingCat.of S) ⟶ Hθ), y ≫ ι = (ptH S s X).1 →
        y ≫ c.left = (pt S s ⟨X.toPolarisedAbelianScheme, hX⟩).1)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hq' : ∀ m, (q' m).left ≫ ι = (ptH ℂ (𝟙 _) (obj m)).1)
    (objIso : ∀ m, Over.mk (obj m).f ≅ ((F).univ m).X)
    (h : G34PDBridge.G34HModFamilyFibreIso (Over.mk (ι ≫ πH)) (b1_baseChange 𝒜 c.left) q'
      (forgetFrameFibreIso ι 𝒜 e𝒜 c hc obj hQ q' hq' objIso)) :
    G34PDBridge.G34HModFamilyFibreIso (Over.mk πM) 𝒜 (G34PDBridge.paperClassifyingMap pt obj hQ)
      (classifyingFibreIso 𝒜 e𝒜 obj hQ objIso) := by
  have h₀ := G34PDBridge.g34HModFamilyFibreIso_of_baseChange (Over.mk πM) (Over.mk (ι ≫ πH)) c 𝒜 q'
    (forgetFrameFibreIso ι 𝒜 e𝒜 c hc obj hQ q' hq' objIso) h
  have hfib : ∀ m, b1_complexFiber_baseChangeIso 𝒜 c (q' m) ≪≫
      forgetFrameFibreIso ι 𝒜 e𝒜 c hc obj hQ q' hq' objIso m =
      eqToIso (congrArg (fun t ↦ (b1_complexFiber 𝒜 t).total)
        (congrFun (G34PDBridge.g34HMod_paperClassifyingMap_eq_comp ι c hc obj hQ q' hq') m).symm) ≪≫
      classifyingFibreIso 𝒜 e𝒜 obj hQ objIso m :=
    fun m ↦ Iso.self_symm_id_assoc _ _
  refine g34HModFamilyFibreIso_of_eq_point (Over.mk πM) 𝒜 _ _
    (G34PDBridge.g34HMod_paperClassifyingMap_eq_comp ι c hc obj hQ q' hq') _ ?_
  simpa only [hfib] using h₀

end G34HModForgetFrameCarrier

end HodgeLean.Foundations.Program.G34Native

module

public import HodgeLean.Foundations.Library.Families.WeilModuliDefs
public import HodgeLean.Foundations.Library.Families.ComponentOpens
public import HodgeLean.Foundations.Program.G34Native.Assembly.G34HModPaperSide
public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitData
public import Mathlib.Analysis.Convex.Contractible

/-! # M2, M3, M3b, A1a, A1b, A2: the paper's ℳ as a component of the Weil-type moduli, and rows 47/48 at ℳ

PAPER: weil-qsqrt3-v1.5.tex §2.1 subsec:moduli l.148-150 (`ℳ = Γ(ℓ)\ℋₙ` is a smooth connected quasi-projective
variety with a universal abelian scheme `𝒜 → ℳ` with `K`-action), §6 lem:locus l.354-360 (a relatively ample line
bundle on the smooth projective family `𝒜 → ℳ`) and thm:transfer l.371 ("since ℳ is irreducible", and `A_z` is
the fibre of `𝒜` over the image of `z`); checked against source.

The paper's ℳ is a chosen connected component of a Weil-type moduli scheme `MK` (fine moduli of Weil pairs,
`WeilPair.IsFineModuli`, finite over FLT's theta-type fine moduli `M` by `φ`). FLT's theta-type fine moduli `M` is
not ℳ: it has no `K`-action field and the wrong dimension.
- M2 `componentOpens`, `paperModuliOpens`, `paperModuli`, `paperForget`: the open subscheme of `MK` on the
  connected component of the classifying point of `origin`, as an object over `Spec ℂ`, and the forget map
  `ℳ ⟶ M` to FLT's theta-type fine moduli `M` (open inclusion, then `φ`).
- M3 `weilClassifyingMap`, `paperModuliClassifyingMap`: the classifying map of the Weil pairs of the G34 fibres into
  `MK`, and into ℳ once its values lie on the component.
- M3b `weilClassifyingMap_mem_component`: a continuous classifying map from the connected `B` lands on the
  component (with a body).
- A1b `paperClassifyingMap_eq_comp_paperForget`: main's theta-type classifying map (into FLT's theta-type fine
  moduli `M`) is the classifying map into ℳ followed by `paperForget` (count condition (a) at ℳ, second half).
- A1a `paperCover`, `paperCoverMap`, `paperCoverLift`, `paperModuliClassifyingMap_eq_comp`: the theta cover
  `Hθ ×_M ℳ` of ℳ and the factorization of the classifying map into ℳ through it (count condition (a) at ℳ, first
  half).
- A2 `g34HModFamilyFibreIso_paperModuli`: the H-mod family comparison at FLT's theta-type fine moduli `M` (the route
  (ii) conclusion, after A1b) gives it at ℳ for the base-changed family, by `g34HModFamilyFibreIso_iff_baseChange`.

DEPARTS: ℳ is built on `ℤ[√-3]` over the family's own lattice `Λ_F`, not on the `𝒪_K`-stable lattice of TeX l.150;
cited reason (Lan, PEL thesis rev. 2021, l.5302-5303, Cor. 1.4.3.8, Rem. 1.4.3.9).

Scope: The existence of `MK` (W2, W3), its smoothness (W4), a Weil structure on the
G34 fibres (H1) and uniformization at ℳ (B1) are not claimed here; `ptK`, `φ`, `w`, `hmem`, `hcont` and the
hypothesis `h` of A2 are binders.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Foundations
open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Program.G34Native.G34PaperModuli

local notation "B" => wtr_Domain 4
local notation "F" => boundary_g34_universalFamily
local notation "origin" => (Subtype.mk 0 (wtr_zero_mem 4) : B)

/-- **M2: the open subscheme on the connected component of a point of a Noetherian scheme.** The component is open
by M1 (`isOpen_connectedComponent_of_noetherianSpace`). Source: Hartshorne, *Algebraic Geometry* (1977), Prop.
I.1.5 and Ex. I.1.7 (citation not checked against the text); `isOpen_connectedComponent_of_noetherianSpace` (M1).
-/
def componentOpens (X : Scheme.{0}) [TopologicalSpace.NoetherianSpace X] (x : X) : X.Opens :=
  ⟨connectedComponent x, isOpen_connectedComponent_of_noetherianSpace x⟩

example (X : Scheme.{0}) [TopologicalSpace.NoetherianSpace X] (x : X) :
    IsOpenImmersion (componentOpens X x).ι := inferInstance

example (X : Scheme.{0}) [TopologicalSpace.NoetherianSpace X] (x : X) :
    x ∈ componentOpens X x := mem_connectedComponent

variable {g N n : ℕ} {δ : Fin g → ℕ} [∀ i, NeZero (δ i)]
  {MK : Scheme.{0}} {πK : MK ⟶ Spec (CommRingCat.of ℂ)}

/-- **The Weil pair of the G34 fibre `obj m`**: the theta-type polarised abelian variety of `obj m` with its Weil
structure `w m`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 (polarized
abelian `2n`-folds of Weil type with their `K`-action; checked against source); `WeilPair`. -/
def objPair (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme) (m : B) :
    WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) ℂ :=
  ⟨⟨(obj m).toPolarisedAbelianScheme, hQ m⟩, w m⟩

/-- **M3: the classifying map of the Weil pairs into the Weil-type moduli `MK`.** `m ↦` the complex point `ptK`
assigns to the Weil pair of `obj m`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 and
thm:transfer l.371 ("the image of z"; checked against source); `WeilPair.IsFineModuli` (the point map `ptK`). -/
def weilClassifyingMap
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme) (m : B) :
    ComplexPoint (Over.mk πK) :=
  Over.homMk (ptK ℂ (𝟙 _) (objPair obj hQ w m)).1 (ptK ℂ (𝟙 _) (objPair obj hQ w m)).2

/-- **M2: the open of `MK` on the connected component of the classifying point of `origin`.** ℳ is connected
(TeX l.150) and irreducible (TeX l.371), while `MK` is not connected in general, so ℳ is one
component: the one through the classifying point of `origin`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 ("a smooth
connected quasi-projective variety") and thm:transfer l.371 ("since ℳ is irreducible"); checked against source;
`componentOpens`. -/
abbrev paperModuliOpens [TopologicalSpace.NoetherianSpace MK]
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme) : MK.Opens :=
  componentOpens MK ((weilClassifyingMap ptK obj hQ w origin).left (IsLocalRing.closedPoint ℂ))

/-- **M2: the paper's ℳ as an object over `Spec ℂ`**: the open subscheme `paperModuliOpens` of `MK` with the
structure map `ι ≫ πK`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150
(`ℳ = Γ(ℓ)\ℋₙ`; checked against source). -/
abbrev paperModuli [TopologicalSpace.NoetherianSpace MK]
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme) :
    Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk ((paperModuliOpens ptK obj hQ w).ι ≫ πK)

/-- **M2: the forget map `ℳ ⟶ M` to FLT's theta-type fine moduli `M`**: the open inclusion into `MK`, then the
finite forget map `φ` (W3's `φ`, with `φ ≫ πM = πK`).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 (checked
against source); base change along `paperForget`. -/
def paperForget [TopologicalSpace.NoetherianSpace MK] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (φ : MK ⟶ M) (hφ : φ ≫ πM = πK) : paperModuli ptK obj hQ w ⟶ Over.mk πM :=
  Over.homMk ((paperModuliOpens ptK obj hQ w).ι ≫ φ) (by simp [paperModuli, hφ])

/-- **M3: the paper's classifying map into ℳ**, given that the classifying points lie on the component (`hmem`):
the lift of `weilClassifyingMap` through the open immersion of ℳ into `MK`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 and
thm:transfer l.371 ("the image of z"; checked against source); Mathlib `IsOpenImmersion.lift`. -/
def paperModuliClassifyingMap [TopologicalSpace.NoetherianSpace MK]
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (hmem : ∀ m, Set.range (weilClassifyingMap ptK obj hQ w m).left.base ⊆
      Set.range (paperModuliOpens ptK obj hQ w).ι.base) (m : B) :
    ComplexPoint (paperModuli ptK obj hQ w) :=
  Over.homMk (IsOpenImmersion.lift (paperModuliOpens ptK obj hQ w).ι
      (weilClassifyingMap ptK obj hQ w m).left (hmem m))
    (by
      simp only [paperModuli, Over.mk_hom]
      rw [IsOpenImmersion.lift_fac_assoc]
      exact (weilClassifyingMap ptK obj hQ w m).w)

/-- **M3b: on the connected `B`, a continuous classifying map lands on the component.** `B` is convex, hence
connected; the underlying Zariski point of a complex point depends continuously on it, so the image of `B` in `MK`
is preconnected and lies in the connected component of the classifying point of `origin`, which is the range of
the open immersion of ℳ. Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 (`ℋₙ` connected;
checked against source); `wtr_periodSet_convex`, `ComplexPoint.continuous_underlying_to_zariski`; Mathlib
`IsPreconnected.subset_connectedComponent`. -/
theorem weilClassifyingMap_mem_component [TopologicalSpace.NoetherianSpace MK]
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (hcont : Continuous (weilClassifyingMap ptK obj hQ w)) (m : B) :
    Set.range (weilClassifyingMap ptK obj hQ w m).left.base ⊆
      Set.range (paperModuliOpens ptK obj hQ w).ι.base := by
  have hB : ContractibleSpace B := by
    have hconv : Convex ℝ (wtr_Domain 4 : Set (Fin (4 ^ 2) → ℂ)) := by
      rw [wtr_domain_coe]
      exact wtr_periodSet_convex 4
    exact hconv.contractibleSpace ⟨0, wtr_zero_mem 4⟩
  have hf : Continuous fun m : B ↦ (weilClassifyingMap ptK obj hQ w m).underlying :=
    (ComplexPoint.continuous_underlying_to_zariski (Over.mk πK)).comp hcont
  rintro _ ⟨p, rfl⟩
  have hp : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
  subst hp
  have hrange : Set.range (paperModuliOpens ptK obj hQ w).ι.base =
      (paperModuliOpens ptK obj hQ w : Set MK) :=
    Scheme.Opens.range_ι _
  rw [hrange]
  exact (isPreconnected_range hf).subset_connectedComponent ⟨origin, rfl⟩ ⟨m, rfl⟩

/-- **A1b (count condition (a) at ℳ, second half): the theta-type classifying map is the paper's classifying map
into ℳ followed by the forget map `ℳ ⟶ M`.** Here `paperClassifyingMap` is main's classifying map into FLT's
theta-type fine moduli `M`, and `hφpt` is W3's point identity of `φ`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 and
thm:transfer l.371 (checked against source); `G34PDBridge.paperClassifyingMap`, Mathlib
`IsOpenImmersion.lift_fac`. -/
theorem paperClassifyingMap_eq_comp_paperForget [TopologicalSpace.NoetherianSpace MK]
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      PolarisedAbelianScheme.Satisfying g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πM}
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (φ : MK ⟶ M) (hφ : φ ≫ πM = πK)
    (hφpt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ))
      (u : WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S),
      (ptK S s u).1 ≫ φ = (pt S s u.1).1)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (hmem : ∀ m, Set.range (weilClassifyingMap ptK obj hQ w m).left.base ⊆
      Set.range (paperModuliOpens ptK obj hQ w).ι.base) :
    G34PDBridge.paperClassifyingMap pt obj hQ =
      fun m ↦ paperModuliClassifyingMap ptK obj hQ w hmem m ≫ paperForget ptK obj hQ w φ hφ := by
  funext m
  refine Over.OverMorphism.ext ?_
  simp only [G34PDBridge.paperClassifyingMap, paperModuliClassifyingMap, paperForget, Over.comp_left,
    Over.homMk_left]
  rw [IsOpenImmersion.lift_fac_assoc]
  exact (hφpt ℂ (𝟙 _) (objPair obj hQ w m)).symm

/-- **A2 (rows 47/48 at ℳ): the H-mod family comparison at FLT's theta-type fine moduli `M` pulls back to ℳ along the
forget map**, at the paper's classifying map into ℳ (continuous). The hypothesis `h` is the route (ii) conclusion at
FLT's theta-type fine moduli `M` (`g34HModFamilyFibreIso_paper_forgetFrameCarrier`), with its classifying map
rewritten by A1b; the conclusion is at ℳ with the base-changed family. DEPARTS (lattice ruling (a)): ℳ is built on
`ℤ[√-3] = QuadraticAlgebra ℤ (-3) 0` over the family's own lattice `Λ_F` (`weil_period_Lattice` with
`weil_period_omega`, multiplication by `√-3`, `HodgeLean/Foundations/Program/WeilPeriod/WeilPeriodLattice.lean:16`,
`:27`). So ℳ and `F` share one lattice and `fibreIsoℳ` is the identity, as at thm:transfer l.371 (`H₁(A_z, ℤ) = Λ`).
This departs from the wording of v1.5 subsec:moduli l.148-150, whose l.150 fixes "an `𝒪_K`-stable lattice `Λ ⊂ V`"
(`K = ℚ(√-3)`, l.530, so `𝒪_K = ℤ[ω]`): `Λ_F` is `ℤ[√-3]`-stable, not `𝒪_K`-stable. Cited reason, line numbers in the
text of Lan's PEL thesis (rev. 2021; checked against source): l.5302-5303 (§1.4: the moduli problems are set up for
any `ℤ`-order `O` invariant under the involution `⋆`), Cor. 1.4.3.8 (l.5764-5779) and Rem. 1.4.3.9 (l.5780-5794). In
characteristic 0 (`□ = ∅`; deduction) these give: the moduli for `(ℤ[√-3], Λ_F)` is the moduli for `(𝒪_K, 𝒪_K·Λ_F)`
at a commensurable level. The statement text below is unchanged by the ruling (its G34 pin is still
`ReflectionInteger`); moving the pin to `ℤ[√-3]` is a separate amend unit. Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`),
§2.1 subsec:moduli l.148-150, §6 lem:locus l.354-360 and thm:transfer l.371 (the fibre of `𝒜` over the image of `z`;
checked against source); `G34PDBridge.g34HModFamilyFibreIso_iff_baseChange`. -/
theorem g34HModFamilyFibreIso_paperModuli [TopologicalSpace.NoetherianSpace MK]
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (φ : MK ⟶ M) (hφ : φ ≫ πM = πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (hmem : ∀ m, Set.range (weilClassifyingMap ptK obj hQ w m).left.base ⊆
      Set.range (paperModuliOpens ptK obj hQ w).ι.base)
    (hcont : Continuous (paperModuliClassifyingMap ptK obj hQ w hmem))
    (relativeA : RelativeAbelianScheme M)
    (fibreIsoℳ : ∀ m : B, (b1_complexFiber (S := paperModuli ptK obj hQ w)
      (b1_baseChange relativeA (paperForget ptK obj hQ w φ hφ).left)
        (paperModuliClassifyingMap ptK obj hQ w hmem m)).total ≅ ((F).univ m).X)
    (h : G34PDBridge.G34HModFamilyFibreIso (Over.mk πM) relativeA
      (fun m ↦ paperModuliClassifyingMap ptK obj hQ w hmem m ≫ paperForget ptK obj hQ w φ hφ)
      (fun m ↦ b1_complexFiber_baseChangeIso relativeA (paperForget ptK obj hQ w φ hφ)
        (paperModuliClassifyingMap ptK obj hQ w hmem m) ≪≫ fibreIsoℳ m)) :
    G34PDBridge.G34HModFamilyFibreIso (paperModuli ptK obj hQ w)
      (b1_baseChange relativeA (paperForget ptK obj hQ w φ hφ).left)
      (paperModuliClassifyingMap ptK obj hQ w hmem) fibreIsoℳ :=
  (G34PDBridge.g34HModFamilyFibreIso_iff_baseChange (Over.mk πM) (paperModuli ptK obj hQ w)
    (paperForget ptK obj hQ w φ hφ) relativeA (paperModuliClassifyingMap ptK obj hQ w hmem)
    fibreIsoℳ hcont).2 h

/-- **A1a data: the theta cover of ℳ, `Hθ ×_M ℳ`, over `Spec ℂ`**: the pullback of the forget-frame map
`c : Hθ ⟶ M` (to FLT's theta-type fine moduli `M`) along `paperForget`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 (checked
against source); the cover `Hθ ×_M ℳ`; Mathlib `pullback.snd`. -/
abbrev paperCover [TopologicalSpace.NoetherianSpace MK] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {H Hθ : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)} (ι : Hθ ⟶ H)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (φ : MK ⟶ M) (hφ : φ ≫ πM = πK) : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (pullback.snd c.left (paperForget ptK obj hQ w φ hφ).left ≫ (paperModuli ptK obj hQ w).hom)

/-- **A1a data: the cover map `Hθ ×_M ℳ ⟶ ℳ`**, the second projection.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 (checked
against source); Mathlib `pullback.snd`. -/
def paperCoverMap [TopologicalSpace.NoetherianSpace MK] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {H Hθ : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)} (ι : Hθ ⟶ H)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (φ : MK ⟶ M) (hφ : φ ≫ πM = πK) :
    paperCover ι c ptK obj hQ w φ hφ ⟶ paperModuli ptK obj hQ w :=
  Over.homMk (pullback.snd c.left (paperForget ptK obj hQ w φ hφ).left) rfl

/-- **A1a data: the theta lift into the cover of ℳ**, from the theta lift `q'` into `Hθ` and the paper's
classifying map into ℳ (they agree in FLT's theta-type fine moduli `M` by main's (a) and A1b: `hagree`).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 (checked
against source); `G34PDBridge.g34HMod_paperClassifyingMap_eq_comp`; Mathlib `pullback.lift`. -/
def paperCoverLift [TopologicalSpace.NoetherianSpace MK] {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {H Hθ : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)} (ι : Hθ ⟶ H)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (φ : MK ⟶ M) (hφ : φ ≫ πM = πK)
    (hmem : ∀ m, Set.range (weilClassifyingMap ptK obj hQ w m).left.base ⊆
      Set.range (paperModuliOpens ptK obj hQ w).ι.base)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hagree : ∀ m, q' m ≫ c = paperModuliClassifyingMap ptK obj hQ w hmem m ≫ paperForget ptK obj hQ w φ hφ)
    (m : B) : ComplexPoint (paperCover ι c ptK obj hQ w φ hφ) :=
  Over.homMk (pullback.lift (q' m).left (paperModuliClassifyingMap ptK obj hQ w hmem m).left
      (congrArg CommaMorphism.left (hagree m)))
    (by simpa using (paperModuliClassifyingMap ptK obj hQ w hmem m).w)

/-- **The paper's classifying map into ℳ factors through the theta cover of ℳ.** Source: G34 v1.5
(`weil-qsqrt3-v1.5.tex`), §2.1 subsec:moduli l.148-150 and thm:transfer l.371 (checked against source); Mathlib
`pullback.lift_snd`. -/
theorem paperModuliClassifyingMap_eq_comp [TopologicalSpace.NoetherianSpace MK]
    {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of ℂ)}
    {H Hθ : Scheme.{0}} {πH : H ⟶ Spec (CommRingCat.of ℂ)} (ι : Hθ ⟶ H)
    (c : Over.mk (ι ≫ πH) ⟶ Over.mk πM)
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme)
    (φ : MK ⟶ M) (hφ : φ ≫ πM = πK)
    (hmem : ∀ m, Set.range (weilClassifyingMap ptK obj hQ w m).left.base ⊆
      Set.range (paperModuliOpens ptK obj hQ w).ι.base)
    (q' : B → ComplexPoint (Over.mk (ι ≫ πH)))
    (hagree : ∀ m, q' m ≫ c = paperModuliClassifyingMap ptK obj hQ w hmem m ≫ paperForget ptK obj hQ w φ hφ) :
    paperModuliClassifyingMap ptK obj hQ w hmem =
      fun m ↦ paperCoverLift ι c ptK obj hQ w φ hφ hmem q' hagree m ≫ paperCoverMap ι c ptK obj hQ w φ hφ := by
  funext m
  refine Over.OverMorphism.ext ?_
  simp [paperCoverLift, paperCoverMap]

/-- W4 at ℳ: the paper's ℳ is smooth over `ℂ` once `MK` is (an open subscheme). -/
example [TopologicalSpace.NoetherianSpace MK] [Smooth πK]
    (ptK : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of ℂ)),
      WeilPair (QuadraticAlgebra ℤ (-3) 0) star 4 g (N + 1) n (PolarisedAbelianScheme.ThetaTypeLocally δ) S →
        SchemeHomOver s πK)
    (obj : B → FramedPolarisedAbelianScheme g N n ℂ)
    (hQ : ∀ m, PolarisedAbelianScheme.ThetaTypeLocally δ ℂ (obj m).toPolarisedAbelianScheme)
    (w : ∀ m, WeilStructure (QuadraticAlgebra ℤ (-3) 0) star 4 (obj m).toPolarisedAbelianScheme) :
    Smooth (paperModuli ptK obj hQ w).hom := by
  dsimp only [paperModuli, Over.mk_hom]
  infer_instance

end HodgeLean.Foundations.Program.G34Native.G34PaperModuli

end

module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicLocalSystemDefs
public import HodgeLean.Foundations.Library.SheafSingular.ManifoldComparisonDefs
public import HodgeLean.Foundations.Program.ConstantSheafLocallyConstantSections

@[expose] public section

/-!
# Parabolic data with empty divisor

PAPER: weil-qsqrt3-v1.5.tex, §8.1, Lemma `lem:gm`, l.466-473 (`R¹a_*K` of the compact family `a : 𝒞 → B`, whose stalk
at `b` is `H¹(C_b; K)`). The paper treats the compact family directly; unit C11's `ParabolicFamily` carries a divisor
`D` and a local system on `Dᶜ`, so the compact family is the case `D = ∅` with the constant system `ℚ`. Standard
sources: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (citation not checked against the
text), for constant sheaves as sheaves of locally constant functions; Bredon, *Sheaf Theory*, 2nd ed. (GTM 170, 1997),
§III.1 (citation not checked against the text), through C18.

Contents, all for the empty divisor and the constant local system `ℚ`:

* `complementPushforwardEmptyIso`: on a locally path-connected space, `j_*ℚ` (C11's `complementPushforward ∅`) is the
  constant sheaf `ℚ`. Sections of `j_*ℚ` over `U` are the flat sections of `ℚ` on `U`, and flat sections of a
  constant system are the locally constant functions (`EmptyDivisor.flatSectionsEquiv`), which are the sections of
  the constant sheaf (`constantSheafSectionEquiv`, main);
* `constantSheafIsoConstants`: Mathlib's constant sheaf is main's `RationalSheafComparison.constants` (the identity);
* `complementPushforward_empty_H1_finite`: on a compact Hausdorff complex curve with finite `H¹(X; ℚ)`, the first
  parabolic cohomology with empty divisor is a quotient of some `ℚⁿ` (the `finite` field of C11's
  `ParabolicFamily`), through the two isomorphisms above and C18's `sheafH_constant_equiv_singular`;
* `EmptyDivisor.LocalProduct` and `EmptyDivisor.LocalProduct.toParabolicChart`: a product chart `π⁻¹(U) ≅ U × Z`
  over `U` (the shape of `TopologicalCoverFamily.local_product`) gives a C11 chart with empty divisor, constant model
  system `ℚ` and model fibre `Z`, over the connected component of `s` in `U`.

Not claimed: anything about a nonempty divisor, local constancy of a higher direct image (C11), or the actual family
(unit G1, `LemGm.actualCompactFamily`).
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.SheafLocalSystem

namespace EmptyDivisor

/-- A locally constant function is a flat section of the constant local system `ℚ`: on the open set where it takes
its value at `x`, transport (the identity) carries every value to every other. Source: Kashiwara–Schapira,
*Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (citation not checked against the text);
`d1_constLocalSystem_transport`. -/
theorem isFlatSection_const_of_isLocallyConstant {B : Type} [TopologicalSpace B] (U : Opens B)
    (s : U → ℚ) (hs : IsLocallyConstant s) : (d1_constLocalSystem B ℚ).IsFlatSection U s := by
  intro x
  refine ⟨⟨Subtype.val '' (s ⁻¹' {s x}),
    U.isOpen.isOpenMap_subtype_val _ (hs.isOpen_fiber (s x))⟩, ?_,
    Set.mem_image_of_mem Subtype.val (show x ∈ s ⁻¹' {s x} from rfl), ?_⟩
  · rintro _ ⟨w, -, rfl⟩
    exact w.2
  · rintro _ _ ⟨wy, hwy, rfl⟩ ⟨wz, hwz, rfl⟩ γ -
    exact (d1_constLocalSystem_transport ℚ (Path.Homotopic.Quotient.mk γ) _).trans
      (hwy.trans hwz.symm)

/-- On a locally path-connected space, a flat section of the constant local system `ℚ` is locally constant: near `x`
take a path-connected neighbourhood inside the flatness neighbourhood and transport along paths in it. Source:
Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (citation not checked against the text);
Mathlib `LocallyPathConnectedSpace.path_connected_basis`, `IsLocallyConstant.iff_eventually_eq`. -/
theorem isLocallyConstant_of_isFlatSection_const {B : Type} [TopologicalSpace B]
    [LocallyPathConnectedSpace B] (U : Opens B) (s : U → ℚ)
    (hs : (d1_constLocalSystem B ℚ).IsFlatSection U s) : IsLocallyConstant s := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨W, hWU, hxW, h⟩ := hs x
  obtain ⟨N, ⟨hN, hNpc⟩, hNW⟩ :=
    (path_connected_basis (x : B)).mem_iff.mp (W.isOpen.mem_nhds hxW)
  have hev : (Subtype.val ⁻¹' N : Set U) ∈ nhds x :=
    (continuous_subtype_val (p := fun b ↦ b ∈ U)).continuousAt.preimage_mem_nhds hN
  filter_upwards [hev] with y hy
  have hj := hNpc.joinedIn (x : B) (mem_of_mem_nhds hN) (y : B) hy
  exact (h (x : B) (y : B) hxW (hNW hy) hj.somePath (fun t ↦ hNW (hj.somePath_mem t))).symm

/-- The inclusion `∅ᶜ → X` of C11's `complementPushforward`, as a continuous map.
Source: `complementPushforward` (the same map). -/
abbrev emptyComplementInclusion (X : Type) [TopologicalSpace X] : C(↥((∅ : Set X)ᶜ), X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The point of `∅ᶜ` over a point of `X`.
Source: Mathlib `Set.notMem_empty`. -/
abbrev toEmptyComplement {X : Type} (x : X) : ↥((∅ : Set X)ᶜ) :=
  ⟨x, Set.notMem_empty x⟩

/-- The sections of `j_*ℚ` over `U` (flat sections of the constant system `ℚ` on `j⁻¹(U) ⊆ ∅ᶜ`) are the locally
constant functions on `U`, on a locally path-connected space.
Source: `isFlatSection_const_of_isLocallyConstant`, `isLocallyConstant_of_isFlatSection_const`; Mathlib
`IsOpen.locallyPathConnectedSpace`. -/
def flatSectionsEquiv {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (U : Opens (TopCat.of X)) :
    (d1_constLocalSystem ↥((∅ : Set X)ᶜ) ℚ).flatSections
        ((Opens.map (TopCat.ofHom (emptyComplementInclusion X))).obj U) ≃+
      LocallyConstant U ℚ where
  toFun t :=
    ⟨fun x ↦ t.1 ⟨toEmptyComplement x.1, x.2⟩, by
      have : LocallyPathConnectedSpace ↥((∅ : Set X)ᶜ) :=
        isClosed_empty.isOpen_compl.locallyPathConnectedSpace
      exact (isLocallyConstant_of_isFlatSection_const _ t.1 t.2).comp_continuous
        (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val
          fun x ↦ Set.notMem_empty x.1) fun x ↦ x.2)⟩
  invFun f :=
    ⟨fun y ↦ f ⟨y.1.1, y.2⟩, isFlatSection_const_of_isLocallyConstant _ _
      (f.isLocallyConstant.comp_continuous
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun y ↦ y.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `flatSectionsEquiv` evaluates a flat section at the point of `∅ᶜ` over `x`.
Source: `flatSectionsEquiv` (definition). -/
theorem flatSectionsEquiv_apply {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (U : Opens (TopCat.of X))
    (t : (d1_constLocalSystem ↥((∅ : Set X)ᶜ) ℚ).flatSections
      ((Opens.map (TopCat.ofHom (emptyComplementInclusion X))).obj U)) (x : U) :
    flatSectionsEquiv U t x = t.1 ⟨toEmptyComplement x.1, x.2⟩ := rfl

/-- The sections of `j_*ℚ` and of the constant sheaf `ℚ` over `U` agree: both are the locally constant functions
on `U`.
Source: `flatSectionsEquiv`; main `constantSheafSectionEquiv`. -/
def sectionIso {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (U : (Opens (TopCat.of X))ᵒᵖ) :
    (complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ)).obj.obj U ≅
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of ℚ)).obj.obj U :=
  ((flatSectionsEquiv U.unop).trans
    (constantSheafSectionEquiv (AddCommGrpCat.of ℚ) U.unop).symm).toAddCommGrpIso

/-- `sectionIso` sends a flat section to the constant-sheaf section with the same values.
Source: `sectionIso` (definition). -/
theorem sectionIso_hom_apply {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (U : (Opens (TopCat.of X))ᵒᵖ)
    (t : (d1_constLocalSystem ↥((∅ : Set X)ᶜ) ℚ).flatSections
      ((Opens.map (TopCat.ofHom (emptyComplementInclusion X))).obj U.unop)) :
    (sectionIso U).hom t =
      (constantSheafSectionEquiv (AddCommGrpCat.of ℚ) U.unop).symm (flatSectionsEquiv U.unop t) :=
  rfl

/-- The section isomorphisms commute with restriction.
Source: main `constantSheafSectionEquiv_restrict`; `flatSectionsEquiv_apply`. -/
theorem sectionIso_naturality {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {U V : (Opens (TopCat.of X))ᵒᵖ} (i : U ⟶ V) :
    (complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ)).obj.map i ≫ (sectionIso V).hom =
      (sectionIso U).hom ≫
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of ℚ)).obj.map i := by
  have hle : V.unop ≤ U.unop := leOfHom i.unop
  ext t
  refine (constantSheafSectionEquiv (AddCommGrpCat.of ℚ) V.unop).injective
    (LocallyConstant.ext fun x ↦ ?_)
  have h := constantSheafSectionEquiv_restrict (X := TopCat.of X) (AddCommGrpCat.of ℚ) U.unop V.unop hle
    ((constantSheafSectionEquiv (AddCommGrpCat.of ℚ) U.unop).symm (flatSectionsEquiv U.unop t)) x
  rw [AddEquiv.apply_symm_apply] at h
  change constantSheafSectionEquiv (AddCommGrpCat.of ℚ) V.unop
      ((constantSheafSectionEquiv (AddCommGrpCat.of ℚ) V.unop).symm
        (flatSectionsEquiv V.unop
          ((complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ)).obj.map i t))) x =
    constantSheafSectionEquiv (AddCommGrpCat.of ℚ) V.unop
      (((constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of ℚ)).obj.map i
        ((constantSheafSectionEquiv (AddCommGrpCat.of ℚ) U.unop).symm
          (flatSectionsEquiv U.unop t))) x
  rw [AddEquiv.apply_symm_apply]
  exact h.symm

end EmptyDivisor

/-- **`j_*ℚ` with empty divisor is the constant sheaf.** On a locally path-connected space `X`, C11's
`complementPushforward ∅ ℚ` (the pushforward of the flat sections of `ℚ` along `∅ᶜ → X`) is isomorphic to the
constant sheaf `ℚ`; on sections over `U` both are the locally constant functions on `U`. Source:
Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (citation not checked against the
text); `EmptyDivisor.sectionIso`, `EmptyDivisor.sectionIso_naturality`; Mathlib `ObjectProperty.isoMk`. -/
def complementPushforwardEmptyIso (X : Type) [TopologicalSpace X] [LocallyPathConnectedSpace X] :
    complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ) ≅
      (constantSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of ℚ) :=
  ObjectProperty.isoMk _
    (NatIso.ofComponents EmptyDivisor.sectionIso EmptyDivisor.sectionIso_naturality)

/-- Mathlib's constant sheaf `ℚ` is main's `RationalSheafComparison.constants` (the same sheaf: `constants X` is
`TopCat.Sheaf.constantFunctor X` at `ℚ`, an abbreviation of `constantSheaf`).
Source: `HodgeLean.Topology.RationalSheafComparison.constants`; HodgeConjecture `TopCat.Sheaf.constantFunctor`. -/
def constantSheafIsoConstants (X : TopCat.{0}) :
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℚ) ≅
      HodgeLean.Topology.RationalSheafComparison.constants X :=
  Iso.refl _

/-- **Finite first parabolic cohomology with empty divisor.** On a compact Hausdorff space with a complex atlas and
finite-dimensional `H¹(X; ℚ)` (singular), `H¹(X, j_*ℚ)` with `D = ∅` is the image of some `ℚⁿ`: it is `H¹(X; ℚ)` of
the constant sheaf (`complementPushforwardEmptyIso`, `constantSheafIsoConstants`), which is singular `H¹(X; ℚ)` by
C18. Source: Bredon, *Sheaf Theory*, 2nd ed. (GTM 170, 1997), §III.1, Theorem III.1.1 (citation not checked against
the text), through `SheafSingular.sheafH_constant_equiv_singular`; Mathlib `Module.Finite.exists_fin'`. -/
theorem complementPushforward_empty_H1_finite (X : TopCat.{0}) [ChartedSpace ℂ X] [CompactSpace X]
    [T2Space X] [LocallyConnectedSpace X]
    [Module.Finite ℚ (AlgebraicTopology.Singular.Cohomology ℚ X 1)] :
    ∃ (n : ℕ) (f : (Fin n → ℚ) →+
      Sheaf.H.{0} (complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ)) 1),
      Function.Surjective f := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  obtain ⟨n, g, hg⟩ :=
    Module.Finite.exists_fin' ℚ (AlgebraicTopology.Singular.Cohomology ℚ X 1)
  let e : complementPushforward (∅ : Set X) (d1_constLocalSystem _ ℚ) ≅
      HodgeLean.Topology.RationalSheafComparison.constants X :=
    complementPushforwardEmptyIso X ≪≫ constantSheafIsoConstants X
  let L := SheafSingular.sheafH_constant_equiv_singular (E := ℂ) X 1
  refine ⟨n, (Sheaf.H.map e.inv 1).comp (L.symm.toLinearMap.comp g).toAddMonoidHom, fun y ↦ ?_⟩
  obtain ⟨v, hv⟩ := hg (L (Sheaf.H.map e.hom 1 y))
  refine ⟨v, ?_⟩
  change Sheaf.H.map e.inv 1 (L.symm (g v)) = y
  rw [hv, LinearEquiv.symm_apply_apply, ← Sheaf.H.map_comp_apply, Iso.hom_inv_id,
    Sheaf.H.map_id_apply]

namespace EmptyDivisor

/-- A product chart of `π : X → S` around `s`: an open `U ∋ s` and a partial homeomorphism `e` from `π⁻¹(U)` onto
`U × Z` lying over `U`. This is the shape of the field `TopologicalCoverFamily.local_product`.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, p. 7 (locally on the base the configuration is
topologically trivial; as cited in C11's `ParabolicChartData`). -/
structure LocalProduct {X S : Type} [TopologicalSpace X] [TopologicalSpace S] (π : C(X, S)) (s : S)
    (Z : Type) [TopologicalSpace Z] where
  /-- The open neighbourhood of `s`. -/
  U : Set S
  /-- The product chart. -/
  e : OpenPartialHomeomorph X (S × Z)
  /-- `U` is open. -/
  isOpen : IsOpen U
  /-- `s ∈ U`. -/
  mem : s ∈ U
  /-- The chart is defined on `π⁻¹(U)`. -/
  source_eq : e.source = π ⁻¹' U
  /-- Its image is `U × Z`. -/
  target_eq : e.target = U ×ˢ Set.univ
  /-- It lies over `U`. -/
  fst_eq : ∀ x ∈ e.source, (e x).1 = π x

namespace LocalProduct

variable {X S Z : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace Z]
  [LocallyConnectedSpace S] {π : C(X, S)} {s : S}

/-- The connected component of `s` in `U`, an open connected neighbourhood of `s` (the base is locally connected).
Source: Mathlib `IsOpen.connectedComponentIn`. -/
def V (P : LocalProduct π s Z) : Opens S :=
  ⟨connectedComponentIn P.U s, P.isOpen.connectedComponentIn⟩

/-- `V ⊆ U`.
Source: Mathlib `connectedComponentIn_subset`. -/
theorem V_subset (P : LocalProduct π s Z) : (P.V : Set S) ⊆ P.U :=
  connectedComponentIn_subset _ _

/-- Points over `V` lie in the source of the chart.
Source: `LocalProduct.source_eq`, `V_subset`. -/
theorem mem_source (P : LocalProduct π s Z) {x : X} (hx : π x ∈ P.V) : x ∈ P.e.source := by
  rw [P.source_eq]
  exact P.V_subset hx

/-- Points of `V × Z` lie in the target of the chart.
Source: `LocalProduct.target_eq`, `V_subset`. -/
theorem mem_target (P : LocalProduct π s Z) {v : S} (hv : v ∈ P.V) (z : Z) :
    (v, z) ∈ P.e.target := by
  rw [P.target_eq]
  exact ⟨P.V_subset hv, Set.mem_univ z⟩

/-- The inverse chart lies over `V`.
Source: `LocalProduct.fst_eq`; Mathlib `OpenPartialHomeomorph.right_inv`. -/
theorem π_symm (P : LocalProduct π s Z) {v : S} (hv : v ∈ P.V) (z : Z) :
    π (P.e.symm (v, z)) = v := by
  rw [← P.fst_eq _ (P.e.map_target (P.mem_target hv z)), P.e.right_inv (P.mem_target hv z)]

/-- The trivialization `π⁻¹(V) ≃ₜ V × Z`, the restriction of the product chart.
Source: Mathlib `OpenPartialHomeomorph.continuousOn`, `OpenPartialHomeomorph.continuousOn_symm`. -/
def homeomorph (P : LocalProduct π s Z) : ↥(π ⁻¹' (P.V : Set S)) ≃ₜ ↥(P.V : Set S) × Z where
  toFun x := (⟨π x.1, x.2⟩, (P.e x.1).2)
  invFun y := ⟨P.e.symm (y.1.1, y.2), by
    rw [Set.mem_preimage, P.π_symm y.1.2 y.2]
    exact y.1.2⟩
  left_inv x := by
    apply Subtype.ext
    change P.e.symm (π x.1, (P.e x.1).2) = x.1
    have h : (π x.1, (P.e x.1).2) = P.e x.1 :=
      Prod.ext (P.fst_eq _ (P.mem_source x.2)).symm rfl
    rw [h, P.e.left_inv (P.mem_source x.2)]
  right_inv y := by
    refine Prod.ext (Subtype.ext (P.π_symm y.1.2 y.2)) ?_
    change (P.e (P.e.symm (y.1.1, y.2))).2 = y.2
    rw [P.e.right_inv (P.mem_target y.1.2 y.2)]
  continuous_toFun := by
    refine ((π.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp ?_)
    exact P.e.continuousOn.comp_continuous continuous_subtype_val fun x ↦ P.mem_source x.2
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact P.e.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun y ↦ P.mem_target y.1.2 y.2

/-- **The empty-divisor chart of a product chart.** Over the connected component `V` of `s` in `U`, the restricted
product chart is a C11 chart of `(X, ∅, ℚ)` with model fibre `Z`, empty model divisor and constant model system `ℚ`;
the flat isomorphism is the identity between two pullbacks of constant systems.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, p. 7 (as cited in C11's `ParabolicChart`);
`LocalProduct.homeomorph`. -/
def toParabolicChart [CompactSpace Z] [T2Space Z] [LocallyPathConnectedSpace Z]
    (P : LocalProduct π s Z) : ParabolicChart π (∅ : Set X) (d1_constLocalSystem _ ℚ) s where
  V := P.V
  mem := mem_connectedComponentIn P.mem
  isConnected := isConnected_connectedComponentIn_iff.mpr P.mem
  Z := Z
  DZ := ∅
  isClosed_DZ := isClosed_empty
  φ := P.homeomorph
  fst_φ _ := rfl
  mem_D_iff _ := Iff.rfl
  𝒱Z := d1_constLocalSystem _ ℚ
  flatIso :=
    { equiv := fun _ ↦ LinearEquiv.refl ℚ ℚ
      flat := fun _ _ ↦ rfl }

end LocalProduct

end EmptyDivisor

end HodgeLean.Foundations.Library.SheafLocalSystem

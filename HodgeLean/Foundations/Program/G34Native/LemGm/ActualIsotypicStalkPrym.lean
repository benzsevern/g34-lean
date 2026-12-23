module

public import HodgeLean.Foundations.Library.SheafLocalSystem.IsotypicPrymStalks
public import HodgeLean.Foundations.Library.SheafLocalSystem.IsotypicStalkAssembly
public import HodgeLean.Foundations.Library.Algebra.AnnihilatorHom
public import HodgeLean.Foundations.Library.LocalSystem.Quotient
public import HodgeLean.Foundations.Program.G34Native.LemGm.StalkSingularNaturalDeck
public import HodgeLean.Foundations.Program.G34Native.LemGm.StalkSingularFlat
public import HodgeLean.Foundations.Program.G34Native.PrymCohomologyKernel
public import HodgeLean.Foundations.Program.G34Native.RationalSigmaGenerator

@[expose] public section

/-!
# the stalkwise σ-identification at the actual family

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 (the stalk of `R¹a_*K` at `b` is `H¹(C_b; K)` compatibly with the
deck action; the σ-multiplicity is taken stalkwise, proof l.472); §4, def:pt l.187-190 and the proof of lem:weiltype
l.202 (`Hom_{K[G]}(V_σ, H) ≅ eH` for the rank-one element `e`). The data are `c := actualStalkSingularNatural`,
`hc := actualStalkSingularNatural_flat`, `p := prymCohomologyMk`, `v₀ := N w₀`; `hbij` from R-a
(`bijective_mk_eval_of_annihilator`) with `K = ker(p_b ∘ c_b)`, whose `hK` is R-e-2 (`prymCohomologyMk_eq_zero_iff`)
moved along the deck form of G3′.

* `actualStalkSingularNatural_smul`: the deck form of G3′ (`ActualStalkSingularNaturalDeck`) extends from group
  elements to the group algebra: `c_b(x • r) = curveH1Action b x (c_b r)`.
* `bijective_prym_eval`: for the generator `N w₀` of a rational σ-module, `t ↦ p_b (c_b (t (N w₀)))` is bijective on
  `Hom_{ℚ[G]}(V, 𝓡_b)`.
* `actualIsotypicStalkPrym_of_deck`: `IsotypicPrymStalks.ActualIsotypicStalkPrym walks V` from the deck form of G3′,
  through A-1 (`IsotypicStalkIdentification.ofComparison`); `actualIsotypicStalkPrym_of_fibreClassDeck` from the named
  statement `ActualFibreClassDeck` (g3prime's reduction `actualStalkSingularNaturalDeck_of_fibreClassDeck`).

Every definition used here is choice-free over the inputs named above (A-1 is a construction from its data).
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem
open HodgeLean.Foundations.Library.HigherDirectImage
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.LemGm

open MarkedCompactTotal (printedCommonWindowFamily)

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "F" => printedCommonWindowFamily actualCover actualMonodromy

set_option quotPrecheck false in
local notation "𝓡" => ((TopCat.Sheaf.pushforward (ModuleCat.{0} (MonoidAlgebra ℚ PrintedReflectionGroup))
  actualBaseProjHom).rightDerived 1).obj (actualDeckStructure ℚ).sheaf

namespace IsotypicStalkPrymAssembly

/-- An additive map from a module over a `ℚ`-algebra `A` to a `ℚ`-vector space is `ℚ`-linear for the `ℚ`-structure
through `ℚ → A` (generic form of `actualStalkSingularNatural_algebraMap_smul`).
Source: Mathlib `map_rat_smul`, `Module.compHom`. -/
theorem addMonoidHom_algebraMap_smul {A M N : Type*} [Ring A] [Algebra ℚ A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module ℚ N] (c : M →+ N) (q : ℚ) (r : M) :
    c (algebraMap ℚ A q • r) = q • c r := by
  let _ : Module ℚ M := Module.compHom M (algebraMap ℚ A)
  exact map_rat_smul c q r

/-- An additive map from a `k[G]`-module to a `k`-vector space that intertwines `k` and each `g ∈ G` (acting on the
target through `ρ`) intertwines every `x ∈ k[G]` with `lift ρ x` (generic form of
`actualStalkSingularNatural_smul`).
Source: Mathlib `MonoidAlgebra.induction_on`, `MonoidAlgebra.lift_of`, `AlgHom.commutes`. -/
theorem addMonoidHom_monoidAlgebra_smul {k G M N : Type*} [Field k] [Monoid G] [AddCommGroup M]
    [Module (MonoidAlgebra k G) M] [AddCommGroup N] [Module k N] (c : M →+ N) (ρ : G →* Module.End k N)
    (hk : ∀ (q : k) (r : M), c (algebraMap k (MonoidAlgebra k G) q • r) = q • c r)
    (hG : ∀ (g : G) (r : M), c (MonoidAlgebra.of k G g • r) = ρ g (c r))
    (x : MonoidAlgebra k G) (r : M) :
    c (x • r) = MonoidAlgebra.lift k (Module.End k N) G ρ x (c r) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.lift_of]
    exact hG g r
  | add x y hx hy =>
    rw [add_smul, map_add, hx, hy, map_add, LinearMap.add_apply]
  | smul q x hx =>
    rw [Algebra.smul_def, mul_smul, hk, hx, map_mul, AlgHom.commutes, mul_apply_eq_comp,
      Module.algebraMap_end_apply]

/-- The transport of a quotient by the kernels of `dualRestrictionComp` commutes with the projection (generic form of
`prymCohomologyMk_transport`).
Source: `d1_LocalSystem.quotient_transport_mk`; `dualRestrictionQuotient`, `dualRestrictionQuotientMk` (definitions). -/
theorem dualRestrictionQuotientMk_transport {B : Type*} [TopologicalSpace B] (L H : b2_LatticeLocalSystem B)
    (e : ∀ b, H.fiber b →+ L.fiber b)
    (he : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : H.fiber b),
      e b' (H.transport γ x) = L.transport γ (e b x))
    (M : d1_LocalSystem B) (μ : ∀ b, M.fiber b ≃ₗ[ℚ] b2b_dual (L.fiber b))
    (hμ : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : M.fiber b),
      μ b' (M.transport γ x) = (b2b_dualLocalSystem L).transport γ (μ b x))
    {y z : B} (γ : Path.Homotopic.Quotient y z) (v : M.fiber y) :
    dualRestrictionQuotientMk L H e he M μ hμ z (M.transport γ v) =
      (dualRestrictionQuotient L H e he M μ hμ).transport γ (dualRestrictionQuotientMk L H e he M μ hμ y v) :=
  (d1_LocalSystem.quotient_transport_mk M (fun b => LinearMap.ker (dualRestrictionComp L H e M μ b))
    (fun γ x => dualRestrictionComp_ker_transport L H e he M μ hμ γ x) γ v).symm

/-- R-a read through a surjective additive map: if `φ : M →+ Q` is onto with kernel `{m | n • m = 0}`, then
`f ↦ φ (f (n • w₀))` is a bijection `Hom_A(V, M) → Q` (generic form of `bijective_prym_eval`).
Source: `AnnihilatorHom.bijective_mk_eval_of_annihilator` (R-a); Mathlib `QuotientAddGroup.kerLift_injective`,
`QuotientAddGroup.kerLift_mk`. -/
theorem bijective_eval_of_surjective {A : Type} [Ring A] [Algebra ℚ A] {V Q : Type} [AddCommGroup V] [Module A V]
    (X : ModuleCat.{0} A) [AddCommGroup Q] (φ : X →+ Q) (hφ : Function.Surjective φ) (n : A) (d : ℚ) (hd : d ≠ 0)
    (hn : n * n = algebraMap ℚ A d * n) (hK : ∀ m, φ m = 0 ↔ n • m = 0) (w₀ : V)
    (hgen : Submodule.span A {n • w₀} = ⊤) (hann : ∀ a : A, a • n • w₀ = 0 → a * n = 0) :
    Function.Bijective (fun t : ModuleCat.of A V ⟶ X ↦ φ (t.hom (n • w₀))) := by
  have hR := HodgeLean.Foundations.Library.AnnihilatorHom.bijective_mk_eval_of_annihilator (V := V) φ.ker n d hd hn
    (fun m ↦ AddMonoidHom.mem_ker.trans (hK m)) w₀ hgen hann
  have hl : Function.Bijective (QuotientAddGroup.kerLift φ) := by
    refine ⟨QuotientAddGroup.kerLift_injective φ, fun y ↦ ?_⟩
    obtain ⟨m, rfl⟩ := hφ y
    exact ⟨QuotientAddGroup.mk m, QuotientAddGroup.kerLift_mk φ m⟩
  have hhom : Function.Bijective (fun t : ModuleCat.of A V ⟶ X ↦ t.hom) :=
    ⟨fun t t' h ↦ ModuleCat.hom_ext h, fun f ↦ ⟨ModuleCat.ofHom f, rfl⟩⟩
  have hfun : (fun t : ModuleCat.of A V ⟶ X ↦ φ (t.hom (n • w₀))) =
      QuotientAddGroup.kerLift φ ∘ (fun f : V →ₗ[A] X ↦ (QuotientAddGroup.mk (f (n • w₀)) : X ⧸ φ.ker)) ∘
        (fun t : ModuleCat.of A V ⟶ X ↦ t.hom) :=
    funext fun t ↦ (QuotientAddGroup.kerLift_mk φ _).symm
  rw [hfun]
  exact hl.comp (hR.comp hhom)

set_option maxRecDepth 8000 in
/-- G3′ is `ℚ`-linear for the `ℚ`-structure of the stalk through `ℚ → ℚ[G]` (an additive map between `ℚ`-vector
spaces).
Source: `addMonoidHom_algebraMap_smul`. -/
theorem actualStalkSingularNatural_algebraMap_smul (b : boundary_punctured 17) (q : ℚ)
    (r : ToType ((𝓡).presheaf.stalk b)) :
    actualStalkSingularNatural b (algebraMap ℚ (MonoidAlgebra ℚ PrintedReflectionGroup) q • r) =
      q • actualStalkSingularNatural b r :=
  addMonoidHom_algebraMap_smul (actualStalkSingularNatural b).toAddMonoidHom q r

set_option maxRecDepth 8000 in
/-- **The deck form of G3′ on the group algebra.** If G3′ intertwines each `g ∈ G` with the singular pullback along
`g⁻¹` (`ActualStalkSingularNaturalDeck`), then it intertwines every `x ∈ ℚ[G]` acting on the stalk `𝓡_b` with
`curveH1Action b x` (unit R-e-1).
Source: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 (`G` acts on `H¹(C_b; K)` through the deck maps; checked against
source); `addMonoidHom_monoidAlgebra_smul`; `PrymCohomologyKernel.curveH1Action_eq_lift`. -/
theorem actualStalkSingularNatural_smul (H : ActualStalkSingularNaturalDeck) (b : boundary_punctured 17)
    (x : MonoidAlgebra ℚ PrintedReflectionGroup) (r : ToType ((𝓡).presheaf.stalk b)) :
    actualStalkSingularNatural b (x • r) =
      PrymCohomologyKernel.curveH1Action b x (actualStalkSingularNatural b r) :=
  (addMonoidHom_monoidAlgebra_smul (actualStalkSingularNatural b).toAddMonoidHom (PrymCohomologyKernel.curveH1Rep b)
    (fun q r ↦ actualStalkSingularNatural_algebraMap_smul b q r) (fun g r ↦ H b g r) x r).trans
    (congrArg (fun f ↦ f (actualStalkSingularNatural b r)) (PrymCohomologyKernel.curveH1Action_eq_lift b x).symm)

/-- The projection onto the Prym quotient is onto (a quotient map; the library copy of the check
`prymCohomologyMk_surjective`).
Source: `d1_LocalSystem.quotientMk_surjective`; `dualRestrictionComp_ker_transport`. -/
theorem prymCohomologyMk_surjective (walks : HasWalks (compactDeck (F))) (b : boundary_punctured 17) :
    Function.Surjective (PrymCohomology.prymCohomologyMk actualCover actualMonodromy walks b) := by
  unfold PrymCohomology.prymCohomologyMk dualRestrictionQuotientMk
  apply d1_LocalSystem.quotientMk_surjective
  exact fun γ x hx ↦ dualRestrictionComp_ker_transport
    (MarkedPrintedBaseComparison.fullBasePeriods actualCover actualMonodromy walks)
    (MarkedFullBasePrymTransport.periods actualCover actualMonodromy walks)
    (MarkedFullBasePrymDualRestriction.prymInclusion actualCover actualMonodromy walks)
    (fun γ y ↦ (MarkedFullBasePrymDualRestriction.prymInclusion_joint actualCover actualMonodromy walks).1 γ y)
    (PrymCohomology.geoCohomology actualCover actualMonodromy walks)
    (PrymCohomology.geoDualMark actualCover actualMonodromy walks)
    (fun γ α ↦ PrymCohomology.geoDualMark_transport actualCover actualMonodromy walks γ α) γ x hx

/-- The projection onto the Prym quotient commutes with transport (the quotient local system).
Source: `dualRestrictionQuotientMk_transport`. -/
theorem prymCohomologyMk_transport (walks : HasWalks (compactDeck (F))) {y z : boundary_punctured 17}
    (γ : Path.Homotopic.Quotient y z) (v : (PrymCohomology.geoCohomology actualCover actualMonodromy walks).fiber y) :
    PrymCohomology.prymCohomologyMk actualCover actualMonodromy walks z
        ((PrymCohomology.geoCohomology actualCover actualMonodromy walks).transport γ v) =
      (PrymCohomology.prymCohomology actualCover actualMonodromy walks).transport γ
        (PrymCohomology.prymCohomologyMk actualCover actualMonodromy walks y v) :=
  dualRestrictionQuotientMk_transport
    (MarkedPrintedBaseComparison.fullBasePeriods actualCover actualMonodromy walks)
    (MarkedFullBasePrymTransport.periods actualCover actualMonodromy walks)
    (MarkedFullBasePrymDualRestriction.prymInclusion actualCover actualMonodromy walks)
    (fun γ y ↦ (MarkedFullBasePrymDualRestriction.prymInclusion_joint actualCover actualMonodromy walks).1 γ y)
    (PrymCohomology.geoCohomology actualCover actualMonodromy walks)
    (PrymCohomology.geoDualMark actualCover actualMonodromy walks)
    (fun γ α ↦ PrymCohomology.geoDualMark_transport actualCover actualMonodromy walks γ α) γ v

set_option maxRecDepth 8000 in
/-- G3′ followed by the Prym quotient map at `b`, as one additive map.
Source: `actualStalkSingularNatural`, `PrymCohomology.prymCohomologyMk`. -/
def stalkPrymMap (walks : HasWalks (compactDeck (F))) (b : boundary_punctured 17) :
    ToType ((𝓡).presheaf.stalk b) →+ (PrymCohomology.prymCohomology actualCover actualMonodromy walks).fiber b :=
  (PrymCohomology.prymCohomologyMk actualCover actualMonodromy walks b).toAddMonoidHom.comp
    (actualStalkSingularNatural b).toAddMonoidHom

set_option maxRecDepth 8000 in
/-- `stalkPrymMap` evaluated.
Source: `stalkPrymMap` (definition). -/
theorem stalkPrymMap_apply (walks : HasWalks (compactDeck (F))) (b : boundary_punctured 17)
    (m : ToType ((𝓡).presheaf.stalk b)) :
    stalkPrymMap walks b m =
      PrymCohomology.prymCohomologyMk actualCover actualMonodromy walks b (actualStalkSingularNatural b m) :=
  rfl

set_option maxRecDepth 8000 in
/-- `stalkPrymMap` is onto.
Source: `prymCohomologyMk_surjective`; G3′ is an isomorphism. -/
theorem stalkPrymMap_surjective (walks : HasWalks (compactDeck (F))) (b : boundary_punctured 17) :
    Function.Surjective (stalkPrymMap walks b) := fun y ↦
  (prymCohomologyMk_surjective walks b y).elim fun α hα ↦
    ((actualStalkSingularNatural b).surjective α).elim fun m hm ↦
      ⟨m, (stalkPrymMap_apply walks b m).trans
        ((congrArg (PrymCohomology.prymCohomologyMk actualCover actualMonodromy walks b) hm).trans hα)⟩

set_option maxRecDepth 8000 in
/-- The kernel of `stalkPrymMap` is the kernel of `N` on the stalk, given the deck form of G3′.
Source: `PrymCohomologyKernel.prymCohomologyMk_eq_zero_iff` (R-e-2), `actualStalkSingularNatural_smul`. -/
theorem stalkPrymMap_eq_zero_iff (H : ActualStalkSingularNaturalDeck) (walks : HasWalks (compactDeck (F)))
    (b : boundary_punctured 17) (m : ToType ((𝓡).presheaf.stalk b)) :
    stalkPrymMap walks b m = 0 ↔ printedPrimitiveElement • m = 0 :=
  (Iff.of_eq (congrArg (· = 0) (stalkPrymMap_apply walks b m))).trans <|
  (PrymCohomologyKernel.prymCohomologyMk_eq_zero_iff walks b (actualStalkSingularNatural b m)).trans
    ((Iff.of_eq (congrArg (· = 0) (actualStalkSingularNatural_smul H b printedPrimitiveElement m).symm)).trans
      (actualStalkSingularNatural b).map_eq_zero_iff)

set_option maxRecDepth 8000 in
/-- **The evaluation at `N w₀` is bijective on the σ-multiplicities of the stalk.** For `w₀` with `N w₀` generating `V`
and annihilator the left annihilator of `N` (R-d), `t ↦ p_b (c_b (t (N w₀)))` is a bijection
`Hom_{ℚ[G]}(V, 𝓡_b) → prymCohomology_b`, given the deck form of G3′.
Source: weil-qsqrt3-v1.5.tex §4, def:pt l.187-190 and proof of lem:weiltype l.202 (`Hom_{K[G]}(V_σ, H) ≅ eH`; checked
against source); `bijective_eval_of_surjective` (R-a), `stalkPrymMap_eq_zero_iff` (R-e-2),
`printedPrimitiveElement_mul_self` (R-c). -/
theorem bijective_prym_eval (H : ActualStalkSingularNaturalDeck) (walks : HasWalks (compactDeck (F)))
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V] (w₀ : V)
    (hgen : Submodule.span (MonoidAlgebra ℚ PrintedReflectionGroup) {printedPrimitiveElement • w₀} = ⊤)
    (hann : ∀ a : MonoidAlgebra ℚ PrintedReflectionGroup,
      a • printedPrimitiveElement • w₀ = 0 → a * printedPrimitiveElement = 0)
    (b : boundary_punctured 17) :
    Function.Bijective
      (fun t : ModuleCat.of (MonoidAlgebra ℚ PrintedReflectionGroup) V ⟶ (𝓡).presheaf.stalk b ↦
        PrymCohomology.prymCohomologyMk actualCover actualMonodromy walks b
          (actualStalkSingularNatural b (t.hom (printedPrimitiveElement • w₀)))) :=
  bijective_eval_of_surjective ((𝓡).presheaf.stalk b) (stalkPrymMap walks b) (stalkPrymMap_surjective walks b)
    printedPrimitiveElement (printedPrimitiveDenominator : ℚ)
    (Nat.cast_ne_zero.mpr printedPrimitiveDenominator_ne_zero) printedPrimitiveElement_mul_self
    (stalkPrymMap_eq_zero_iff H walks b) w₀ hgen hann

set_option maxRecDepth 8000 in
/-- **Unit A-2 from the deck form of G3′.** If G3′ intertwines the deck action on the stalks of
`𝓡 = R¹π̄_*(p_*ℚ)` with the singular pullback along the inverse deck maps (`ActualStalkSingularNaturalDeck`), then
every rational σ-module `V` has the stalkwise σ-identification `ActualIsotypicStalkPrym walks V`: A-1 at `c = G3′`,
`hc = G4b′`, `p = prymCohomologyMk` and `v₀ = N w₀`.
Source: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 (σ-multiplicity taken stalkwise, proof l.472; checked against
source) and §4, proof of lem:weiltype l.202 (checked against source);
`IsotypicStalkIdentification.ofComparison` (A-1), `actualStalkSingularNatural_flat` (G4b′),
`rationalSigmaModule_primitiveGenerator` (R-d), `bijective_prym_eval`. -/
theorem actualIsotypicStalkPrym_of_deck (H : ActualStalkSingularNaturalDeck) (walks : HasWalks (compactDeck (F)))
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V] (hV : RationalSigmaModule V) :
    IsotypicPrymStalks.ActualIsotypicStalkPrym walks V := by
  obtain ⟨w₀, hgen, hann⟩ := rationalSigmaModule_primitiveGenerator V hV
  exact ⟨IsotypicStalkIdentification.ofComparison (MonoidAlgebra ℚ PrintedReflectionGroup) V (𝓡)
    (PrymCohomology.geoCohomology actualCover actualMonodromy walks)
    (PrymCohomology.prymCohomology actualCover actualMonodromy walks)
    (fun b ↦ (actualStalkSingularNatural b).toAddMonoidHom)
    (fun U s ↦ actualStalkSingularNatural_flat walks U s)
    (fun b ↦ PrymCohomology.prymCohomologyMk actualCover actualMonodromy walks b)
    (fun γ v ↦ prymCohomologyMk_transport walks γ v)
    (printedPrimitiveElement • w₀) (bijective_prym_eval H walks V w₀ hgen hann)⟩

set_option maxRecDepth 8000 in
/-- **Unit A-2 from the named statement `ActualFibreClassDeck`**: through
`actualStalkSingularNaturalDeck_of_fibreClassDeck`.
Source: `actualStalkSingularNaturalDeck_of_fibreClassDeck`, `actualIsotypicStalkPrym_of_deck`. -/
theorem actualIsotypicStalkPrym_of_fibreClassDeck (H : ActualFibreClassDeck) (walks : HasWalks (compactDeck (F)))
    (V : Type) [AddCommGroup V] [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V] (hV : RationalSigmaModule V) :
    IsotypicPrymStalks.ActualIsotypicStalkPrym walks V :=
  actualIsotypicStalkPrym_of_deck (actualStalkSingularNaturalDeck_of_fibreClassDeck H) walks V hV

set_option maxRecDepth 8000 in
/-- **C17's conclusion from the named statement `ActualFibreClassDeck`**: the conclusion of
`IsotypicPrymProofs.isotypicR1_fibreIdentification_aux` (a fibre identification of every `ℚ`-form `𝓐` of the
σ-multiplicity of `𝓡` with `prymCohomology`), through `isotypicR1_fibreIdentification_of_stalks`.
Source: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 (checked against source);
`IsotypicPrymStalks.isotypicR1_fibreIdentification_of_stalks`, `actualIsotypicStalkPrym_of_fibreClassDeck`. -/
theorem isotypicR1_fibreIdentification_of_fibreClassDeck (H : ActualFibreClassDeck)
    (walks : HasWalks (compactDeck (F))) (V : Type) [AddCommGroup V]
    [Module (MonoidAlgebra ℚ PrintedReflectionGroup) V] (hV : RationalSigmaModule V)
    (𝓐 : SheafModuleStructure ℚ
      ((isotypicHomSheaf (MonoidAlgebra ℚ PrintedReflectionGroup) V
        (TopCat.of (boundary_punctured 17))).obj (𝓡))) :
    Nonempty (FibreIdentification 𝓐.sheaf
      (PrymCohomology.prymCohomology actualCover actualMonodromy walks)) :=
  IsotypicPrymStalks.isotypicR1_fibreIdentification_of_stalks walks V hV 𝓐
    (actualIsotypicStalkPrym_of_fibreClassDeck H walks V hV)

end IsotypicStalkPrymAssembly

end HodgeLean.Foundations.Program.G34Native.LemGm

#print axioms HodgeLean.Foundations.Program.G34Native.LemGm.IsotypicStalkPrymAssembly.actualStalkSingularNatural_smul
#print axioms HodgeLean.Foundations.Program.G34Native.LemGm.IsotypicStalkPrymAssembly.bijective_prym_eval
#print axioms HodgeLean.Foundations.Program.G34Native.LemGm.IsotypicStalkPrymAssembly.actualIsotypicStalkPrym_of_deck

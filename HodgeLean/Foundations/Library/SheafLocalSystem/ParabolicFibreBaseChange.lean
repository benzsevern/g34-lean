module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ParabolicFiberRestriction
public import Mathlib.Topology.Subpath

@[expose] public section

/-!
# The fibre identification of `R¹π_*(j_*𝒱)` through a chart, and its local constancy (C12 foundation 1)

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.473 (the monodromy of `R¹π̄_*(j_*L′)` is cited from DW1, Lemma 2.2).
The paper cites; source: Dettweiler–Wewers, arXiv:math/0310139v2, §2.1, proof of Lemma 2.2, p. 7 (the pair
`(φ_t, ψ_t)` induces a continuous family `λ_t : W → 𝒲_t`, and the monodromy is `λ_1` "by definition of `η`"; checked
against source and its proof); proper base change, The Stacks Project
(2026 online edition), Tag 09V5 (checked against source in F1's port, `ProperBaseChangeAbelian.lean`).

Foundation 1 of the proof of C12. DW1 reads the fibre `𝒲_t` of
`R¹π_*(j_*𝒱)` as `H¹_par(U_t, 𝒱|U_t)` and takes the compatibility of these identifications with the local system
structure as the definition of `η`. Here the local system is `d1_LocalSystem.ofLocallyConstant H.sheaf _` of a
rational form `H` (C2, C11), and the compatibility is a statement:

* `ParabolicChart.recenter`: a chart at `s` is a chart at every point of its neighbourhood `V`;
* `ParabolicFibreBaseChange.fiberEquiv P H x C`: the identification of the fibre at `x` with `H¹(Z, j_*𝒱_Z)` of the
  model fibre of a chart `C` centred at `x` (the stalk of `H` is the stalk of `R¹π_*(j_*𝒱)`, which is `H¹` of
  `π⁻¹(x)` by F1's proper base change at `x`, which is `H¹(Z, j_*𝒱_Z)` through the chart by C11), a definition (C11's
  `locallyConstantHigherDirectImage_fiber_aux` only asserts that such an identification exists);
* `ParabolicFibreBaseChange.chartFiberEquiv P H a x hx`: the same through the chart at `a` re-centred at `x ∈ V_a`,
  with a target `H¹(Z_a, j_*𝒱_{Z_a})` that does not move with `x`;
* `ParabolicFibreBaseChange.LocallyConstantOnCharts P H`: foundation 1 in local form, the statement that along every
  section of `H` over an open `U ⊆ V_a` the identified germs `x ↦ chartFiberEquiv P H a x _ σ_x` are locally constant.
  Its proof needs proper base change in functorial form (the stalk isomorphism of F1's port compared with the
  classes pulled back from the model fibre through the chart), which neither the port nor Mathlib provides;
* `ParabolicFibreBaseChange.chartFiberEquiv_transport`: given `LocallyConstantOnCharts P H`, transport in the local
  system along a path inside `V_a` is the identity of `H¹(Z_a, j_*𝒱_{Z_a})` under `chartFiberEquiv` (DW1's "by
  definition of `η`" along such paths), from the generic `transport_eq_of_locallyConstant`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem.FlatSectionPaths

namespace HodgeLean.Foundations.Library.SheafLocalSystem

namespace ParabolicChart

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {π : C(X, S)} {D : Set X}
  {𝒱 : d1_LocalSystem ↥(Dᶜ : Set X)} {s : S}

/-- The chart `C` at `s`, re-centred at a point `s'` of its neighbourhood `V`: the same neighbourhood,
trivialization, model fibre, model local system and flat isomorphism.
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, p. 7 (locally on `S` the configuration is
topologically trivial; a trivialization over `V` serves every point of `V`; checked against source). -/
def recenter (C : ParabolicChart π D 𝒱 s) (s' : S) (h : s' ∈ C.V) : ParabolicChart π D 𝒱 s' :=
  { C with mem := h }

/-- Re-centring keeps the model fibre and the model divisor.
Source: definition of `recenter`. -/
theorem recenter_DZ (C : ParabolicChart π D 𝒱 s) (s' : S) (h : s' ∈ C.V) : (C.recenter s' h).DZ = C.DZ :=
  rfl

end ParabolicChart

namespace ParabolicFibreBaseChange

/-- **The fibre identification at `x` through a chart centred at `x`.** For a rational form `H` of
`R¹π_*(j_*𝒱)`, the fibre at `x` of its local system is `H¹(Z, j_*𝒱_Z)` of the model fibre of `C`: the stalk of `H`
is the stalk of `R¹π_*(j_*𝒱)` (`H.iso`), which is `H¹(π⁻¹(x), j_*𝒱)` by proper base change at `x`, which is
`H¹(Z, j_*𝒱_Z)` through the chart (`ParabolicChart.fiberRestrictionSheafHEquiv`).
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, after Definition 2.1, p. 7 (`𝒲` is a local system
with fibre `H¹_par(U_0, 𝒱_0)`; checked against source); The Stacks Project (2026 online edition), Tag 09V5 (F1's
`ProperBaseChange.higherDirectImageStalkIsoSheafH`; checked against source in F1's port);
`ParabolicLocalSystemProofs.locallyConstantHigherDirectImage_fiber_aux` (the same composite, as an existence
statement). -/
def fiberEquiv {S : Type} [TopologicalSpace S] [LocallyPathConnectedSpace S] (P : ParabolicFamily S)
    (H : LocallyConstantHigherDirectImage P 1) (x : S) (C : ParabolicChart P.π P.D P.𝒱 x) :
    (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x ≃+
      Sheaf.H.{0} (complementPushforward C.DZ C.𝒱Z) 1 :=
  let e₁ := (Stacks.Topology.sheafStalkFunctor (Y := TopCat.of S) x).mapIso H.iso
  let e₂ := ProperBaseChange.higherDirectImageStalkIsoSheafH (f := TopCat.ofHom P.π) P.isProperMap
    P.isSeparatedMap x 1 (complementPushforward P.D P.𝒱)
  (ParabolicLocalSystemProofs.stalk_forget₂_addEquiv H.sheaf x).trans
    ((e₁ ≪≫ e₂).addCommGroupIsoToAddEquiv.trans (C.fiberRestrictionSheafHEquiv 1))

/-- The fibre identification at a point `x` of the neighbourhood `V_a` of the chart at `a`, through that chart
re-centred at `x`; its target `H¹(Z_a, j_*𝒱_{Z_a})` is the same for every `x ∈ V_a`.
Source: `fiberEquiv`, `ParabolicChart.recenter`. -/
def chartFiberEquiv {S : Type} [TopologicalSpace S] [LocallyPathConnectedSpace S] (P : ParabolicFamily S)
    (H : LocallyConstantHigherDirectImage P 1) (a x : S) (hx : x ∈ (P.chart a).V) :
    (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x ≃+
      Sheaf.H.{0} (complementPushforward (P.chart a).DZ (P.chart a).𝒱Z) 1 :=
  fiberEquiv P H x ((P.chart a).recenter x hx)

/-- **C12 foundation 1, local form (statement).** Over the neighbourhood `V_a` of the chart at `a`, the fibre
identifications through the re-centred charts are locally constant along every section of the rational form: for an
open `U ⊆ V_a` and `σ ∈ H(U)`, the map `x ↦ chartFiberEquiv P H a x _ σ_x` from `U` to `H¹(Z_a, j_*𝒱_{Z_a})` is
locally constant. With `ofLocallyConstant_transport_germ` this is DW1's "by definition of `η`" along paths inside
`V_a`: transport in the local system is the identity of `H¹(Z_a, j_*𝒱_{Z_a})` there. Its proof is blocked on proper
base change in functorial form (see the module docstring).
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, proof of Lemma 2.2, p. 7 (`λ_t : W → 𝒲_t` is a
continuous family and `[δ]^{η(β)} = λ_1([δ])`; checked against source); The Stacks Project (2026 online edition),
Tag 09V5 (proper base change; checked against source in F1's port).
PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.473. -/
def LocallyConstantOnCharts {S : Type} [TopologicalSpace S] [LocallyPathConnectedSpace S]
    (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) : Prop :=
  ∀ (a : S) (U : Opens S) (hU : (U : Set S) ⊆ ((P.chart a).V : Set S))
    (σ : ToType (H.sheaf.presheaf.obj (op U))),
    IsLocallyConstant fun x : U ↦ chartFiberEquiv P H a x (hU x.2) (H.sheaf.presheaf.germ U x x.2 σ)

/-- Transport along a path that stays at a point does not change a family indexed by the points.
Source: `FlatSectionPaths.constPath`; `d1_LocalSystem.d1per_transport_refl`. -/
theorem const_step {B G : Type} [TopologicalSpace B] (L : d1_LocalSystem B) (V : Set B)
    (e : ∀ x : B, x ∈ V → L.fiber x → G) {a b : B} (h : a = b) (ha : a ∈ V) (hb : b ∈ V) (w : L.fiber a) :
    e b hb (L.transport (Path.Homotopic.Quotient.mk (constPath h)) w) = e a ha w := by
  subst h
  have hc : constPath (rfl : a = a) = Path.refl a := Path.ext (funext fun τ ↦ by simp)
  rw [hc, L.d1per_transport_refl]

/-- **Transport is read off locally constant identifications.** Let `F` be a locally constant sheaf of `ℚ`-modules
on `B`, `V ⊆ B` open and `e_x : F_x → G` (`x ∈ V`) maps to a fixed set such that along every section `σ` of `F` over
an open `U ⊆ V` the map `x ↦ e_x(σ_x)` is locally constant. Then `e_y (T_δ v) = e_x v` for every path `δ` from `x`
to `y` inside `V`: along `t ↦ δ.subpath 0 t` the values are locally constant in `t` (near `t₀` the transported
vector is the germ of one section, by `ofLocallyConstant_transport_germ`), hence constant on `[0, 1]`. Source:
Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (locally constant sheaves and transport
along paths; citation not checked against the text); `d1_LocalSystem.ofLocallyConstant_transport_germ`; Mathlib
`Path.Homotopic.mk_subpath_trans_mk_subpath`, `IsLocallyConstant.apply_eq_of_preconnectedSpace`. -/
theorem transport_eq_of_locallyConstant {B G : Type} [TopologicalSpace B]
    (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B)) (hF : d1_LocalSystem.IsLocallyConstantSheaf F)
    (V : Opens B) (e : ∀ x : B, x ∈ V → (d1_LocalSystem.ofLocallyConstant F hF).fiber x → G)
    (he : ∀ (U : Opens B) (hU : (U : Set B) ⊆ (V : Set B)) (σ : ToType (F.presheaf.obj (op U))),
      IsLocallyConstant fun x : U ↦ e x (hU x.2) (F.presheaf.germ U x x.2 σ))
    {x y : B} (δ : Path x y) (hδ : ∀ t, δ t ∈ V) (hx : x ∈ V) (hy : y ∈ V)
    (v : (d1_LocalSystem.ofLocallyConstant F hF).fiber x) :
    e y hy ((d1_LocalSystem.ofLocallyConstant F hF).transport (Path.Homotopic.Quotient.mk δ) v) =
      e x hx v := by
  have key : ∀ (w : (d1_LocalSystem.ofLocallyConstant F hF).fiber (δ 0)) (t : unitInterval),
      e (δ t) (hδ t) ((d1_LocalSystem.ofLocallyConstant F hF).transport
        (Path.Homotopic.Quotient.mk (δ.subpath 0 t)) w) = e (δ 0) (hδ 0) w := by
    intro w
    let g : unitInterval → G := fun t ↦ e (δ t) (hδ t)
      ((d1_LocalSystem.ofLocallyConstant F hF).transport (Path.Homotopic.Quotient.mk (δ.subpath 0 t)) w)
    have hg : IsLocallyConstant g := by
      refine (IsLocallyConstant.iff_eventually_eq g).2 fun t₀ ↦ ?_
      obtain ⟨U, hU0, hUbij⟩ := hF.germ_bijective (δ t₀)
      obtain ⟨σ, hσ⟩ := (hUbij (δ t₀) hU0).2
        ((d1_LocalSystem.ofLocallyConstant F hF).transport (Path.Homotopic.Quotient.mk (δ.subpath 0 t₀)) w)
      let U' : Opens B := U ⊓ V
      have hU'V : (U' : Set B) ⊆ (V : Set B) := fun _ hz ↦ hz.2
      let σ' : ToType (F.presheaf.obj (op U')) := F.presheaf.map (homOfLE inf_le_left : U' ⟶ U).op σ
      let h : U' → G := fun z ↦ e z (hU'V z.2) (F.presheaf.germ U' z z.2 σ')
      have hh : IsLocallyConstant h := he U' hU'V σ'
      have ht₀ : δ t₀ ∈ U' := ⟨hU0, hδ t₀⟩
      have hW : IsOpen ((Subtype.val : U' → B) '' (h ⁻¹' {h ⟨δ t₀, ht₀⟩})) :=
        U'.isOpen.isOpenMap_subtype_val _ (hh.isOpen_fiber _)
      have hmem : (δ : unitInterval → B) ⁻¹' ((Subtype.val : U' → B) '' (h ⁻¹' {h ⟨δ t₀, ht₀⟩})) ∈
          nhds t₀ :=
        δ.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds ⟨⟨δ t₀, ht₀⟩, rfl, rfl⟩)
      obtain ⟨b, c, hbc, hnhds, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hmem
      have hU' : ∀ s, s ∈ Set.Icc b c → δ s ∈ U' := fun s hs ↦ by
        obtain ⟨z, -, hz⟩ := hsub hs
        rw [← hz]
        exact z.2
      have hval : ∀ s (hs : s ∈ Set.Icc b c), g s = h ⟨δ s, hU' s hs⟩ := fun s hs ↦ by
        have hpath : ∀ τ, δ.subpath t₀ s τ ∈ U := fun τ ↦ by
          have hτ : Set.Icc.convexComb t₀ s τ ∈ Set.uIcc t₀ s := by
            rw [← Path.range_subpathAux]
            exact Set.mem_range_self τ
          exact (hU' _ (Set.uIcc_subset_Icc hbc hs hτ)).1
        have htr : (d1_LocalSystem.ofLocallyConstant F hF).transport
            (Path.Homotopic.Quotient.mk (δ.subpath 0 s)) w = F.presheaf.germ U (δ s) (hU' s hs).1 σ := by
          rw [← Path.Homotopic.mk_subpath_trans_mk_subpath δ 0 t₀ s, ← Path.Homotopic.Quotient.mk_trans,
            ← transport_trans_mk (d1_LocalSystem.ofLocallyConstant F hF), ← hσ]
          exact d1_LocalSystem.ofLocallyConstant_transport_germ F hF σ (δ.subpath t₀ s) hpath hU0
            (hU' s hs).1
        show e (δ s) (hδ s) ((d1_LocalSystem.ofLocallyConstant F hF).transport
            (Path.Homotopic.Quotient.mk (δ.subpath 0 s)) w) =
          e (δ s) (hU'V (hU' s hs)) (F.presheaf.germ U' (δ s) (hU' s hs) σ')
        rw [htr, TopCat.Presheaf.germ_res_apply]
      filter_upwards [hnhds] with t ht
      obtain ⟨z, hz1, hz⟩ := hsub ht
      have hzt : (⟨δ t, hU' t ht⟩ : U') = z := Subtype.ext hz.symm
      rw [hval t ht, hval t₀ hbc, hzt]
      exact hz1
    have h0 : g 0 = e (δ 0) (hδ 0) w := by
      show e (δ 0) (hδ 0) ((d1_LocalSystem.ofLocallyConstant F hF).transport
        (Path.Homotopic.Quotient.mk (δ.subpath 0 0)) w) = _
      rw [Path.subpath_self, (d1_LocalSystem.ofLocallyConstant F hF).d1per_transport_refl]
    intro t
    exact (hg.apply_eq_of_preconnectedSpace t 0).trans h0
  have hsq := mk_constPath_trans δ.source δ.target δ (δ.subpath 0 1) fun τ ↦ by
    rw [Path.subpath_zero_one]
    rfl
  obtain ⟨w, rfl⟩ := ((d1_LocalSystem.ofLocallyConstant F hF).transport
    (Path.Homotopic.Quotient.mk (constPath δ.source))).surjective v
  rw [transport_trans_mk (d1_LocalSystem.ofLocallyConstant F hF), hsq,
    ← transport_trans_mk (d1_LocalSystem.ofLocallyConstant F hF),
    const_step (d1_LocalSystem.ofLocallyConstant F hF) V e δ.target (hδ 1) hy,
    const_step (d1_LocalSystem.ofLocallyConstant F hF) V e δ.source (hδ 0) hx]
  exact key w 1

/-- **Transport inside a chart neighbourhood, given foundation 1.** If `LocallyConstantOnCharts P H` holds, then
transport in the local system of `H` along a path inside the neighbourhood `V_a` of the chart at `a` is the identity
of `H¹(Z_a, j_*𝒱_{Z_a})` under `chartFiberEquiv` (DW1's "by definition of `η`" along paths inside `V_a`).
Source: Dettweiler–Wewers (2004), arXiv:math/0310139v2, §2.1, proof of Lemma 2.2, p. 7 (`λ_t` is a continuous
family; checked against source); `transport_eq_of_locallyConstant`.
PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.473. -/
theorem chartFiberEquiv_transport {S : Type} [TopologicalSpace S] [LocallyPathConnectedSpace S]
    (P : ParabolicFamily S) (H : LocallyConstantHigherDirectImage P 1) (hF1 : LocallyConstantOnCharts P H)
    (a : S) {x y : S} (δ : Path x y) (hδ : ∀ t, δ t ∈ (P.chart a).V) (hx : x ∈ (P.chart a).V)
    (hy : y ∈ (P.chart a).V) (v : (d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).fiber x) :
    chartFiberEquiv P H a y hy
        ((d1_LocalSystem.ofLocallyConstant H.sheaf H.isLocallyConstant).transport
          (Path.Homotopic.Quotient.mk δ) v) =
      chartFiberEquiv P H a x hx v :=
  transport_eq_of_locallyConstant H.sheaf H.isLocallyConstant (P.chart a).V
    (fun z hz u ↦ chartFiberEquiv P H a z hz u) (hF1 a) δ hδ hx hy v

end ParabolicFibreBaseChange

end HodgeLean.Foundations.Library.SheafLocalSystem

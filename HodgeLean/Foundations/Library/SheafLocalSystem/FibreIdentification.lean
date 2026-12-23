module

public import HodgeLean.Foundations.Library.SheafLocalSystem.FibreIdentificationDefs
public import HodgeLean.Foundations.Library.SheafLocalSystem.OfLocallyConstant
public import HodgeLean.Foundations.Library.SheafLocalSystem.FlatSectionPaths
public import HodgeLean.Foundations.Library.SheafLocalSystem.SimplyConnected
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryLocalSystemPullback
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section

/-!
# Flatness of a fibre identification (unit C17, the flatness step)

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 (the σ-part of `R¹a_*K` as a local system on `B`).
Paper silent (lem:gm treats local systems as locally constant sheaves); standard source:
Iversen, Cohomology of Sheaves, I.8 / Kashiwara–Schapira, Sheaves on Manifolds §2.7 (here:
Kashiwara–Schapira §2.7, citation not checked against the text).

The stalk-to-fibre maps of a `FibreIdentification F L` intertwine the transport of
`ofLocallyConstant F hF` with that of `L` (`fibreIdentification_transport`), so a fibre
identification is a flat isomorphism (`FibreIdentification.flatIso`). The proof:

1. `FibreIdentificationFlat.local_step`: near every point `p` there is an open `N` such that the
   intertwining holds along every path inside `N`: take `U` on which `F` is constant, a finite
   spanning family of `F(U)` and, for each member, a flatness neighbourhood of its germ family;
   on paths in their intersection both transports carry germs of sections over `U` to germs.
2. `FibreIdentificationFlat.real_step`: for `Γ : C(ℝ, B)`, the two families
   `t ↦ T^L_{Γ∘[0,t]}(e(v))` and `t ↦ e(T^F_{Γ∘[0,t]}(v))` are flat sections of `Γ^*L` over `ℝ`
   (the second by step 1) that agree at `0`, so they agree everywhere (`ℝ` is connected and
   locally path-connected).
3. A path `γ` is `γ.extend` along `[0, 1]`, up to constant paths at its end points.

General sheaf theory, no family or paper object.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.SheafLocalSystem.FlatSectionPaths

namespace HodgeLean.Foundations.Library.SheafLocalSystem

namespace FibreIdentificationFlat

variable {B : Type} [TopologicalSpace B]

/-- Near every point the stalk-to-fibre maps of a fibre identification intertwine transport along
paths inside a neighbourhood. Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292
(1990), §2.7 (citation not checked against the text);
`d1_LocalSystem.ofLocallyConstant_transport_germ`, Mathlib `LinearMap.ext_on_range`. -/
theorem local_step (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B))
    (hF : d1_LocalSystem.IsLocallyConstantSheaf F) (L : d1_LocalSystem B)
    (E : FibreIdentification F L) (p : B) :
    ∃ N : Set B, IsOpen N ∧ p ∈ N ∧ ∀ (a b : B) (δ : Path a b), (∀ τ, δ τ ∈ N) →
      ∀ v : ToType (F.presheaf.stalk a),
        L.transport (Path.Homotopic.Quotient.mk δ) (E.e a v) =
          E.e b ((d1_LocalSystem.ofLocallyConstant F hF).transport
            (Path.Homotopic.Quotient.mk δ) v) := by
  obtain ⟨U, hpU, hU⟩ := hF.germ_bijective p
  haveI := hF.finite p
  haveI : Module.Finite ℚ (ToType (F.presheaf.obj (op U))) :=
    Module.Finite.of_injective (F.presheaf.germ U p hpU).hom (hU p hpU).1
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℚ) (M := ToType (F.presheaf.obj (op U)))
  choose W hWU hpW hW using fun i : Fin n ↦ E.flat U (s i) ⟨p, hpU⟩
  refine ⟨(U : Set B) ∩ ⋂ i, (W i : Set B),
    U.isOpen.inter (isOpen_iInter_of_finite fun i ↦ (W i).isOpen),
    ⟨hpU, Set.mem_iInter.2 hpW⟩, ?_⟩
  intro a b δ hδ v
  have ha : a ∈ U := by simpa using (hδ 0).1
  have hb : b ∈ U := by simpa using (hδ 1).1
  have haW : ∀ i, a ∈ W i := fun i ↦ by simpa using Set.mem_iInter.1 (hδ 0).2 i
  have hbW : ∀ i, b ∈ W i := fun i ↦ by simpa using Set.mem_iInter.1 (hδ 1).2 i
  obtain ⟨t, rfl⟩ := (hU a ha).2 v
  have key : (L.transport (Path.Homotopic.Quotient.mk δ)).toLinearMap ∘ₗ (E.e a) ∘ₗ
        (F.presheaf.germ U a ha).hom =
      (E.e b) ∘ₗ ((d1_LocalSystem.ofLocallyConstant F hF).transport
        (Path.Homotopic.Quotient.mk δ)).toLinearMap ∘ₗ (F.presheaf.germ U a ha).hom := by
    refine LinearMap.ext_on_range hs fun i ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hgerm := d1_LocalSystem.ofLocallyConstant_transport_germ F hF (s i) δ
      (fun τ ↦ (hδ τ).1) ha hb
    refine (hW i a b (haW i) (hbW i) δ (fun τ ↦ Set.mem_iInter.1 (hδ τ).2 i)).trans ?_
    exact congrArg (E.e b) hgerm.symm
  exact LinearMap.congr_fun key t

/-- The class of a path in `ℝ` from `0` to `t`.
Source: Mathlib `PathConnectedSpace.somePath`. -/
abbrev seg (t : ℝ) : Path (0 : ℝ) t := PathConnectedSpace.somePath 0 t

/-- The local intertwining property of a family of linear maps `e_b : G_b → L_b` between two local
systems: near every point, `e` intertwines transport along paths inside a neighbourhood. Source:
Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (citation not checked
against the text). -/
def LocallyIntertwines {G L : d1_LocalSystem B} (e : ∀ b, G.fiber b →ₗ[ℚ] L.fiber b) : Prop :=
  ∀ p : B, ∃ N : Set B, IsOpen N ∧ p ∈ N ∧ ∀ (a b : B) (δ : Path a b), (∀ τ, δ τ ∈ N) →
    ∀ v : G.fiber a, L.transport (Path.Homotopic.Quotient.mk δ) (e a v) =
      e b (G.transport (Path.Homotopic.Quotient.mk δ) v)

/-- Along the image of a path of `ℝ` from `0`, a locally intertwining family intertwines transport.
Source: `SimplyConnected.isFlatSection_transport_of_simplyConnected`,
`SimplyConnected.flatSection_eq_zero_of_eq_zero`; Kashiwara–Schapira (1990), §2.7 (citation not
checked against the text). -/
theorem real_step {G L : d1_LocalSystem B} (e : ∀ b, G.fiber b →ₗ[ℚ] L.fiber b)
    (he : LocallyIntertwines e) (Γ : C(ℝ, B)) (v : G.fiber (Γ 0)) (t : ℝ) :
    L.transport ((Path.Homotopic.Quotient.mk (seg t)).map Γ) (e (Γ 0) v) =
      e (Γ t) (G.transport ((Path.Homotopic.Quotient.mk (seg t)).map Γ) v) := by
  haveI : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  let σ₁ : ∀ y : (⊤ : Opens ℝ), (L.pullback Γ).fiber y := fun y ↦
    (L.pullback Γ).transport (Path.Homotopic.Quotient.mk (seg y.1)) (e (Γ 0) v)
  let σ₂ : ∀ y : (⊤ : Opens ℝ), (L.pullback Γ).fiber y := fun y ↦
    e (Γ y.1) (G.transport ((Path.Homotopic.Quotient.mk (seg y.1)).map Γ) v)
  have h₁ : σ₁ ∈ (L.pullback Γ).flatSections ⊤ :=
    SimplyConnected.isFlatSection_transport_of_simplyConnected (L.pullback Γ) 0 (e (Γ 0) v)
  have h₂ : σ₂ ∈ (L.pullback Γ).flatSections ⊤ := by
    show (L.pullback Γ).IsFlatSection ⊤ σ₂
    intro y
    obtain ⟨N, hN, hyN, hstep⟩ := he (Γ y.1)
    refine ⟨⟨Γ ⁻¹' N, hN.preimage Γ.continuous⟩, le_top, hyN, ?_⟩
    intro a b ha hb δ hδ
    rw [d1_LocalSystem.pullback_transport]
    show L.transport ((Path.Homotopic.Quotient.mk δ).map Γ)
        (e (Γ a) (G.transport ((Path.Homotopic.Quotient.mk (seg a)).map Γ) v)) =
      e (Γ b) (G.transport ((Path.Homotopic.Quotient.mk (seg b)).map Γ) v)
    rw [← Path.Homotopic.Quotient.mk_map δ Γ, ← Path.Homotopic.Quotient.mk_map (seg a) Γ,
      ← Path.Homotopic.Quotient.mk_map (seg b) Γ,
      hstep _ _ (δ.map Γ.continuous) (fun τ ↦ hδ τ), transport_trans_mk G, ← Path.map_trans]
    exact congrArg (fun q : Path.Homotopic.Quotient (0 : ℝ) b ↦ e (Γ b) (G.transport (q.map Γ) v))
      (Subsingleton.elim (Path.Homotopic.Quotient.mk ((seg a).trans δ))
        (Path.Homotopic.Quotient.mk (seg b)))
  have h₃ : σ₁ - σ₂ ∈ (L.pullback Γ).flatSections ⊤ := Submodule.sub_mem _ h₁ h₂
  have hrefl : (Path.Homotopic.Quotient.mk (seg 0) : Path.Homotopic.Quotient (0 : ℝ) 0) =
      Path.Homotopic.Quotient.mk (Path.refl 0) := Subsingleton.elim _ _
  have hmap : (Path.refl (0 : ℝ)).map Γ.continuous = Path.refl (Γ 0) := rfl
  have h0' : σ₁ ⟨0, trivial⟩ = σ₂ ⟨0, trivial⟩ := by
    show (L.pullback Γ).transport (Path.Homotopic.Quotient.mk (seg 0)) (e (Γ 0) v) =
      e (Γ 0) (G.transport ((Path.Homotopic.Quotient.mk (seg 0)).map Γ) v)
    rw [hrefl]
    refine ((L.pullback Γ).d1per_transport_refl 0 (e (Γ 0) v)).trans ?_
    rw [← Path.Homotopic.Quotient.mk_map, hmap, G.d1per_transport_refl]
  have h0 : (σ₁ - σ₂) ⟨0, trivial⟩ = 0 := by
    rw [Pi.sub_apply, h0', sub_self]
  have hall := SimplyConnected.flatSection_eq_zero_of_eq_zero (L.pullback Γ) h₃ 0 h0 t
  have heq : σ₁ ⟨t, trivial⟩ = σ₂ ⟨t, trivial⟩ := sub_eq_zero.mp hall
  rw [← d1_LocalSystem.pullback_transport]
  exact heq

/-- Transport along a constant path commutes with any family of linear maps.
Source: `FlatSectionPaths.constPath`; `d1_LocalSystem.d1per_transport_refl`. -/
theorem const_step {G L : d1_LocalSystem B} (e : ∀ b, G.fiber b →ₗ[ℚ] L.fiber b) {a b : B}
    (h : a = b) (v : G.fiber a) :
    L.transport (Path.Homotopic.Quotient.mk (constPath h)) (e a v) =
      e b (G.transport (Path.Homotopic.Quotient.mk (constPath h)) v) := by
  subst h
  have hc : constPath (rfl : a = a) = Path.refl a := Path.ext (funext fun τ ↦ by simp)
  rw [hc, L.d1per_transport_refl, G.d1per_transport_refl]

/-- A locally intertwining family of linear maps between two local systems intertwines transport
along every homotopy class of paths.
Source: `real_step` (along `γ.extend`), `const_step`, `FlatSectionPaths.mk_constPath_trans`;
Kashiwara–Schapira, *Sheaves on Manifolds* (1990), §2.7 (citation not checked against the text). -/
theorem transport_of_locallyIntertwines {G L : d1_LocalSystem B}
    (e : ∀ b, G.fiber b →ₗ[ℚ] L.fiber b) (he : LocallyIntertwines e) {x y : B}
    (γ : Path.Homotopic.Quotient x y) (v : G.fiber x) :
    L.transport γ (e x v) = e y (G.transport γ v) := by
  induction γ with
  | mk p =>
  let Γ : C(ℝ, B) := p.extend
  have ha : Γ 0 = x := p.extend_zero
  have hb : Γ 1 = y := p.extend_one
  let incl : Path (0 : ℝ) 1 :=
    { toFun := fun τ ↦ (τ : ℝ)
      continuous_toFun := continuous_subtype_val
      source' := by simp
      target' := by simp }
  have hsq := mk_constPath_trans ha hb p (incl.map Γ.continuous)
    (fun τ ↦ p.extend_extends' τ)
  haveI : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  have hseg : (Path.Homotopic.Quotient.mk (seg 1)).map Γ =
      Path.Homotopic.Quotient.mk (incl.map Γ.continuous) :=
    congrArg (fun q ↦ Path.Homotopic.Quotient.map q Γ)
      (Subsingleton.elim (Path.Homotopic.Quotient.mk (seg 1)) (Path.Homotopic.Quotient.mk incl))
  obtain ⟨w, rfl⟩ := (G.transport (Path.Homotopic.Quotient.mk (constPath ha))).surjective v
  have hreal := real_step e he Γ w 1
  rw [hseg] at hreal
  rw [← const_step e ha w, transport_trans_mk L, hsq, ← transport_trans_mk L, hreal,
    const_step e hb, transport_trans_mk G, transport_trans_mk G, hsq]

end FibreIdentificationFlat

/-- **Flatness of a fibre identification.** If the stalk-to-fibre bijections `e_b : F_b → L_b` send
germs of sections of the locally constant sheaf `F` to flat sections of `L`, then they intertwine
transport: `T^L_γ (e_x v) = e_y (T^F_γ v)` for every homotopy class `γ : x ⇝ y`. Source:
Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (locally constant sheaves
and representations of the fundamental groupoid; citation not checked against the text); Hatcher,
*Algebraic Topology* (2002), §1.3, Prop. 1.30 (path lifting for the étalé covering; citation not
checked against the text). Paper silent (lem:gm treats local systems as locally constant sheaves);
standard source: Iversen, Cohomology of Sheaves, I.8 / Kashiwara–Schapira §2.7 (here:
Kashiwara–Schapira §2.7, citation not checked against the text). -/
theorem fibreIdentification_transport {B : Type} [TopologicalSpace B]
    (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B)) (hF : d1_LocalSystem.IsLocallyConstantSheaf F)
    (L : d1_LocalSystem B) (E : FibreIdentification F L) {x y : B}
    (γ : Path.Homotopic.Quotient x y) (v : ToType (F.presheaf.stalk x)) :
    L.transport γ (E.e x v) = E.e y ((d1_LocalSystem.ofLocallyConstant F hF).transport γ v) :=
  FibreIdentificationFlat.transport_of_locallyIntertwines
    (G := d1_LocalSystem.ofLocallyConstant F hF) (fun b ↦ E.e b)
    (fun p ↦ FibreIdentificationFlat.local_step F hF L E p) γ v

/-- The flat isomorphism of a fibre identification: fibrewise the bijections `e_b`. Source:
`fibreIdentification_transport`; Deligne, *Équations différentielles à points singuliers réguliers*,
LNM 163 (1970), ch. I, §1 (morphisms of local systems; citation not checked against the text). -/
-- choice-def: inverse of the bijective maps `E.e b` (`LinearEquiv.ofBijective`)
def FibreIdentification.flatIso {B : Type} [TopologicalSpace B]
    {F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B)} {L : d1_LocalSystem B}
    (E : FibreIdentification F L) (hF : d1_LocalSystem.IsLocallyConstantSheaf F) :
    (d1_LocalSystem.ofLocallyConstant F hF).FlatIso L where
  equiv b := LinearEquiv.ofBijective (E.e b) (E.bijective b)
  flat γ v := fibreIdentification_transport F hF L E γ v

example {B : Type} [TopologicalSpace B] {F : TopCat.Sheaf (ModuleCat.{0} ℚ) (TopCat.of B)}
    {L : d1_LocalSystem B} (E : FibreIdentification F L)
    (hF : d1_LocalSystem.IsLocallyConstantSheaf F) (b : B) (v : ToType (F.presheaf.stalk b)) :
    (E.flatIso hF).equiv b v = E.e b v :=
  rfl

end HodgeLean.Foundations.Library.SheafLocalSystem

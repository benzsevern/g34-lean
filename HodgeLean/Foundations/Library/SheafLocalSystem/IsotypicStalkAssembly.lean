module

public import HodgeLean.Foundations.Library.SheafLocalSystem.IsotypicFibreIdentification

@[expose] public section

/-!
# Assembling a stalkwise σ-identification from a stalk comparison

PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.466-473 (the σ-multiplicity of `R¹a_*K` is a local system
whose fibre at `b` is read off the cohomology of the curve `C_b`; proof l.472). The paper is silent
on the bookkeeping; standard source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292
(1990), §2.7 (sections of a locally constant sheaf; citation not checked against the text).

`IsotypicStalkIdentification.ofComparison` builds an `IsotypicStalkIdentification R V 𝓡 L₂` from
* a comparison `c_b : 𝓡_b → L₁_b` of the stalks of `𝓡` with the fibres of a local system `L₁` that
  sends the germs of every section of `𝓡` to a flat section of `L₁`,
* a family of `ℚ`-linear maps `p_b : L₁_b → L₂_b` commuting with transport, and
* a vector `v₀ ∈ V` such that `t ↦ p_b (c_b (t v₀))` is bijective on `Hom_R(V, 𝓡_b)` for every `b`.
The datum is the map `t ↦ p_b (c_b (t v₀))` itself; flatness reads only the single section
`t v₀ ∈ 𝓡(U)`, so no finiteness of `V` is used. Consumer: unit A-2, with `c` the stalk comparison
of unit G3, `p := prymCohomologyMk` and `v₀ := N w₀`.
General sheaf theory, no family or paper object.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.SheafLocalSystem

namespace IsotypicStalkAssembly

/-- A family of `ℚ`-linear maps between the fibres of two local systems that commutes with transport
sends flat sections to flat sections (on the same neighbourhoods). Source: Kashiwara–Schapira,
*Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (morphisms of locally constant sheaves;
citation not checked against the text); `d1_LocalSystem.IsFlatSection` (definition). -/
theorem isFlatSection_map {B : Type} [TopologicalSpace B] {L₁ L₂ : d1_LocalSystem B}
    (p : ∀ b, L₁.fiber b →ₗ[ℚ] L₂.fiber b)
    (hp : ∀ {y z : B} (γ : Path.Homotopic.Quotient y z) (v : L₁.fiber y),
      p z (L₁.transport γ v) = L₂.transport γ (p y v))
    {U : Opens B} {s : ∀ x : U, L₁.fiber x} (hs : L₁.IsFlatSection U s) :
    L₂.IsFlatSection U (fun x ↦ p x (s x)) := by
  intro x
  obtain ⟨W, hWU, hxW, h⟩ := hs x
  exact ⟨W, hWU, hxW, fun y z hy hz γ hγ ↦
    (hp (Path.Homotopic.Quotient.mk γ) (s ⟨y, hWU hy⟩)).symm.trans
      (congrArg (p z) (h y z hy hz γ hγ))⟩

/-- Evaluation at a vector `v₀ ∈ V`, as an additive map on `Hom_R(V, M)`.
Source: Mathlib `ModuleCat.hom_add`, `LinearMap.add_apply`. -/
def evalAt {R : Type} [Ring R] {V : Type} [AddCommGroup V] [Module R V] (M : ModuleCat.{0} R)
    (v₀ : V) : (ModuleCat.of R V ⟶ M) →+ ToType M :=
  AddMonoidHom.mk' (fun t ↦ t.hom v₀) fun t t' ↦ by
    rw [ModuleCat.hom_add, LinearMap.add_apply]

end IsotypicStalkAssembly

namespace IsotypicStalkIdentification

/-- **Unit A-1.** A comparison `c_b : 𝓡_b → L₁_b` sending germs of sections of `𝓡` to flat
sections, followed by a transport-compatible family `p_b : L₁_b → L₂_b`, and evaluated at a vector
`v₀ ∈ V`, is a stalkwise σ-identification of `𝓡` with `L₂` as soon as `t ↦ p_b (c_b (t v₀))` is
bijective on `Hom_R(V, 𝓡_b)` for every `b`.
Source: Kashiwara–Schapira, *Sheaves on Manifolds*, Grundlehren 292 (1990), §2.7 (a morphism of
locally constant sheaves is determined by its stalk maps; citation not checked against the text);
`IsotypicStalkAssembly.isFlatSection_map`.
PAPER: weil-qsqrt3-v1.5.tex §8.1, lem:gm l.468 and proof l.472 (the σ-multiplicity of
`R¹a_*K`, read stalkwise). -/
def ofComparison {B : Type} [TopologicalSpace B] (R : Type) [Ring R] (V : Type)
    [AddCommGroup V] [Module R V] (𝓡 : TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of B))
    (L₁ L₂ : d1_LocalSystem B)
    (c : ∀ b, ToType (𝓡.presheaf.stalk b) →+ L₁.fiber b)
    (hc : ∀ (U : Opens B) (s : ToType (𝓡.presheaf.obj (op U))),
      L₁.IsFlatSection U (fun x ↦ c x (𝓡.presheaf.germ U x x.2 s)))
    (p : ∀ b, L₁.fiber b →ₗ[ℚ] L₂.fiber b)
    (hp : ∀ {y z : B} (γ : Path.Homotopic.Quotient y z) (v : L₁.fiber y),
      p z (L₁.transport γ v) = L₂.transport γ (p y v))
    (v₀ : V) (hbij : ∀ b, Function.Bijective
      (fun t : ModuleCat.of R V ⟶ 𝓡.presheaf.stalk b ↦ p b (c b (t.hom v₀)))) :
    IsotypicStalkIdentification R V 𝓡 L₂ where
  e b := ((p b).toAddMonoidHom.comp (c b)).comp
    (IsotypicStalkAssembly.evalAt (𝓡.presheaf.stalk b) v₀)
  bijective b := hbij b
  flat U t := by
    have h := IsotypicStalkAssembly.isFlatSection_map p hp (hc U (t.hom v₀))
    exact h

/-- The stalk maps of `ofComparison` are `t ↦ p_b (c_b (t v₀))`.
Source: `IsotypicStalkIdentification.ofComparison` (definition). -/
theorem ofComparison_e {B : Type} [TopologicalSpace B] (R : Type) [Ring R] (V : Type)
    [AddCommGroup V] [Module R V] (𝓡 : TopCat.Sheaf (ModuleCat.{0} R) (TopCat.of B))
    (L₁ L₂ : d1_LocalSystem B)
    (c : ∀ b, ToType (𝓡.presheaf.stalk b) →+ L₁.fiber b)
    (hc : ∀ (U : Opens B) (s : ToType (𝓡.presheaf.obj (op U))),
      L₁.IsFlatSection U (fun x ↦ c x (𝓡.presheaf.germ U x x.2 s)))
    (p : ∀ b, L₁.fiber b →ₗ[ℚ] L₂.fiber b)
    (hp : ∀ {y z : B} (γ : Path.Homotopic.Quotient y z) (v : L₁.fiber y),
      p z (L₁.transport γ v) = L₂.transport γ (p y v))
    (v₀ : V) (hbij : ∀ b, Function.Bijective
      (fun t : ModuleCat.of R V ⟶ 𝓡.presheaf.stalk b ↦ p b (c b (t.hom v₀))))
    (b : B) (t : ModuleCat.of R V ⟶ 𝓡.presheaf.stalk b) :
    (ofComparison R V 𝓡 L₁ L₂ c hc p hp v₀ hbij).e b t = p b (c b (t.hom v₀)) :=
  rfl

end IsotypicStalkIdentification

end HodgeLean.Foundations.Library.SheafLocalSystem

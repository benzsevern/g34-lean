module

public import HodgeLean.Foundations.Library.SheafLocalSystem.ToSheafDefs
public import HodgeLean.Foundations.Library.LocalSystem.VHSTransferDefs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

@[expose] public section

/-!
# Transport of local systems along paths that stay at a point

Small path lemmas used to compare values of flat sections of a rational local system (unit C1) at points that
are joined by paths along which the local system is read through an equality of points: `constPath`, the path
that stays at its end point; transport along two pointwise equal paths agrees (`transport_congr_path`); the
square lemma `mk_constPath_trans`; and a flat isomorphism carries flat sections to flat sections
(`isFlatSection_flatIso`).

General topology, no family or paper object.
-/

noncomputable section

open CategoryTheory TopologicalSpace HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Library.SheafLocalSystem.FlatSectionPaths

variable {Q : Type} [TopologicalSpace Q]

/-- The path from `a` to `b` that stays at `b`, for `a = b`.
Source: Mathlib `Path.cast`, `Path.refl`. -/
def constPath {a b : Q} (h : a = b) : Path a b := (Path.refl b).cast h rfl

/-- `constPath` stays at its end point.
Source: Mathlib `Path.cast_coe`, `Path.refl_apply`. -/
@[simp] theorem constPath_apply {a b : Q} (h : a = b) (τ : unitInterval) : constPath h τ = b := by
  simp [constPath]

/-- Transport along two pointwise equal paths agrees.
Source: Mathlib `Path.ext`. -/
theorem transport_congr_path (L : d1_LocalSystem Q) {a b : Q} (γ γ' : Path a b)
    (h : ∀ τ, γ τ = γ' τ) :
    L.transport (Path.Homotopic.Quotient.mk γ) = L.transport (Path.Homotopic.Quotient.mk γ') := by
  rw [Path.ext (funext h)]

/-- Transport along a concatenation is the composite of the transports.
Source: `d1_LocalSystem.d1per_transport_trans`; Mathlib `Path.Homotopic.Quotient.mk_trans`. -/
theorem transport_trans_mk (L : d1_LocalSystem Q) {a b c : Q} (γ : Path a b) (δ : Path b c)
    (v : L.fiber a) :
    L.transport (Path.Homotopic.Quotient.mk δ) (L.transport (Path.Homotopic.Quotient.mk γ) v) =
      L.transport (Path.Homotopic.Quotient.mk (γ.trans δ)) v := by
  rw [Path.Homotopic.Quotient.mk_trans, L.d1per_transport_trans]

/-- A concatenation of two paths that stay at `z` stays at `z`.
Source: Mathlib `Path.trans_apply`. -/
theorem trans_apply_eq {a b c : Q} (γ : Path a b) (δ : Path b c) {z : Q} (hγ : ∀ τ, γ τ = z)
    (hδ : ∀ τ, δ τ = z) (τ : unitInterval) : (γ.trans δ) τ = z := by
  rw [Path.trans_apply]
  split_ifs
  · exact hγ _
  · exact hδ _

/-- A flat isomorphism carries flat sections to flat sections. Source: Deligne, LNM 163 (1970), ch. I, §1
(morphisms of local systems commute with transport; citation not checked against the text);
`d1_LocalSystem.FlatIso.flat`. -/
theorem isFlatSection_flatIso {L' L : d1_LocalSystem Q} (Φ : d1_LocalSystem.FlatIso L' L)
    {U : Opens Q} {σ : ∀ x : U, L'.fiber x} (hσ : L'.IsFlatSection U σ) :
    L.IsFlatSection U (fun x ↦ Φ.equiv x (σ x)) := by
  intro x
  obtain ⟨W, hWU, hxW, h⟩ := hσ x
  refine ⟨W, hWU, hxW, fun y z hy hz γ hγ ↦ ?_⟩
  rw [Φ.flat, h y z hy hz γ hγ]

/-- Transports along two paths that both stay at the end point agree, after moving the start point
along an equality.
Source: `transport_congr_path` (substitution of the equality). -/
theorem transport_eq_of_eq {P : Type} {L : d1_LocalSystem Q} (g : P → Q)
    (σ : ∀ p : P, L.fiber (g p)) {p₁ p₂ : P} (h : p₁ = p₂) {z : Q}
    (κ₁ : Path (g p₁) z) (κ₂ : Path (g p₂) z) (h₁ : ∀ τ, κ₁ τ = z) (h₂ : ∀ τ, κ₂ τ = z) :
    L.transport (Path.Homotopic.Quotient.mk κ₁) (σ p₁) =
      L.transport (Path.Homotopic.Quotient.mk κ₂) (σ p₂) := by
  subst h
  rw [transport_congr_path L κ₁ κ₂ (fun τ ↦ (h₁ τ).trans (h₂ τ).symm)]

/-- Two ways around a square of paths whose vertical sides stay at their end points are homotopic: `γ'` and
`γ` agree pointwise, so `constPath ha` followed by `γ` and `γ'` followed by `constPath hb` give the same class.
Source: Mathlib `Path.Homotopic.Quotient.refl_trans`, `Path.Homotopic.Quotient.trans_refl`. -/
theorem mk_constPath_trans {a a' b b' : Q} (ha : a' = a) (hb : b' = b) (γ : Path a b)
    (γ' : Path a' b') (h : ∀ τ, γ' τ = γ τ) :
    Path.Homotopic.Quotient.mk ((constPath ha).trans γ) =
      Path.Homotopic.Quotient.mk (γ'.trans (constPath hb)) := by
  subst ha hb
  have h1 : γ' = γ := Path.ext (funext h)
  subst h1
  have h2 : ∀ c : Q, constPath (rfl : c = c) = Path.refl c := fun c ↦ Path.ext (funext fun τ ↦ by simp)
  rw [h2, h2, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans]
  simp only [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl]

end HodgeLean.Foundations.Library.SheafLocalSystem.FlatSectionPaths

module

public import HodgeLean.Foundations.Program.VariationHodgeDefs

@[expose] public section

/-!
# Quotient of a rational local system by a transport-stable family of subspaces

Definitions for unit L3a of the Leray chain S. A family of subspaces `N b` of the
fibres of a `d1_LocalSystem` that every transport maps into itself gives a quotient local
system with fibre `L_b ⧸ N b`; transport is `Submodule.mapQ` of the original transport.
A flat family of linear maps vanishing on `N` descends to the quotient (`Submodule.liftQ`).
-/

noncomputable section

open CategoryTheory

namespace HodgeLean.Foundations.Program

namespace d1_LocalSystem

variable {B : Type*} [TopologicalSpace B]

/-- The quotient of a rational local system by a family of fibre subspaces `N b` stable under every
transport: the fibre at `b` is `L_b ⧸ N b`, and transport is induced by `Submodule.mapQ`. Source:
Deligne, LNM 163 (1970), ch. I, §1, *Équations différentielles à points singuliers réguliers* (local
systems as representations of the fundamental groupoid, citation not checked against the text);
Mathlib `Submodule.mapQ`. -/
def quotient (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b') :
    d1_LocalSystem B where
  functor :=
    { obj := fun x => ModuleCat.of ℚ (L.fiber x.as ⧸ N x.as)
      map := fun {x y} γ => ModuleCat.ofHom
        ((N x.as).mapQ (N y.as) (L.functor.map γ).hom fun v hv => hN γ v hv)
      map_id := fun x => by
        apply ModuleCat.hom_ext
        apply Submodule.linearMap_qext
        apply LinearMap.ext
        intro v
        simp only [ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
          Submodule.mkQ_apply, Submodule.mapQ_apply, CategoryTheory.Functor.map_id,
          ModuleCat.hom_id, LinearMap.id_coe, id_eq]
      map_comp := fun {x y z} f g => by
        apply ModuleCat.hom_ext
        apply Submodule.linearMap_qext
        apply LinearMap.ext
        intro v
        simp only [ModuleCat.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
          Submodule.mkQ_apply, Submodule.mapQ_apply, CategoryTheory.Functor.map_comp,
          ModuleCat.hom_comp]
        rfl }
  finite _ := inferInstance

/-- The constant system `ℚ` modulo the whole fibre. -/
example (B : Type*) [TopologicalSpace B] : d1_LocalSystem B :=
  (d1_constLocalSystem B ℚ).quotient (fun _ => ⊤) (fun _ _ _ => Submodule.mem_top)

/-- The fibrewise projection `L_b → L_b ⧸ N b` onto the quotient local system. Source: Mathlib
`Submodule.mkQ`; Deligne, LNM 163 (1970), ch. I, §1 (citation not checked against the text). -/
def quotientMk (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b') (b : B) :
    L.fiber b →ₗ[ℚ] (L.quotient N hN).fiber b :=
  (N b).mkQ

example (B : Type*) [TopologicalSpace B] (b : B) :
    (d1_constLocalSystem B ℚ).fiber b →ₗ[ℚ]
      ((d1_constLocalSystem B ℚ).quotient (fun _ => ⊥) (fun _ _ h => h)).fiber b :=
  (d1_constLocalSystem B ℚ).quotientMk (fun _ => ⊥) (fun _ _ h => h) b

/-- A fibrewise linear map `f b : L_b → M_b` vanishing on `N b` descends to the quotient fibre.
Source: Mathlib `Submodule.liftQ`; Deligne, LNM 163 (1970), ch. I, §1 (citation not checked against
the text). -/
def quotientLift (L : d1_LocalSystem B) (N : ∀ b, Submodule ℚ (L.fiber b))
    (hN : ∀ {b b' : B} (γ : Path.Homotopic.Quotient b b') (x : L.fiber b),
      x ∈ N b → L.transport γ x ∈ N b')
    (M : d1_LocalSystem B) (f : ∀ b, L.fiber b →ₗ[ℚ] M.fiber b)
    (hf : ∀ b, N b ≤ LinearMap.ker (f b)) (b : B) :
    (L.quotient N hN).fiber b →ₗ[ℚ] M.fiber b :=
  (N b).liftQ (f b) (hf b)

example (B : Type*) [TopologicalSpace B] (b : B) :
    ((d1_constLocalSystem B ℚ).quotient (fun _ => ⊥) (fun _ _ h => h)).fiber b →ₗ[ℚ]
      (d1_constLocalSystem B ℚ).fiber b :=
  (d1_constLocalSystem B ℚ).quotientLift (fun _ => ⊥) (fun _ _ h => h)
    (d1_constLocalSystem B ℚ) (fun _ => LinearMap.id) (fun _ => bot_le) b

end d1_LocalSystem

end HodgeLean.Foundations.Program

module

public import HodgeLean.Foundations.Program.RelativeTorusVHSDefs

@[expose] public section

/-!
# Restriction of dual local systems along a fibrewise map of lattices

Definition for unit L3 of the Leray chain S. For lattice local systems `L`, `H` and a
fibrewise additive map `e_b : H_b →+ L_b`, restriction `ρ_b φ = φ ∘ e_b` maps the rational dual
fibre `Hom_ℤ(L_b, ℚ)` to `Hom_ℤ(H_b, ℚ)`. No choice enters the definition.
-/

noncomputable section

namespace HodgeLean.Foundations.Program

variable {B : Type*} [TopologicalSpace B]

/-- Restriction of rational dual fibres along a fibrewise additive map `e_b : H_b →+ L_b`:
`φ ↦ φ ∘ e_b`, from the fibre of `b2b_dualLocalSystem L` at `b` (which is `b2b_dual (L.fiber b)`) to
that of `b2b_dualLocalSystem H`. Source: Bourbaki, *Algèbre*, ch. II (1970 ed.), §2, no. 5
(transpose of a linear map, citation not checked against the text); Deligne, LNM 163 (1970), ch. I,
§1 (dual local systems, citation not checked against the text). -/
def dualRestriction (L H : b2_LatticeLocalSystem B) (e : ∀ b, H.fiber b →+ L.fiber b) (b : B) :
    b2b_dual (L.fiber b) →ₗ[ℚ] b2b_dual (H.fiber b) :=
  LinearMap.lcomp ℚ ℚ (e b).toIntLinearMap

example (B : Type*) [TopologicalSpace B] (b : B) :
    b2b_dual ((b2_constLocalSystem B ℤ).fiber b) →ₗ[ℚ] b2b_dual ((b2_constLocalSystem B ℤ).fiber b) :=
  dualRestriction (b2_constLocalSystem B ℤ) (b2_constLocalSystem B ℤ)
    (fun _ => AddMonoidHom.id _) b

end HodgeLean.Foundations.Program

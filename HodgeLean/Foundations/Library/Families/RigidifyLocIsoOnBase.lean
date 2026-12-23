module

public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_rigidify
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_LocIsoOnBase_tensor
public import HodgeLean.Ported.FLT.Theorems.Thm_AlgebraicGeometry_Polarisation_LocIsoOnBase_equivalence

@[expose] public section

/-! # A rigidified invertible sheaf is locally isomorphic over the base to the sheaf (HM-A2P-pol, step P)

For `f : X ⟶ Spec S`, a morphism `e : Spec S ⟶ X` and an invertible `L` on `X`, FLT's rigidification
`rigidify e f L = L ⊗ f^*(e^*L)^∨` differs from `L` by the pullback of an invertible sheaf on `Spec S`, which is
trivial locally on `Spec S`:
* `locIsoOnBase_pullback_unit`: the pullback along `f` of an invertible sheaf on `Spec S` is locally isomorphic over
  `Spec S` to the unit;
* `locIsoOnBase_rigidify`: `rigidify e f L` is locally isomorphic over `Spec S` to `L`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

namespace HodgeLean.Foundations.Library.Families.RigidifyLocIsoOnBase

/-- The pullback along `f : X ⟶ Spec S` of an invertible sheaf on `Spec S` is locally isomorphic over `Spec S` to
the unit: restricted over an open of `Spec S` that trivializes the sheaf, it is the pullback of the unit. Source:
Stacks Project (2024), Chapter 17, section on invertible modules (locally trivial, stable under pullback;
citation not checked against the text); FLT port of anthropics/fermats-last-theorem at 6e837e75,
`Polarisation.LocIsoOnBase` and `Scheme.Modules.IsInvertible` (definitions; checked against source). -/
theorem locIsoOnBase_pullback_unit {S : Type u} [CommRing S] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) {D : (Spec (CommRingCat.of S)).Modules}
    (hD : Scheme.Modules.IsInvertible D) :
    Polarisation.LocIsoOnBase f ((Scheme.Modules.pullback f).obj D) (𝟙_ X.Modules) := by
  intro s
  obtain ⟨U, hsU, ⟨eU⟩⟩ := hD.exists_trivialization s
  refine ⟨U, hsU, ⟨?_⟩⟩
  have hfact : (f ⁻¹ᵁ U).ι ≫ f = (f ∣_ U) ≫ U.ι := (morphismRestrict_ι f U).symm
  exact (Scheme.Modules.pullbackComp _ _).app D ≪≫ (Scheme.Modules.pullbackCongr hfact).app D ≪≫
    ((Scheme.Modules.pullbackComp _ _).app D).symm ≪≫ (Scheme.Modules.pullback (f ∣_ U)).mapIso eU ≪≫
    Scheme.Modules.pullbackUnitIso (f ∣_ U) ≪≫ (Scheme.Modules.pullbackUnitIso _).symm

/-- FLT's rigidification `rigidify e f L` of an invertible sheaf is locally isomorphic over `Spec S` to `L`.
Source: Mumford, *Geometric Invariant Theory*, 3rd ed. (1994), §0.5(d) (rigidification; citation not checked
against the text); FLT port of anthropics/fermats-last-theorem at 6e837e75, `Scheme.Modules.rigidify`,
`Scheme.Modules.IsInvertible.dual` and `Polarisation.LocIsoOnBase.tensor` (checked against source). -/
theorem locIsoOnBase_rigidify {S : Type u} [CommRing S] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of S)) (e : Spec (CommRingCat.of S) ⟶ X) {L : X.Modules}
    (hL : Scheme.Modules.IsInvertible L) :
    Polarisation.LocIsoOnBase f (Scheme.Modules.rigidify e f L) L := by
  have hD : Scheme.Modules.IsInvertible (Scheme.Modules.dual ((Scheme.Modules.pullback e).obj L)) :=
    (Scheme.Modules.IsInvertible.dual (hL.pullback e)).1
  have h1 : Polarisation.LocIsoOnBase f (Scheme.Modules.rigidify e f L) (L ⊗ 𝟙_ X.Modules) := by
    rw [Scheme.Modules.rigidify_def]
    exact Polarisation.LocIsoOnBase.tensor ((Polarisation.LocIsoOnBase.equivalence f).refl L)
      (locIsoOnBase_pullback_unit f hD)
  exact (Polarisation.LocIsoOnBase.equivalence f).trans h1
    (fun _ ↦ ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso (ρ_ L)⟩⟩)

end HodgeLean.Foundations.Library.Families.RigidifyLocIsoOnBase

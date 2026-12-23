module

public import HodgeLean.Foundations.Program.VariationHodgeDefs
public import HodgeLean.Foundations.Library.Singular.TorusTransport

@[expose] public section

open CategoryTheory HodgeLean.Foundations.Singular

namespace HodgeLean.Foundations.Program

theorem exteriorPower_localSystem_aux
    {B : Type*} [TopologicalSpace B] (L : d1_LocalSystem B) (n : ℕ) :
    ∃ (K : d1_LocalSystem B)
      (e : ∀ b, (⋀[ℚ]^n (L.fiber b)) ≃ₗ[ℚ] K.fiber b),
      ∀ {b b'} (γ : Path.Homotopic.Quotient b b'),
        (e b).trans (K.transport γ) =
          (exteriorPowerEquiv (L.transport γ) n).trans (e b') := by
  let F : FundamentalGroupoid B ⥤ ModuleCat.{0} ℚ :=
    { obj := fun b ↦ ModuleCat.of ℚ (⋀[ℚ]^n (L.functor.obj b))
      map := fun f ↦ ModuleCat.ofHom (exteriorPower.map n (L.functor.map f).hom)
      map_id := by
        intro b
        apply ModuleCat.hom_ext
        change exteriorPower.map n (L.functor.map (𝟙 b)).hom = LinearMap.id
        rw [L.functor.map_id, ModuleCat.hom_id, exteriorPower.map_id]
      map_comp := by
        intro b b' b'' f g
        apply ModuleCat.hom_ext
        simp only [ModuleCat.hom_ofHom, Functor.map_comp, ModuleCat.hom_comp,
          exteriorPower.map_comp] }
  let K : d1_LocalSystem B :=
    { functor := F
      finite := fun b ↦ by
        letI : Module.Finite ℚ (L.functor.obj b) := L.finite b
        exact Module.Finite.of_basis ((Module.finBasis ℚ (L.functor.obj b)).exteriorPower n) }
  refine ⟨K, fun b ↦ LinearEquiv.refl ℚ (⋀[ℚ]^n (L.fiber b)), ?_⟩
  intro b b' γ
  apply LinearEquiv.ext
  intro v
  rfl

#print axioms exteriorPower_localSystem_aux

end HodgeLean.Foundations.Program

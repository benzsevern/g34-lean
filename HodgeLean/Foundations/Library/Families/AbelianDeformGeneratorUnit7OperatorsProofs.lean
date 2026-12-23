module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Defs
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Coherent
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Tangent

/-! Body of the degree-one endomorphism operators on the closed fibre.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])

theorem degreeOne_endomorphism_operators_aux
    {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] (ρ : R →ₐ[k] k)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (K₀ : (BC[ρ].obj X).left.OrderedAffineCover) :
    Nonempty (DegreeOneEndomorphismOperators ρ X K₀) := by
  classical
  letI : GrpObj (BC[ρ].obj X) := Functor.grpObjObj (F := BC[ρ]) (G := X)
  haveI : IsCommMonObj (BC[ρ].obj X) := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  haveI : Smooth (BC[ρ].obj X).hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd X.hom σ[AlgHom.toRingHom ρ]))
  haveI : IsProper (BC[ρ].obj X).hom :=
    inferInstanceAs (IsProper (Limits.pullback.snd X.hom σ[AlgHom.toRingHom ρ]))
  haveI : GeometricallyIntegral (BC[ρ].obj X).hom :=
    inferInstanceAs (GeometricallyIntegral (Limits.pullback.snd X.hom σ[AlgHom.toRingHom ρ]))
  have hzpow {M : Type u} [AddCommGroup M] (o : (X ⟶ X) → M)
      (ho : ∀ j l, o (j * l) = o j + o l) (j : X ⟶ X) (n : ℤ) : o (j ^ n) = n • o j :=
    map_zsmul (AddMonoidHom.mk' (fun a : Additive (X ⟶ X) => o a.toMul)
      fun a b => ho a.toMul b.toMul) n (Additive.ofMul j)
  choose coh hcoh using fun j : X ⟶ X =>
    AbelianDeformGeneratorUnit7Coherent.exists_isPullbackOperator K₀ (BC[ρ].map j)
  have coh_mul (j l : X ⟶ X) : coh (j * l) = coh j + coh l := by
    have h := hcoh (j * l)
    rw [Functor.map_mul] at h
    exact h.unique ((hcoh j).mul (hcoh l))
  let fix (f : BC[ρ].obj X ⟶ BC[ρ].obj X) : BC[ρ].obj X ⟶ BC[ρ].obj X :=
    f * ((1 : BC[ρ].obj X ⟶ BC[ρ].obj X) ≫ f)⁻¹
  have hfix (f : BC[ρ].obj X ⟶ BC[ρ].obj X) :
      (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ BC[ρ].obj X) ≫ fix f = 1 := by
    change _ ≫ (f * ((1 : BC[ρ].obj X ⟶ BC[ρ].obj X) ≫ f)⁻¹) = 1
    rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, MonObj.comp_one, mul_inv_cancel]
  have fix_mon (j : X ⟶ X) [IsMonHom j] : fix (BC[ρ].map j) = BC[ρ].map j := by
    change BC[ρ].map j * ((1 : BC[ρ].obj X ⟶ BC[ρ].obj X) ≫ BC[ρ].map j)⁻¹ = BC[ρ].map j
    rw [MonObj.one_comp, inv_one, mul_one]
  have fix_mul (j l : X ⟶ X) :
      fix (BC[ρ].map (j * l)) = fix (BC[ρ].map j) * fix (BC[ρ].map l) := by
    change BC[ρ].map (j * l) * ((1 : BC[ρ].obj X ⟶ BC[ρ].obj X) ≫ BC[ρ].map (j * l))⁻¹ =
      (BC[ρ].map j * ((1 : BC[ρ].obj X ⟶ BC[ρ].obj X) ≫ BC[ρ].map j)⁻¹) *
        (BC[ρ].map l * ((1 : BC[ρ].obj X ⟶ BC[ρ].obj X) ≫ BC[ρ].map l)⁻¹)
    rw [Functor.map_mul, MonObj.comp_mul, mul_inv, mul_mul_mul_comm]
  let lie (j : X ⟶ X) := AbelianDeformGeneratorUnit7Tangent.tangentDifferential
    (fix (BC[ρ].map j)) (hfix _)
  have lie_mul (j l : X ⟶ X) : lie (j * l) = lie j + lie l :=
    (AbelianDeformGeneratorUnit7Tangent.tangentDifferential_congr _ _ (fix_mul j l)).trans
      (AbelianDeformGeneratorUnit7Tangent.tangentDifferential_mul _ _)
  have lie_mon (j : X ⟶ X) [IsMonHom j] :
      lie j = AbelianDeformGeneratorUnit7Tangent.tangentDifferential (BC[ρ].map j)
        (MonObj.one_comp _) :=
    AbelianDeformGeneratorUnit7Tangent.tangentDifferential_congr _ _ (fix_mon j)
  refine ⟨{
    coherent := coh
    lie := lie
    coherent_pullback := ?_
    lie_tangentPoint := ?_
    coherent_id := ?_
    lie_id := ?_
    coherent_comp := ?_
    lie_comp := ?_
    coherent_mul := coh_mul
    lie_mul := lie_mul
    coherent_zpow := hzpow coh coh_mul
    lie_zpow := hzpow lie lie_mul }⟩
  · intro _ j J₀ P Q w
    exact hcoh j J₀ P Q w
  · intro _ _ j _ v
    rw [lie_mon j]
    exact AbelianDeformGeneratorUnit7Tangent.tangentPoint_tangentDifferential _ _ v
  · have h := hcoh (𝟙 X)
    rw [CategoryTheory.Functor.map_id] at h
    exact h.unique (AbelianDeformGeneratorUnit7Coherent.isPullbackOperator_id K₀)
  · rw [lie_mon (𝟙 X)]
    exact (AbelianDeformGeneratorUnit7Tangent.tangentDifferential_congr _ _
      (CategoryTheory.Functor.map_id _ _)).trans AbelianDeformGeneratorUnit7Tangent.tangentDifferential_id
  · intro j l
    have h := hcoh (j ≫ l)
    rw [CategoryTheory.Functor.map_comp] at h
    exact h.unique ((hcoh j).comp (hcoh l))
  · intro j l _ _
    rw [lie_mon (j ≫ l), lie_mon j, lie_mon l]
    exact (AbelianDeformGeneratorUnit7Tangent.tangentDifferential_congr _ _
      (CategoryTheory.Functor.map_comp _ _ _)).trans
      (AbelianDeformGeneratorUnit7Tangent.tangentDifferential_comp _ _)

#print axioms degreeOne_endomorphism_operators_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

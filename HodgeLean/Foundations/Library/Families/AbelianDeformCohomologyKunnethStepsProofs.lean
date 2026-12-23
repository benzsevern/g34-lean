module

public import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyDefs
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCupLaws
import HodgeLean.Foundations.Library.Families.AbelianDeformCohomologyCoordinatesProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Coherent

/-! Body for the action of a product self-map on Künneth summands: the Künneth
coordinate of a pure tensor is a cup of factor pullbacks, pullback is multiplicative
for cups, and the factor pullbacks compose along `u ≫ fst = fst ≫ φ` and
`u ≫ snd = snd ≫ ψ`. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct DirectSum MonoidalCategory

namespace HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

open CategoryTheory.CartesianMonoidalCategory (fst snd)

universe u

variable {k : Type u} [Field k]

local notation "B" => Spec (CommRingCat.of k)
local notation "H[" A ";" K ";" n "]" =>
  HomologicalComplex.homology (C := ModuleCat k) (structureCech A K) n

theorem structureCech_kunneth_pullback_tmul_aux
    (A : Over B) {K L : A.left.OrderedAffineCover}
    {P Q : (A ⊗ A).left.OrderedAffineCover}
    (D : CechKunneth A K P) (E : CechKunneth A L Q)
    {φ ψ : A ⟶ A} {u : A ⊗ A ⟶ A ⊗ A}
    (hu₁ : u ≫ fst A A = fst A A ≫ φ) (hu₂ : u ≫ snd A A = snd A A ≫ ψ)
    (Fφ : CechPullback φ K L) (Fψ : CechPullback ψ K L) (F : CechPullback u P Q)
    (n : ℕ) (ij : {p : ℕ × ℕ // p.1 + p.2 = n})
    (x : H[A; K; ij.val.1]) (y : H[A; K; ij.val.2]) :
    F.onH n (D.equiv n (DirectSum.lof k _ _ ij (x ⊗ₜ[k] y))) =
      E.equiv n (DirectSum.lof k _ _ ij (Fφ.onH ij.val.1 x ⊗ₜ[k] Fψ.onH ij.val.2 y)) := by
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  subst hij
  obtain ⟨T₁⟩ := AbelianDeformGeneratorUnit7Coherent.nonempty_cechPullback_comp Fφ E.first
    (fst A A ≫ φ) rfl
  obtain ⟨T₂⟩ := AbelianDeformGeneratorUnit7Coherent.nonempty_cechPullback_comp Fψ E.second
    (snd A A ≫ ψ) rfl
  have h₁ : F.onH i (D.first.onH i x) = E.first.onH i (Fφ.onH i x) := by
    rw [← cechPullback_onH_comp D.first F T₁ hu₁.symm, cechPullback_onH_comp Fφ E.first T₁ rfl]
  have h₂ : F.onH j (D.second.onH j y) = E.second.onH j (Fψ.onH j y) := by
    rw [← cechPullback_onH_comp D.second F T₂ hu₂.symm, cechPullback_onH_comp Fψ E.second T₂ rfl]
  rw [D.on_tensor, E.on_tensor]
  change F.onH (i + j) (D.productCup.cup i j (D.first.onH i x) (D.second.onH j y)) =
    E.productCup.cup i j (E.first.onH i (Fφ.onH i x)) (E.second.onH j (Fψ.onH j y))
  rw [CechPullback.onH_cup F D.productCup E.productCup, h₁, h₂]

end HodgeLean.Foundations.Library.Families.AbelianDeformCohomology

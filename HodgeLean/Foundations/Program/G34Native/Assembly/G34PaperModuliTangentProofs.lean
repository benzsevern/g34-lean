module

public import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperHmwcDefs
public import Mathlib.RingTheory.RegularLocalRing.Defs
import HodgeLean.Foundations.Program.G34Native.Assembly.G34PaperModuliTangentSupport

/-! # Marked cotangent comparison input -/

public section

open AlgebraicGeometry CategoryTheory HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

open G34PaperModuli

theorem WeilModel.paperOrigin_cotangentDual_equiv_matrix_aux
    {n : ℕ} {M : OrdinaryModel n} (K : WeilModel M) (D : MarkedFibres n)
    (hn : 3 ≤ n) :
    let origin : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let x₀ : K.K :=
      (weilClassifyingMap K.ptK D.obj D.thetaType D.w origin).left (IsLocalRing.closedPoint ℂ)
    let x : (K.paper D).left := ⟨x₀, mem_connectedComponent⟩
    let R := (K.paper D).left.presheaf.stalk x
    let k := IsLocalRing.ResidueField R
    Nonempty ((IsLocalRing.CotangentSpace R →ₗ[k] k) ≃ₗ[k] Matrix (Fin 4) (Fin 4) k) := by
  intro origin x₀ x R k
  let U := paperModuliOpens K.ptK D.obj D.thetaType D.w
  obtain ⟨pt, hx, hpt⟩ := G34PaperModuliTangentSupport.exists_markedOrigin_point K D
  let u := objPair D.obj D.thetaType D.w origin
  have h₁ := G34PaperModuliTangentSupport.paperOrigin_pointedWeilPairs_equiv hn
    K.ptK K.fine u U pt.left hpt
  have h₂ := G34PaperModuliTangentSupport.paperOrigin_polarizedGraph_equiv hn D
  have hc := G34PaperModuliTangentSupport.naturalMatrixCoordinates_of_weilPairComparisons h₁ h₂
  have he := G34PaperModuliTangentSupport.cotangentDual_equiv_matrix_of_tangentPoints
    (K.paper D).hom pt.left pt.w 4 hc
  rw [hx] at he
  exact he

#print axioms WeilModel.paperOrigin_cotangentDual_equiv_matrix_aux

end HodgeLean.Foundations.Program.G34Native.G34PaperHmwc

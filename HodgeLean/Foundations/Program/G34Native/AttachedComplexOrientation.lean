module

public import HodgeLean.Foundations.Program.G34Native.AttachedOrientationSign
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cSurfaceFundamentalClass

@[expose] public section

/-! # The shared complex orientation sign of actual attached triangles -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- On a connected compact complex curve, the supplied cellular orientation
class is a signed complex fundamental class. The sign is shared at every point.
Source: Hatcher, Algebraic Topology, Theorem 3.26; Forster, Lectures on
Riemann Surfaces, §§2–4; `b6m_surface_fundamental_generator`. -/
theorem attachedFundamentalClass_complex_orientation
    {G : Type} [Group G] [Fintype G] {r : ℕ} {g : Fin r → G}
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) 1 T]
    (hr : 0 < r) (F : hg8_DeltaMap g T)
    (hp : (List.ofFn g).prod = 1) (hg : Subgroup.closure (Set.range g) = ⊤)
    (he : hg8_Cells (Subtype.val ⁻¹' hg8_skel0 F : Set (hg8_skel1 F)) hg8_Iends (hg8_edge1 F))
    (ht : hg8_Cells (hg8_skel1 F) hg8_bd F.tri) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ x : T,
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom
        (attachedFundamentalClass F hp hg) = ε • b6m_surfaceLocalClass ℤ x := by
  obtain ⟨w, hw, hgen⟩ := b6m_surface_fundamental_generator ℤ (C := T)
  let ew : ℤ ≃ₗ[ℤ] Homology ℤ (TopCat.of T) 2 :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ w) hgen
  obtain ⟨e, heone⟩ := attachedFundamentalClass_generator hr F hp hg he ht
  let ε := ew.symm (attachedFundamentalClass F hp hg)
  have hsign : ε = 1 ∨ ε = -1 :=
    generator_coordinate_eq_one_or_neg_one e ew.symm _ heone
  have hclass : attachedFundamentalClass F hp hg = ε • w := by
    have h := ew.apply_symm_apply (attachedFundamentalClass F hp hg)
    exact h.symm.trans (int_smul_eq_zsmul
      (inferInstance : Module ℤ (Homology ℤ (TopCat.of T) 2)) ε w)
  refine ⟨ε, hsign, fun x ↦ ?_⟩
  rw [hclass, map_zsmul, hw x]

#print axioms attachedFundamentalClass_complex_orientation
end HodgeLean.Foundations.Program.G34Native

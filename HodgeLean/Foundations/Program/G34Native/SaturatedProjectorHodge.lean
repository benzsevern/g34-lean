module

public import HodgeLean.Foundations.Program.G34Native.SaturatedProjector
public import HodgeLean.Foundations.Program.RelativeTorusKernel

@[expose] public section

/-! # The Hodge structure on the saturated projector lattice -/

noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native
variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
variable (a : Λ →+ Λ) (N : ℕ) (ha : ∀ x, a (a x) = N • a x)

/-- The scaled projector on complexified periods is `N` times the identity on its eigenlattice.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §12.1. -/
theorem projectorComplexLift_subtype (w : ℂ ⊗[ℤ] projectorLattice a N) :
    b2_cplxMap (projectorLift a N ha)
      (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom w) = (N : ℂ) • w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul c x =>
    change c ⊗ₜ[ℤ] projectorLift a N ha (x : Λ) = (N : ℂ) • (c ⊗ₜ[ℤ] x)
    rw [projectorLift_subtype]
    change (TensorProduct.mk ℤ ℂ (projectorLattice a N) c) (N • x) = _
    rw [map_nsmul]
    exact (Nat.cast_smul_eq_nsmul ℂ N (c ⊗ₜ[ℤ] x)).symm

/-- The lifted map retains the original endomorphism after ambient inclusion.
Source: the definition of `projectorLift`; Birkenhake–Lange, §12.1. -/
theorem projectorComplexLift_compatible (w : ℂ ⊗[ℤ] Λ) :
    b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom
      (b2_cplxMap (projectorLift a N ha) w) = b2_cplxMap a w := by
  rw [← b2a_cplxMap_comp_apply]
  rfl

include ha in
/-- The preimage Hodge filtration on the saturated image lattice is weight one.
Source: Birkenhake–Lange, §§5.3, 12.1; the Hodge decomposition and `a² = N a`. -/
theorem projectorWeightOne (hN : N ≠ 0)
    (F : Submodule ℂ (ℂ ⊗[ℤ] Λ)) (hF : b2_IsWeightOne Λ F)
    (haF : F ≤ F.comap (b2_cplxMap a)) :
    b2_IsWeightOne (projectorLattice a N)
      (F.comap (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom)) := by
  let L := projectorLattice a N
  let p := b2_cplxMap L.subtype.toAddMonoidHom
  let r := b2_cplxMap (projectorLift a N ha)
  let FL := F.comap p
  have hinj : Function.Injective p := b2a_cplxMap_subtype_injective L.toAddSubgroup
  have himg : ∀ u ∈ F, r u ∈ FL := by
    intro u hu
    change p (r u) ∈ F
    rw [projectorComplexLift_compatible]
    exact haF hu
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  constructor
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨u, hu, rfl⟩ := b2a_mem_conjSubmodule.1 hw'
    have h1 : p (b2_conj L u) ∈ F := hw
    have h2 : p (b2_conj L u) ∈ b2_conjSubmodule Λ F := by
      rw [← b2a_conj_cplxMap]
      exact b2a_conj_mem_conjSubmodule hu
    exact hinj ((Submodule.mem_bot ℂ).1
      (hF.disjoint.le_bot (Submodule.mem_inf.2 ⟨h1, h2⟩)))
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    have hw : p w ∈ F ⊔ b2_conjSubmodule Λ F := by
      exact (codisjoint_iff_le_sup.1 hF.codisjoint) Submodule.mem_top
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hw
    obtain ⟨v', hv', hvv⟩ := b2a_mem_conjSubmodule.1 hv
    have hsplit : r u + r (b2_conj Λ v') = (N : ℂ) • w := by
      rw [← map_add, hvv, huv]
      exact projectorComplexLift_subtype a N ha w
    have hleft : r u ∈ FL := himg u hu
    have hright : r (b2_conj Λ v') ∈ b2_conjSubmodule L FL := by
      rw [← b2a_conj_cplxMap]
      exact b2a_conj_mem_conjSubmodule (himg v' hv')
    have hsum : (N : ℂ) • w ∈ FL ⊔ b2_conjSubmodule L FL :=
      hsplit ▸ Submodule.add_mem_sup hleft hright
    have := (FL ⊔ b2_conjSubmodule L FL).smul_mem (N : ℂ)⁻¹ hsum
    simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using this

/-- Restriction of the original integral form to the saturated lattice.
Source: Birkenhake–Lange, §§5.3, 12.1. -/
def projectorQ (Q : LinearMap.BilinForm ℤ Λ) :
    LinearMap.BilinForm ℤ (projectorLattice a N) :=
  Q.compl₁₂ (projectorLattice a N).subtype (projectorLattice a N).subtype

/-- The restricted integral form satisfies the Riemann relations on the saturated image.
Source: Birkenhake–Lange, §§4.1–4.2, 5.3 (restriction of a polarization). -/
theorem projectorRiemann (F : Submodule ℂ (ℂ ⊗[ℤ] Λ))
    (Q : LinearMap.BilinForm ℤ Λ) (hQ : b2_IsRiemannForm Λ F Q) :
    b2_IsRiemannForm (projectorLattice a N)
      (F.comap (b2_cplxMap (projectorLattice a N).subtype.toAddMonoidHom))
      (projectorQ a N Q) := by
  let L := projectorLattice a N
  let g := L.subtype.toAddMonoidHom
  have hinj := b2a_cplxMap_subtype_injective L.toAddSubgroup
  have hb : ∀ (u v : ℂ ⊗[ℤ] L),
      LinearMap.BilinForm.baseChange ℂ (projectorQ a N Q) u v =
      LinearMap.BilinForm.baseChange ℂ Q (b2_cplxMap g u) (b2_cplxMap g v) :=
    fun u v ↦ b2a_baseChange_compl Q g u v
  refine ⟨fun x ↦ hQ.alt _, fun x hx y hy ↦ ?_, fun x hx hne ↦ ?_⟩
  · rw [hb]
    exact hQ.isotropic (b2_cplxMap g x) hx (b2_cplxMap g y) hy
  · rw [hb, ← b2a_conj_cplxMap]
    exact hQ.positive (b2_cplxMap g x) hx
      fun hz ↦ hne (hinj (hz.trans (map_zero _).symm))

end HodgeLean.Foundations.Program.G34Native

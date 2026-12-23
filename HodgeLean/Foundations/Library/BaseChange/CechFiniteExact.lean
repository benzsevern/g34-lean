module

public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Sheaves.ModulePresheafAffSESConnectingHom
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

/-! # Finiteness through the native Čech connecting maps

These lemmas use the original affine short exact sequence and its native
connecting maps. They apply over a Noetherian coefficient ring, without
flatness assumptions on any of the three sheaves.
-/

noncomputable section
universe u

namespace AlgebraicGeometry.OModulePresheaf

/-- Finiteness passes through a sequence exact at its middle term.
Only containment of the kernel in the first image is needed.
Source: Hartshorne, Algebraic Geometry, III.5.2, finiteness in the long exact sequence. -/
theorem finite_of_ker_le_range
    {R A B C : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    [Module.Finite R A] [Module.Finite R C]
    (h : LinearMap.ker g ≤ LinearMap.range f) : Module.Finite R B := by
  have : Module.Finite R (LinearMap.range f) :=
    Module.Finite.of_surjective f.rangeRestrict (by rintro ⟨b, a, rfl⟩; exact ⟨a, rfl⟩)
  have : IsNoetherian R (LinearMap.range f) := inferInstance
  have : IsNoetherian R C := inferInstance
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g ?_ ?_⟩
  · rw [Submodule.map_top]
    exact IsNoetherian.noetherian _
  · rw [top_inf_eq]
    have hp : ((LinearMap.ker g).comap (LinearMap.range f).subtype).FG :=
      IsNoetherian.noetherian _
    have hm := hp.map (LinearMap.range f).subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.mpr h] at hm

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} [IsSeparated f]
    {F₁ F₂ F₃ : OModulePresheaf f} (S : AffSES F₁ F₂ F₃)
    (K : X.OrderedAffineCover)

include S

/-- The quotient sheaf has finite H⁰ when the middle H⁰ and kernel H¹ are finite.
Source: Hartshorne, Algebraic Geometry, III.5.2, long exact sequence argument. -/
theorem AffSES.finite_H0_quotient
    [Module.Finite R (F₂.H0 K)] [Module.Finite R (F₁.HSucc K 0)] :
    Module.Finite R (F₃.H0 K) := by
  obtain ⟨δ₀, _, h₀, _⟩ := AlgebraicGeometry.OModulePresheaf.AffSES.exists_connectingHom S K
  exact finite_of_ker_le_range (S.proj.H0Map K) δ₀ h₀

/-- Finiteness in degree q of the middle sheaf and degree q+1 of the
kernel implies finiteness in degree q of the quotient.
Source: Hartshorne, Algebraic Geometry, III.5.2, long exact sequence argument. -/
theorem AffSES.finite_HSucc_quotient (q : ℕ)
    [Module.Finite R (F₂.HSucc K q)] [Module.Finite R (F₁.HSucc K (q + 1))] :
    Module.Finite R (F₃.HSucc K q) := by
  obtain ⟨_, δ, _, hδ, _⟩ := AlgebraicGeometry.OModulePresheaf.AffSES.exists_connectingHom S K
  exact finite_of_ker_le_range (S.proj.HSuccMap K q) (δ q) (hδ q)

/-- Finite H⁰ of the quotient and H¹ of the middle sheaf imply finite H¹
of the kernel, using the actual connecting homomorphism.
Source: Hartshorne, Algebraic Geometry, III.5.2, long exact sequence argument. -/
theorem AffSES.finite_H1_kernel
    [Module.Finite R (F₃.H0 K)] [Module.Finite R (F₂.HSucc K 0)] :
    Module.Finite R (F₁.HSucc K 0) := by
  obtain ⟨δ₀, _, _, _, h₀, _⟩ := AlgebraicGeometry.OModulePresheaf.AffSES.exists_connectingHom S K
  exact finite_of_ker_le_range δ₀ (S.inc.HSuccMap K 0) h₀

/-- The positive-degree finiteness step for an effacement of a coherent sheaf.
Source: Hartshorne, Algebraic Geometry, III.5.2, long exact sequence argument. -/
theorem AffSES.finite_HSucc_kernel (q : ℕ)
    [Module.Finite R (F₃.HSucc K q)] [Module.Finite R (F₂.HSucc K (q + 1))] :
    Module.Finite R (F₁.HSucc K (q + 1)) := by
  obtain ⟨_, δ, _, _, _, hδ⟩ := AlgebraicGeometry.OModulePresheaf.AffSES.exists_connectingHom S K
  exact finite_of_ker_le_range (δ q) (S.inc.HSuccMap K (q + 1)) (hδ q)

#print axioms finite_of_ker_le_range
#print axioms AffSES.finite_H0_quotient
#print axioms AffSES.finite_HSucc_quotient
#print axioms AffSES.finite_H1_kernel
#print axioms AffSES.finite_HSucc_kernel

end AlgebraicGeometry.OModulePresheaf

module

public import HodgeLean.Foundations.LatticeTorus
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Local integral charts for relative real tori
-/

public section

open Set TopologicalSpace

namespace HodgeLean.Foundations.Library.Families.RelativeTorusGluedProduct

/-- An integral basis of each local exponential kernel and its real extension give jointly
continuous exponentials in the resulting real coordinates.
Source: Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed. (2004), §1.1,
Lemma 1.1.1 (checked against source for the fibrewise lattice quotient). -/
structure KernelChart {B T ι : Type*} [TopologicalSpace B] [TopologicalSpace T] [Fintype ι]
    {V G : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
    [∀ b, AddCommGroup (G b)] [∀ b, TopologicalSpace (G b)]
    {pr : T → B} (incl : ∀ b, G b ≃ₜ pr ⁻¹' {b}) (exp : ∀ b, V b →+ G b)
    (K : ∀ b, Submodule ℤ (V b)) (U : Opens B) where
  integral : ∀ b : U, Module.Basis ι ℤ (K b)
  real : ∀ b : U, Module.Basis ι ℝ (V b)
  agree : ∀ (b : U) i, real b i = (integral b i : V b)
  continuous_exp : Continuous (fun p : U × (ι → ℝ) ↦
    (incl p.1 (exp p.1 ((real p.1).equivFun.symm p.2)) : T))

#print axioms KernelChart

end HodgeLean.Foundations.Library.Families.RelativeTorusGluedProduct

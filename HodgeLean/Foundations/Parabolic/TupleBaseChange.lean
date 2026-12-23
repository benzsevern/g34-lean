module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Flat.IsBaseChange
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

@[expose] public section

/-! # Base change for linear presentations -/
noncomputable section
namespace HodgeLean.Foundations.Parabolic
section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {M N M' N' : Type*}
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommGroup M'] [Module K M'] [Module L M'] [IsScalarTower K L M']
  [AddCommGroup N'] [Module K N'] [Module L N'] [IsScalarTower K L N']

def subspaceMap (i : M →ₗ[K] M') (p : Submodule K M) (q : Submodule L M')
    (h : ∀ x ∈ p, i x ∈ q) : p →ₗ[K] q :=
  (i.comp p.subtype).codRestrict (q.restrictScalars K) (fun x => h x.1 x.2)

lemma subspace_baseChange_congr (i : M →ₗ[K] M')
    {p p₀ : Submodule K M} {q q₀ : Submodule L M'} (hp : p = p₀) (hq : q = q₀)
    (h : ∀ x ∈ p, i x ∈ q) (h₀ : ∀ x ∈ p₀, i x ∈ q₀)
    (hb : IsBaseChange L (subspaceMap i p₀ q₀ h₀)) :
    IsBaseChange L (subspaceMap i p q h) := by
  subst p₀
  subst q₀
  exact hb

def kernelMap (i : M →ₗ[K] M') (j : N →ₗ[K] N')
    (f : M →ₗ[K] N) (g : M' →ₗ[L] N')
    (h : j.comp f = (g.restrictScalars K).comp i) : f.ker →ₗ[K] g.ker :=
  subspaceMap i _ _ (by
    intro x hx
    change g (i x) = 0
    have he := LinearMap.congr_fun h x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.mem_ker.mp hx, map_zero] at he
    exact he.symm)

lemma kernel_baseChange (i : M →ₗ[K] M') (j : N →ₗ[K] N')
    (f : M →ₗ[K] N) (g : M' →ₗ[L] N')
    (h : j.comp f = (g.restrictScalars K).comp i)
    (hi : IsBaseChange L i) (hj : IsBaseChange L j) :
    IsBaseChange L (kernelMap i j f g h) := by
  apply IsBaseChange.of_left_exact L (kernelMap i j f g h) i j
    (f := f.ker.subtype) (g := f) (f' := g.ker.subtype) (g' := g)
  · rfl
  · exact h
  · exact hi
  · exact hj
  · exact LinearMap.exact_subtype_ker_map f
  · exact f.ker.injective_subtype
  · exact LinearMap.exact_subtype_ker_map g
  · exact g.ker.injective_subtype

def quotientMap (i : M →ₗ[K] M') (p : Submodule K M) (q : Submodule L M')
    (h : ∀ x ∈ p, i x ∈ q) : (M ⧸ p) →ₗ[K] (M' ⧸ q) :=
  p.mapQ (q.restrictScalars K) i (fun x hx => h x hx)

lemma quotient_baseChange (i : M →ₗ[K] M') (p : Submodule K M) (q : Submodule L M')
    (h : ∀ x ∈ p, i x ∈ q) (hi : IsBaseChange L i)
    (hp : IsBaseChange L (subspaceMap i p q h)) :
    IsBaseChange L (quotientMap i p q h) := by
  apply IsBaseChange.of_right_exact L (subspaceMap i p q h) i (quotientMap i p q h)
    (f := p.subtype) (g := p.mkQ) (f' := q.subtype) (g' := q.mkQ)
  · rfl
  · rfl
  · exact hp
  · exact hi
  · exact LinearMap.exact_subtype_mkQ p
  · exact p.mkQ_surjective
  · exact LinearMap.exact_subtype_mkQ q
  · exact q.mkQ_surjective

def rangeMap (i : M →ₗ[K] M') (j : N →ₗ[K] N')
    (f : M →ₗ[K] N) (g : M' →ₗ[L] N')
    (h : j.comp f = (g.restrictScalars K).comp i) : f.range →ₗ[K] g.range :=
  subspaceMap j _ _ (by
    rintro y ⟨x, rfl⟩
    exact ⟨i x, (LinearMap.congr_fun h x).symm⟩)

lemma range_baseChange (i : M →ₗ[K] M') (j : N →ₗ[K] N')
    (f : M →ₗ[K] N) (g : M' →ₗ[L] N')
    (h : j.comp f = (g.restrictScalars K).comp i)
    (hi : IsBaseChange L i) (hj : IsBaseChange L j) :
    IsBaseChange L (rangeMap i j f g h) := by
  apply IsBaseChange.of_right_exact L (kernelMap i j f g h) i (rangeMap i j f g h)
    (f := f.ker.subtype) (g := f.rangeRestrict)
    (f' := g.ker.subtype) (g' := g.rangeRestrict)
  · rfl
  · ext x
    exact LinearMap.congr_fun h x
  · exact kernel_baseChange i j f g h hi hj
  · exact hi
  · rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  · exact f.surjective_rangeRestrict
  · rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  · exact g.surjective_rangeRestrict
end
end HodgeLean.Foundations.Parabolic

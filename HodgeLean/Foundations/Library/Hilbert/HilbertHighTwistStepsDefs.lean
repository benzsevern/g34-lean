module

public import HodgeLean.Foundations.Library.Hilbert.HilbertProjectiveChartsDefs

/-! # The homogeneous ideal of an ideal sheaf on the standard charts (H-hilb U9)

For an ideal sheaf `K` on the family `Z ⊂ A ×_S H` and an affine open `U` of `H`, `chartKIdeal` is
the ideal of `Γ(H, U)[x₀, …, x_d]` spanned by the homogeneous polynomials whose chart images
`ψ i f` (`chartRingHom`) die on the closed subscheme of `K` over every chart `W i`
(`chartOpen`): the saturated homogeneous ideal of `V(K) ⊂ Z_U ⊂ ℙᵈ_U`. It is the ideal `J'` of the
high-twist generation statement `chartIdeal_highTwist_generate`. It is homogeneous
(`chartKIdeal_isHomogeneous`), contains `chartIdeal` (`chartIdeal_le_chartKIdeal`), and every
element dies on `V(K)` over every chart (`subschemeι_app_chartRingHom_of_mem_chartKIdeal`).
`chartOverlapCompatible` records the compatibility of the chart maps on overlaps of the charts.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

variable {S A H : Scheme.{0}} (p : A ⟶ S) [IsProjective p] (h : H ⟶ S)
  (Z : (pullback p h).IdealSheafData) (K : Z.subscheme.IdealSheafData) (U : H.affineOpens)

/-- The homogeneous ideal of `V(K) ⊂ Z_U ⊂ ℙᵈ_U` read on the standard charts: spanned by the
homogeneous polynomials `f` whose chart images `ψ i f` restrict to zero on the closed subscheme of
`K` over every chart `W i`. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), §II.5, Prop. 5.15
and Ex. 5.10 (the saturated homogeneous ideal `Γ_*(I)` of a closed subscheme of `ℙⁿ_A`) (citation
not checked against the text). -/
def chartKIdeal : Ideal (MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) :=
  Ideal.span {f | SetLike.IsHomogeneousElem
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) f ∧
    ∀ i, (K.subschemeι.app (chartOpen p h Z U i)).hom (chartRingHom p h Z U i f) = 0}

theorem chartKIdeal_isHomogeneous :
    (chartKIdeal p h Z K U).IsHomogeneous
      (homogeneousSubmodule (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U)) :=
  Ideal.homogeneous_span _ _ fun _ hf => hf.1

/-- `chartIdeal ≤ chartKIdeal`: a homogeneous polynomial killed on every chart is killed on `V(K)`
over every chart. -/
theorem chartIdeal_le_chartKIdeal : chartIdeal p h Z U ≤ chartKIdeal p h Z K U :=
  Ideal.span_mono fun f hf => ⟨hf.1, fun i => by rw [hf.2 i, map_zero]⟩

/-- Every element of `chartKIdeal` dies on `V(K)` over every chart. -/
theorem subschemeι_app_chartRingHom_of_mem_chartKIdeal
    (i : Fin ((chartPresentation p).ambientDimension + 1))
    (f : MvPolynomial (Fin ((chartPresentation p).ambientDimension + 1)) Γ(H, U))
    (hf : f ∈ chartKIdeal p h Z K U) :
    (K.subschemeι.app (chartOpen p h Z U i)).hom (chartRingHom p h Z U i f) = 0 := by
  have hle : chartKIdeal p h Z K U ≤
      RingHom.ker ((K.subschemeι.app (chartOpen p h Z U i)).hom.comp (chartRingHom p h Z U i)) :=
    Ideal.span_le.mpr fun g hg => (RingHom.mem_ker).mpr (hg.2 i)
  exact (RingHom.mem_ker).mp (hle hf)

/-- Chart compatibility on overlaps: for all `i j`, the basic open of `ψ j (x_i) = x_i / x_j` in the
chart `W j` lies in `W i`, and on it `x_k / x_j = (x_k / x_i) · (x_i / x_j)` for every `k`. Source:
Hartshorne, Algebraic Geometry, GTM 52 (1977), §II.2, Prop. 2.5(b) and §II.7 (on
`D₊(x_i) ∩ D₊(x_j)`, the coordinate rings of the standard charts are the localizations at
`x_i / x_j` and `x_j / x_i`, related by `x_k / x_j = (x_k / x_i)(x_i / x_j)`) (citation not checked
against the text). -/
def chartOverlapCompatible : Prop :=
  ∀ i j, ∃ hle : Z.subscheme.basicOpen (chartRingHom p h Z U j (X i)) ≤ chartOpen p h Z U i,
    ∀ k, (Z.subscheme.presheaf.map (homOfLE (Z.subscheme.basicOpen_le _)).op).hom
        (chartRingHom p h Z U j (X k)) =
      (Z.subscheme.presheaf.map (homOfLE hle).op).hom (chartRingHom p h Z U i (X k)) *
        (Z.subscheme.presheaf.map (homOfLE (Z.subscheme.basicOpen_le _)).op).hom
          (chartRingHom p h Z U j (X i))

end HodgeLean.Foundations.Library.Hilbert

module

public import HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldInputsProofs

/-! # Two general inputs of the analytic generator of a Weil structure

Two fields of `WeilAnalyticGenerator.AnalyticGenerator` for the generator of a Weil structure do
not follow in one step from main. Each is stated here for every complex FLT polarised abelian
scheme `X` (and every endomorphism), with nothing specific to Weil structures; both bodies are
filled in `WeilAnalyticGeneratorFieldInputsProofs`:

* `exists_tangentComparison`: the dual-number points of `X` at the origin
  (`CerednikDrinfeld.QM.IsTangentVector`, the parameter space of `WeilStructure.act_trace`) are
  parametrized by the analytic Lie algebra `ℂ^dim` of the exponential: injectively, onto, additively
  for the group law and compatibly with scaling, so that every endomorphism over the base acts on
  them through its Lie action. It supplies the fields `trace_zero` and `dim_eq`.
* `rosatiLineComparison_of_iso`: an algebraic isomorphism between the Rosati lines
  `rosatiSecondLine X a` and `rosatiFirstLine X b` on `X ×_ℂ X` gives an
  `AnalyticLineComparison` (the product is integral, smooth and projective, the two pulled-back
  Mumford bundles are lines, and the isomorphism analytifies). It supplies the field `rosati`.

Claimed: the two implications above. Not claimed: any statement over a base other than `Spec ℂ`,
a comparison of the full tangent bundle, or the converse of the line comparison (that is
`AnalyticLineComparison.nonempty_iso`, which needs GAGA).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open NeronModelInfra GoodReductionJacobian TopologicalSpace
open CerednikDrinfeld.QM
open HodgeLean.Foundations
open HodgeLean.Foundations.Library.Analytic

namespace HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldInputs

open WeilAnalyticGenerator

/-- The dual-number points at the origin of a complex polarised abelian scheme are the analytic Lie
algebra of its exponential, and every endomorphism over the base acts on them through its Lie
action. Source: Mumford, *Abelian Varieties*, 2nd ed. (1974), §4 and §1 (the tangent space at the
origin is the Lie algebra, and `exp` is a local isomorphism at `0`; citation not checked against the
text); Hartshorne, *Algebraic Geometry* (1977), II Ex. 2.8 (dual-number points are tangent vectors;
citation not checked against the text). -/
theorem exists_tangentComparison {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) :
    ∃ τ : (Fin (dim (Over.mk X.f).left) → ℂ) → SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f,
      Function.Injective τ ∧
      (∀ P, P ∈ Set.range τ ↔ IsTangentVector X.L ℂ (RingHom.id ℂ) P) ∧
      (∀ v w, τ (v + w) = X.L.mul (tangentBase ℂ (RingHom.id ℂ)) (τ v) (τ w)) ∧
      (∀ (c : ℂ) v, (τ (c • v)).1 = tangentScale ℂ c ≫ (τ v).1) ∧
      ∀ (e : X.A ⟶ X.A) (he : e ≫ X.f = X.f)
        (A : (Fin (dim (Over.mk X.f).left) → ℂ) →ₗ[ℂ] (Fin (dim (Over.mk X.f).left) → ℂ)),
        (letI := X.L.grpObjOverMk
          ∀ v, Point.map (Over.homMk e he : Over.mk X.f ⟶ Over.mk X.f)
              (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) v).toMul =
            (complexExponential (Over.mk X.f) (dim (Over.mk X.f).left) (A v)).toMul) →
        ∀ v, τ (A v) = pushPt e he (τ v) :=
  WeilAnalyticGeneratorFieldInputsProofs.exists_tangentComparison_aux X

example {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) :
    ∃ τ : (Fin (dim (Over.mk X.f).left) → ℂ) → SchemeHomOver (tangentBase ℂ (RingHom.id ℂ)) X.f,
      Function.Injective τ :=
  (exists_tangentComparison X).imp fun _ h ↦ h.1

/-- An algebraic isomorphism between the two Rosati lines of a pair of endomorphisms of a complex
polarised abelian scheme analytifies. Source: Serre, *Géométrie algébrique et géométrie analytique*,
Ann. Inst. Fourier 6 (1956), §3, no. 9 (analytification is a functor on coherent sheaves; citation
not checked against the text); Mumford, *Abelian Varieties*, 2nd ed. (1974), §8 (the Mumford bundle
is a line bundle; citation not checked against the text). -/
theorem rosatiLineComparison_of_iso {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ)
    (a b : Over.mk X.f ⟶ Over.mk X.f) (h : Nonempty (rosatiSecondLine X a ≅ rosatiFirstLine X b)) :
    Nonempty (AnalyticLineComparison (Over.mk (pullback.fst X.f X.f ≫ X.f))
      (rosatiSecondLine X a) (rosatiFirstLine X b)) :=
  WeilAnalyticGeneratorFieldInputsProofs.rosatiLineComparison_of_iso_aux X a b h

example {g d n : ℕ} (X : PolarisedAbelianScheme g d n ℂ) (a b : Over.mk X.f ⟶ Over.mk X.f)
    (h : Nonempty (rosatiSecondLine X a ≅ rosatiFirstLine X b)) (G : GAGALineGlobalSectionSurjectivity) :
    Nonempty (rosatiSecondLine X a ≅ rosatiFirstLine X b) :=
  (Classical.choice (rosatiLineComparison_of_iso X a b h)).nonempty_iso G

end HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldInputs

#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldInputs.exists_tangentComparison
#print axioms HodgeLean.Foundations.Library.Families.WeilAnalyticGeneratorFieldInputs.rosatiLineComparison_of_iso

module

public import HodgeLean.Foundations.Library.Cosimplicial.EilenbergZilberModelEquations
public import HodgeLean.Foundations.Motives.CorrespondenceUpNatTensorSigns

/-! Naturality requirements for the two acyclic-models homotopies. -/

@[expose] public section

open CategoryTheory HomologicalComplex

namespace HodgeLean.Foundations.Library.Cosimplicial

universe u

/-- Natural diagonal operators vanishing on the standard vertex have natural
null homotopies.
Source: Weibel, *An Introduction to Homological Algebra* (1994), §8.5.1
(checked against source; standard simplex model formulation). -/
def DiagonalNullHomotopies (k : Type u) [Field k] : Prop :=
  ∀ (A : ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q],
      simplexModelComplex k (P × Q) ⟶ simplexModelComplex k (P × Q)),
    (∀ (P Q P' Q' : Type) [PartialOrder P] [PartialOrder Q]
        [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q'),
      simplexModelChainMap (OrderHom.prodMap f g) ≫ A P' Q' =
        A P Q ≫ simplexModelChainMap (OrderHom.prodMap f g)) →
    (A (Fin 1) (Fin 1)).f 0 = 0 →
    ∃ h : ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q], Homotopy (A P Q) 0,
      ∀ (P Q P' Q' : Type) [PartialOrder P] [PartialOrder Q]
        [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q') (i j : ℕ),
        (simplexModelChainMap (OrderHom.prodMap f g)).f i ≫ (h P' Q').hom i j =
          (h P Q).hom i j ≫ (simplexModelChainMap (OrderHom.prodMap f g)).f j

/-- Natural operators on total tensor chains vanishing on the standard vertex
pair have natural null homotopies.
Source: Weibel, *An Introduction to Homological Algebra* (1994), §8.5.1
(checked against source; standard simplex model formulation). -/
def TensorNullHomotopies (k : Type u) [Field k] : Prop :=
  ∀ (A : ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q],
      tensorObj (simplexModelComplex k P) (simplexModelComplex k Q) ⟶
        tensorObj (simplexModelComplex k P) (simplexModelComplex k Q)),
    (∀ (P Q P' Q' : Type) [PartialOrder P] [PartialOrder Q]
        [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q'),
      simplexModelTensorMap f g ≫ A P' Q' = A P Q ≫ simplexModelTensorMap f g) →
    (A (Fin 1) (Fin 1)).f 0 = 0 →
    ∃ h : ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q], Homotopy (A P Q) 0,
      ∀ (P Q P' Q' : Type) [PartialOrder P] [PartialOrder Q]
        [PartialOrder P'] [PartialOrder Q'] (f : P →o P') (g : Q →o Q') (i j : ℕ),
        (simplexModelTensorMap (k := k) f g).f i ≫ (h P' Q').hom i j =
          (h P Q).hom i j ≫ (simplexModelTensorMap (k := k) f g).f j

#print axioms DiagonalNullHomotopies
#print axioms TensorNullHomotopies

end HodgeLean.Foundations.Library.Cosimplicial

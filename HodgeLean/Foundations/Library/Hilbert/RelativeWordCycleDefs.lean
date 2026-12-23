module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.RelativeCycleIncidence
public import HodgeLean.Foundations.Library.Hilbert.EffectiveCycleWordProductDefs

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeLean.Foundations.Library.Hilbert

universe u

/-- An integral closed subscheme of the specified codimension, with its embedding.
Source: Fulton, Intersection Theory, §1.3, cycles of integral subvarieties. -/
structure RelativeWordCycleComponent (X : Scheme.{u}) (d : ℕ) where
  source : Scheme.{u}
  [integral : IsIntegral source]
  embedding : source ⟶ X
  [closedImmersion : IsClosedImmersion embedding]
  codim : Order.coheight (embedding (genericPoint source)) = d

example {X : Scheme.{u}} {d : ℕ} (C : RelativeWordCycleComponent X d) :
    Scheme.{u} := C.source

/-- The image in the ambient fibre of the generic point of the integral subscheme.
Source: Fulton, Intersection Theory, §1.3. -/
noncomputable def RelativeWordCycleComponent.point
    {X : Scheme.{u}} {d : ℕ} (C : RelativeWordCycleComponent X d) :
    {x : X // Order.coheight x = d} :=
  letI := C.integral
  ⟨C.embedding (genericPoint C.source), C.codim⟩

example {X : Scheme.{u}} {d : ℕ} (C : RelativeWordCycleComponent X d) :
    Order.coheight C.point.val = d := C.point.property

/-- The fundamental cycle of an integral closed subscheme has coefficient one.
Source: Fulton, Intersection Theory, §1.5, generic length of an integral subscheme. -/
noncomputable def RelativeWordCycleComponent.cycle
    {X : Scheme.{u}} {d : ℕ} (C : RelativeWordCycleComponent X d) :
    codimensionCycleSubgroup X d :=
  codimensionCycleSubgroup.single C.point.val C.point.property 1

example {X : Scheme.{u}} {d : ℕ} (C : RelativeWordCycleComponent X d) :
    C.cycle = codimensionCycleSubgroup.single C.point.val C.point.property 1 := rfl

/-- The cycle of an ordered tuple on a common fibre, retaining repeated components.
Source: Fulton, Intersection Theory, §1.3, addition in the cycle group. -/
noncomputable def relativeWordCycle
    {M ι : Type*} {X : M → Scheme.{u}} {d : M → ℕ} {A : ι → M → Type*}
    (component : ∀ i m, A i m → RelativeWordCycleComponent (X m) (d m))
    {P : List ι → Type*} (cover : ∀ w, P w → Σ m, WordProductFibre A m w)
    (w : List ι) (p : P w) :
    codimensionCycleSubgroup (X (cover w p).1) (d (cover w p).1) :=
  wordProductLabel (fun i m a ↦ (component i m a).cycle) (cover w p).1 w (cover w p).2

example {M ι : Type*} {X : M → Scheme.{u}} {d : M → ℕ} {A : ι → M → Type*}
    (component : ∀ i m, A i m → RelativeWordCycleComponent (X m) (d m))
    {P : List ι → Type*} (cover : ∀ w, P w → Σ m, WordProductFibre A m w)
    (p : P []) : relativeWordCycle component cover [] p = 0 := rfl

end HodgeLean.Foundations.Library.Hilbert

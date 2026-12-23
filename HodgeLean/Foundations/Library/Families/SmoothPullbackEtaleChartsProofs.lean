module

public import HodgeLean.Foundations.Library.Families.SmoothPullbackEtaleFactorization
public import HodgeLean.Foundations.Library.Families.SmoothPullbackEtaleSheets
public import HodgeLean.Foundations.Library.Families.SmoothPullbackEtaleInverse

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HodgeLean.Foundations.Analytic
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

theorem smoothPullback_etaleCharts_aux
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace E B] [IsManifold 𝓘(ℂ, E) ω B]
    {X M : Over (Spec ↧ℂ)} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType M.hom] [QuasiCompact M.hom] [IsSeparated M.hom]
    (p : X ⟶ M) (q : B → ComplexPoint M) (b₀ : B) (W : M.left.Opens) (r : ℕ) :
    HasEtaleChartsAfterPullback (E := E) p q b₀ W r := by
  classical
  intro hq hb hr
  let U : Opens B := ⟨q ⁻¹' Point.overOpen W, (Point.isOpen_overOpen W).preimage hq.1⟩
  let qU : U → ComplexPoint M := fun b ↦ q b.val
  have hval : an_IsHom (an_manifoldSpace E (↥U)) (an_manifoldSpace E B) Subtype.val :=
    (an_manifold_isHom_iff _).2 contMDiff_subtype_val
  have hqU : an_IsHom (an_manifoldSpace E (↥U)) (f4_analytification M) qU :=
    anrem_isHom_comp _ _ _ hval hq
  have hfactor (x : AnalyticPullback p qU) :
      ∃ (V : X.left.Opens) (_ : x.val.2 ∈ Point.overOpen V)
        (coord : Fin r → Γ(X.left, V)), IsEtaleCoordinateChart p W V coord := by
    have hx : p.left x.val.2.underlying ∈ W := by
      change (Point.map p x.val.2).underlying ∈ W
      rw [x.property]
      exact x.val.1.property
    exact exists_etaleCoordinateChart p W r hr x.val.2.underlying hx
  choose V hx coord hcoord using hfactor
  choose d hd hvalue using fun x ↦
    exists_topologicalSheet_of_etaleCoordinateChart p qU hqU.1 W (V x) (coord x) (hcoord x) x (hx x)
  let C : ChartInput E p qU r :=
    { sheet := d
      mem_source := hd
      over_base := fun i y hy ↦ congrArg Prod.fst (hvalue i y hy).2
      coordinateOpen := V
      coordinate := coord
      mem_coordinateOpen := fun i y hy ↦ (hvalue i y hy).1
      coordinate_eq := fun i y hy j ↦
        congrArg (fun z : U × (Fin r → ℂ) ↦ z.2 j) (hvalue i y hy).2
      inverse_holomorphic := fun i ↦
        inverse_isHom_of_etaleCoordinateChart hqU (hcoord i) (d i) (hvalue i) }
  exact ⟨U, hb, fun b ↦ b.property, C, hcoord⟩

#print axioms smoothPullback_etaleCharts_aux

end HodgeLean.Foundations.Library.Families.SmoothPullbackAtlas

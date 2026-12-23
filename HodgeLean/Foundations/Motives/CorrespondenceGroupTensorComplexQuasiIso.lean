module

public import HodgeLean.Foundations.Motives.CorrespondenceGroupTensorBicomplexMap
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveTensorQuasiIso

@[expose] public section

noncomputable section
open CategoryTheory HomologicalComplex
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Integer tensor maps of nonnegative termwise injective complexes preserve quasi-isomorphisms. -/
theorem additiveGroupTensorComplexMap_quasiIso
    {K L K' L' : CochainComplex AddCommGrpCat.{0} ℕ}
    [∀ n, Injective (K.X n)] [∀ n, Injective (L.X n)]
    [∀ n, Injective (K'.X n)] [∀ n, Injective (L'.X n)]
    (f : K ⟶ K') (g : L ⟶ L') [QuasiIso f] [QuasiIso g] :
    QuasiIso (HomologicalComplex₂.total.map (additiveGroupTensorBicomplexMap f g) (.up ℕ)) :=
  tensorComplexMap_quasiIso_of_injective additiveGroupTensorBifunctor f g

end HodgeLean.Foundations.Motives

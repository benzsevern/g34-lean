module

public import HodgeLean.Foundations.Library.Families.RingedPullbackFrameProofs

/-! # Coordinates of pulled-back sections in pulled-back frames: general statement

The sheaf-theoretic step of R2(a):
* R2(a)(i) `localSheafFrameCoordinate_pullbackFrame`: for a morphism of ringed spaces `(f, φ)`, a
  frame `e` of `M` on `U` and a section `m` of `M` on `V ≤ U`, the coordinate of the pullback of `m`
  (the unit of the pullback-pushforward adjunction) in the pulled-back frame `pullbackFrame f φ U e`
  is `φ` of the coordinate of `m` in `e`.
Claimed: implication from the hypotheses to the conclusion for every continuous map of topological
spaces and every morphism of ring sheaves along it. Not claimed: anything about sections that are not
pullbacks of sections.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace
open HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback

namespace HodgeLean.Foundations.Library.Families.RingedPullbackFrame

/-- R2(a)(i). In the pullback of a frame along a morphism of ringed spaces `(f, φ)`, the coordinate
of the pullback (adjunction unit) of a section `m` on `V ≤ U` is `φ` of the coordinate of `m`:
pullback is a functor of modules over the pulled-back structure sheaf and sends the unit section `1`
of `𝒪_U` to `1`.
Source: Stacks Project, Tag 01BH and Tag 0094 (pullback of modules and of sections along a morphism
of ringed spaces; `f^* 𝒪_U = 𝒪_{f⁻¹U}` sends `1` to `1`), citation not checked against the text. -/
theorem localSheafFrameCoordinate_pullbackFrame {T S : TopCat.{u}} (f : T ⟶ S)
    {A : TopCat.Sheaf RingCat.{u} S} {B : TopCat.Sheaf RingCat.{u} T}
    (φ : A ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj B)
    {U : Opens S} {M : SheafOfModules.{u} A} (e : M.over U ≅ SheafOfModules.unit (A.over U))
    (V : Opens S) (hV : V ≤ U) (m : M.val.obj (op V)) :
    localSheafFrameCoordinate (pullbackFrame f φ U e) ((Opens.map f).obj V)
        ((Opens.map f).monotone hV)
        ((((SheafOfModules.pullbackPushforwardAdjunction.{u} φ).unit.app M).val.app (op V)) m) =
      φ.hom.app (op V) (localSheafFrameCoordinate e V hV m) :=
  RingedPullbackFrameProofs.localSheafFrameCoordinate_pullbackFrame_aux f φ e V hV m

example {S : TopCat.{u}} (V : Opens S) : (Opens.map (𝟙 S)).obj V = V := rfl

end HodgeLean.Foundations.Library.Families.RingedPullbackFrame

end

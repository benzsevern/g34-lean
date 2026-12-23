module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreProofs

/-! Implication from named vertical monodromy agreement to a comparison of the
printed compact surface with the fibre of the filled total, over the sphere and
with its deck maps. The local wrappers compare the transport square, the
printed power chart, and the loop ranges used in the patch. -/

public section

noncomputable section

open Set Topology HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

open MarkedFullBaseGlobalSheet (centreCover centreInfinity includeCentre sheetSubgroup)
open MarkedFullBaseChart (position)
open MarkedFullBaseCentredChart (CentredParameters)
open MarkedMovingDiscFill (DiscSheets discSheetProjection discModelPoint discModelPoint_projects)

local notation "B" => boundary_punctured 17

/-- The closure of the endpoint graph is the graph of a homeomorphism of the filled fibres.
Source: the degree-two power-disc model and `compact_total_overlap` at the added centres. -/
theorem printedCompactFibre_graph_homeomorph
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    (∀ x y, (x, y) ∈ closure (printedFibrePathGraph h b) ↔ printedCompactFibreMap h b x = y) ∧
    IsHomeomorph (printedCompactFibreMap h b) :=
  printedCompactFibre_graph_homeomorph_aux hcover h b

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) :
    (∀ x y, (x, y) ∈ closure (printedFibrePathGraph h b) ↔ printedCompactFibreMap h b x = y) ∧
    IsHomeomorph (printedCompactFibreMap h b) :=
  printedCompactFibre_graph_homeomorph hcover h b

/-- The comparison commutes with the literal sphere projections.
Source: the endpoint equation for `IsCoveringMap.monodromy` and `compact_total_continuous`. -/
theorem printedCompactFibre_sphere
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (x : (centreCover b).C) :
    (baseMap (printedCompactFibreMap h b x).val).2 = (centreCover b).map x :=
  printedCompactFibre_sphere_aux hcover h b x

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (x : (centreCover b).C) :
    (baseMap (printedCompactFibreMap h b x).val).2 = (centreCover b).map x :=
  printedCompactFibre_sphere hcover h b x

/-- Matching the named loop labels makes the comparison intertwine the printed deck maps.
Source: `printedCompactDeck`, path prefixing, and extension from the punctured graph. -/
theorem printedCompactFibre_deck
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B)
    (g : PrintedReflectionGroup) (x : (centreCover b).C) :
    printedCompactDeck g (printedCompactFibreMap h b x).val =
      (printedCompactFibreMap h b (g • x)).val :=
  printedCompactFibre_deck_aux hcover h b g x

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B)
    (g : PrintedReflectionGroup) (x : (centreCover b).C) :
    printedCompactDeck g (printedCompactFibreMap h b x).val =
      (printedCompactFibreMap h b (g • x)).val :=
  printedCompactFibre_deck hcover h b g x

/-- Transport the full reference sheet orbit along the infinity section.
Source: Hatcher, Algebraic Topology, §1.3, Proposition 1.37, and `referenceSectionQuotientMap_surjective`. -/
theorem vertical_orbit_exhaustion
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (b : B) (s : (centreCover b).puncturedBase)
    (y : MarkedFullBaseGlobalSheet.Total)
    (hy : MarkedFullBaseGlobalSheet.projection y = includeCentre b s) :
    ∃ p : Path.Homotopic.Quotient (centreInfinity b) s,
      PathSubgroupCover.sheet sheetSubgroup ((infinityPath b).trans (p.map (includeCentre b))) = y :=
  vertical_orbit_exhaustion_aux hcover b s y hy

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (b : B) (s : (centreCover b).puncturedBase)
    (y : MarkedFullBaseGlobalSheet.Total)
    (hy : MarkedFullBaseGlobalSheet.projection y = includeCentre b s) :
    ∃ p : Path.Homotopic.Quotient (centreInfinity b) s,
      PathSubgroupCover.sheet sheetSubgroup ((infinityPath b).trans (p.map (includeCentre b))) = y :=
  vertical_orbit_exhaustion hcover b s y hy

/-- Identify the full based subgroup in the moving-disc product.
Source: The centred motion fixing infinity and G34 v1.5, Section 9, order-two branch inertia. -/
theorem moving_disc_full_loop_range
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement)
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j) :
    (FundamentalGroup.mapOfEq (discSheetProjection x) (discModelPoint_projects x)).range =
      (FundamentalGroup.map (PowerDisc.puncturedProjection _ (k := 2) (by decide))
        (discModelPoint x)).range :=
  moving_disc_full_loop_range_aux hcover h c hR hsep b j x

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement)
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j)
    [LocallyPathConnectedSpace (pathComponent x)]
    [PathConnectedSpace (pathComponent b × PowerDisc.Punctured)]
    [LocallyPathConnectedSpace (pathComponent b × PowerDisc.Punctured)]
    (hcomponent : IsCoveringMap (discSheetProjection x)) :
    ∃ e : (pathComponent b × PowerDisc.Punctured) ≃ₜ pathComponent x,
      e (discModelPoint x) = ⟨x, Joined.refl x⟩ ∧
      ∀ w, discSheetProjection x (e w) = PowerDisc.puncturedProjection _ (k := 2) (by decide) w :=
  MarkedMovingDiscFill.moving_disc_sheet_comparison c hR hsep b j x hcomponent
    (moving_disc_full_loop_range hcover h c hR hsep b j x)

/-- At the branch values the closure relation has a unique partner in each direction.
Source: Forster, Lectures on Riemann Surfaces, §§2 and 4, and `compact_total_overlap`. -/
theorem extend_vertical_comparison_at_centres
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20) :
    (∀ x : (centreCover b).C, (centreCover b).map x = (centreCover b).branch j →
      ∃! y : CompactFibre b, (x, y) ∈ closure (printedFibrePathGraph h b)) ∧
    (∀ y : CompactFibre b, (baseMap y.val).2 = (centreCover b).branch j →
      ∃! x : (centreCover b).C, (x, y) ∈ closure (printedFibrePathGraph h b)) :=
  extend_vertical_comparison_at_centres_aux hcover h b j

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement) (b : B) (j : Fin 20) :
    (∀ x : (centreCover b).C, (centreCover b).map x = (centreCover b).branch j →
      ∃! y : CompactFibre b, (x, y) ∈ closure (printedFibrePathGraph h b)) ∧
    (∀ y : CompactFibre b, (baseMap y.val).2 = (centreCover b).branch j →
      ∃! x : (centreCover b).C, (x, y) ∈ closure (printedFibrePathGraph h b)) :=
  extend_vertical_comparison_at_centres hcover h b j

namespace MarkedCompactFibrePatchProofs

/-- Construct one square chart in the fixed-parameter moving coordinate.
Source: `centre_branch_affine_square_coordinate` and the centred sphere homeomorphism.
Consumer: `moving_disc_printed_power_chart_aux`. -/
theorem moving_disc_unbased_square_chart
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (u : pathComponent b) :
    let D := centreCover u.val.val
    let f := MarkedCompactFibrePatchProofs.moving_disc_printed_base c hR hsep b j u
    ∃ (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1)
      (chart : C(PowerDisc.Punctured, D.puncturedSurface)),
      Function.Injective chart ∧
      ∀ t, D.puncturedMap (chart t) =
        f (LocalPowerStabilizer.scaledPower a ha ha₁ 2 (by decide) t) :=
  moving_disc_unbased_square_chart_aux c hR hsep b j u

/-- Transport an injective chart to a specified point over the same base value.
Source: the continuous deck action and the fibre-orbit property of `GaloisCurveCover`.
Consumer: `moving_disc_printed_power_chart_aux`. -/
theorem deck_translate_punctured_chart
    {G : Type} [Group G] {r : ℕ} (D : GaloisCurveCover G r)
    {U : Type*} [TopologicalSpace U] (chart : C(U, D.puncturedSurface))
    (hinj : Function.Injective chart) (t : U) (v : D.puncturedSurface)
    (hv : D.puncturedMap v = D.puncturedMap (chart t)) :
    ∃ chart' : C(U, D.puncturedSurface), Function.Injective chart' ∧
      (∀ u, D.puncturedMap (chart' u) = D.puncturedMap (chart u)) ∧ chart' t = v :=
  deck_translate_punctured_chart_aux D chart hinj t v hv

example {G : Type} [Group G] {r : ℕ} (D : GaloisCurveCover G r)
    {U : Type*} [TopologicalSpace U] (chart : C(U, D.puncturedSurface))
    (hinj : Function.Injective chart) (t : U) (v : D.puncturedSurface)
    (hv : D.puncturedMap v = D.puncturedMap (chart t)) (hne : v ≠ chart t) :
    ∃ chart' : C(U, D.puncturedSurface), chart' t ≠ chart t ∧
      D.puncturedMap (chart' t) = D.puncturedMap (chart t) := by
  obtain ⟨chart', _, hproj, hmark⟩ := deck_translate_punctured_chart D chart hinj t v hv
  exact ⟨chart', fun h ↦ hne (hmark.symm.trans h), hproj t⟩

end MarkedCompactFibrePatchProofs

namespace MarkedCompactFibreProofs

/-- Transport the based loop comparison along the access path.
Source: `product_path_transport_square_aux`. -/
theorem product_path_transport_square {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {a : X} {i s : Y}
    (q : Path.Homotopic.Quotient a a) (t : Path.Homotopic.Quotient i s) :
    (Path.Homotopic.prod (.refl a) t).trans (Path.Homotopic.prod q (.refl s)) =
      (Path.Homotopic.prod q (.refl i)).trans (Path.Homotopic.prod (.refl a) t) :=
  product_path_transport_square_aux q t

/-- Transport the based loop comparison along the access path.
Source: `covering_monodromy_fixed_by_transport_square_aux`. -/
theorem covering_monodromy_fixed_by_transport_square
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (hp : IsCoveringMap p) {a b : X}
    (d : Path.Homotopic.Quotient a b)
    (qa : Path.Homotopic.Quotient a a) (qb : Path.Homotopic.Quotient b b)
    (hsquare : d.trans qb = qa.trans d) (w : p ⁻¹' {a})
    (hw : hp.monodromy qa w = w) :
    hp.monodromy qb (hp.monodromy d w) = hp.monodromy d w :=
  covering_monodromy_fixed_by_transport_square_aux hp d qa qb hsquare w hw

/-- Global monodromy in the moving chart depends only on the disc coordinate.
Source: the centred sphere chart and the infinity-section generators of `sheetSubgroup`. -/
theorem moving_disc_stabilizer_ignores_parameter
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j)
    (l : FundamentalGroup _ (PowerDisc.puncturedProjection _ (k := 2) (by decide)
      (discModelPoint x))) :
    let u := PowerDisc.puncturedProjection _ (k := 2) (by decide) (discModelPoint x)
    let f := MarkedMovingDiscFill.movingDiscChart c hR hsep b j
    let w : MarkedFullBaseGlobalSheet.projection ⁻¹' {f u} :=
      ⟨x.val.2, x.property.trans (congrArg f (discModelPoint_projects x))⟩
    let vertical : C(pathComponent b × PowerDisc.Punctured, _) :=
      ⟨fun z ↦ (u.1, z.2), continuous_const.prodMk continuous_snd⟩
    (hcover.monodromy (l.toPath.map f) w).val = w.val ↔
      (hcover.monodromy ((l.toPath.map vertical).map f) w).val = w.val :=
  moving_disc_stabilizer_ignores_parameter_aux hcover c hR hsep b j x l

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j)
    (l : FundamentalGroup _ (PowerDisc.puncturedProjection _ (k := 2) (by decide)
      (discModelPoint x))) :
    let u := PowerDisc.puncturedProjection _ (k := 2) (by decide) (discModelPoint x)
    let f := MarkedMovingDiscFill.movingDiscChart c hR hsep b j
    let w : MarkedFullBaseGlobalSheet.projection ⁻¹' {f u} :=
      ⟨x.val.2, x.property.trans (congrArg f (discModelPoint_projects x))⟩
    let vertical : C(pathComponent b × PowerDisc.Punctured, _) :=
      ⟨fun z ↦ (u.1, z.2), continuous_const.prodMk continuous_snd⟩
    (hcover.monodromy (l.toPath.map f) w).val = w.val ↔
      (hcover.monodromy ((l.toPath.map vertical).map f) w).val = w.val :=
  moving_disc_stabilizer_ignores_parameter hcover c hR hsep b j x l

/-- Supply a based square chart in the actual fixed-parameter moving coordinate.
Source: `centre_branch_affine_square_coordinate` and the local inverse of the centred sphere move.
Consumer: `moving_disc_vertical_stabilizer_aux`. -/
theorem moving_disc_printed_power_chart
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (u : pathComponent b)
    (z : PowerDisc.Punctured)
    (v : (centreCover u.val.val).puncturedMap ⁻¹'
      {MarkedCompactFibrePatchProofs.moving_disc_printed_base c hR hsep b j u z}) :
    let D := centreCover u.val.val
    let C := D.puncturedMap_isQuotientCoveringMap.isCoveringMap
    let f := MarkedCompactFibrePatchProofs.moving_disc_printed_base c hR hsep b j u
    ∃ (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1)
      (chart : C(PowerDisc.Punctured, D.puncturedSurface)),
      Function.Injective chart ∧
      (∀ t, D.puncturedMap (chart t) =
        f (LocalPowerStabilizer.scaledPower a ha ha₁ 2 (by decide) t)) ∧
      ∃ (t : PowerDisc.Punctured)
        (access : Path.Homotopic.Quotient z
          (LocalPowerStabilizer.scaledPower a ha ha₁ 2 (by decide) t)),
        (C.monodromy (access.map f) v).val = chart t :=
  moving_disc_printed_power_chart_aux c hR hsep b j u z v

example
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (u : pathComponent b)
    (z : PowerDisc.Punctured)
    (v : (centreCover u.val.val).puncturedMap ⁻¹'
      {MarkedCompactFibrePatchProofs.moving_disc_printed_base c hR hsep b j u z}) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 := by
  obtain ⟨a, ha, ha₁, _⟩ := moving_disc_printed_power_chart c hR hsep b j u z v
  exact ⟨a, ha, ha₁⟩

/-- A loop in the product square model fixes the sheet exactly at even vertical winding.
Source: `LocalPowerStabilizer.based_local_power_stabilizer` and product path lifting.
Consumer: `moving_disc_vertical_stabilizer_aux`. -/
theorem product_square_stabilizer_winding
    {P : Type*} [TopologicalSpace P] (e : P × PowerDisc.Punctured)
    (l : Path.Homotopic.Quotient
      (PowerDisc.puncturedProjection P (k := 2) (by decide) e)
      (PowerDisc.puncturedProjection P (k := 2) (by decide) e)) :
    let hp := MarkedMovingDiscFill.punctured_disc_power_isCoveringMap P (k := 2) (by decide)
    (hp.monodromy l ⟨e, rfl⟩).val = e ↔
      (2 : ℤ) ∣ LocalPowerStabilizer.winding (Path.Homotopic.projRight l) :=
  product_square_stabilizer_winding_aux e l

example {P : Type*} [TopologicalSpace P] (e : P × PowerDisc.Punctured) :
    let p := PowerDisc.puncturedProjection P (k := 2) (by decide)
    let hp := MarkedMovingDiscFill.punctured_disc_power_isCoveringMap P (k := 2) (by decide)
    let l := Path.Homotopic.Quotient.refl (p e)
    (hp.monodromy l ⟨e, rfl⟩).val = e ↔
      (2 : ℤ) ∣ LocalPowerStabilizer.winding (Path.Homotopic.projRight l) :=
  product_square_stabilizer_winding e _

/-- After fixing the parameter, the global and square-disc stabilizers agree.
Source: the vertical loop labels in `PrintedFibreMonodromyAgreement` and the order-two branch model. -/
theorem moving_disc_vertical_stabilizer
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement)
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j)
    (l : FundamentalGroup _ (PowerDisc.puncturedProjection _ (k := 2) (by decide)
      (discModelPoint x))) :
    let p := PowerDisc.puncturedProjection (pathComponent b) (k := 2) (by decide)
    let hp := MarkedMovingDiscFill.punctured_disc_power_isCoveringMap
      (pathComponent b) (k := 2) (by decide)
    let u := p (discModelPoint x)
    let f := MarkedMovingDiscFill.movingDiscChart c hR hsep b j
    let w : MarkedFullBaseGlobalSheet.projection ⁻¹' {f u} :=
      ⟨x.val.2, x.property.trans (congrArg f (discModelPoint_projects x))⟩
    let vertical : C(pathComponent b × PowerDisc.Punctured, _) :=
      ⟨fun z ↦ (u.1, z.2), continuous_const.prodMk continuous_snd⟩
    (hcover.monodromy ((l.toPath.map vertical).map f) w).val = w.val ↔
      (hp.monodromy l.toPath ⟨discModelPoint x, rfl⟩).val = discModelPoint x :=
  moving_disc_vertical_stabilizer_aux hcover h c hR hsep b j x l

example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (h : PrintedFibreMonodromyAgreement)
    (c : B) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, i ≠ j → 3 * R ≤ dist (position c i) (position c j))
    (b : CentredParameters c R) (j : Fin 20) (x : DiscSheets c hR hsep b j)
    (l : FundamentalGroup _ (PowerDisc.puncturedProjection _ (k := 2) (by decide)
      (discModelPoint x))) :
    let p := PowerDisc.puncturedProjection (pathComponent b) (k := 2) (by decide)
    let hp := MarkedMovingDiscFill.punctured_disc_power_isCoveringMap
      (pathComponent b) (k := 2) (by decide)
    let u := p (discModelPoint x)
    let f := MarkedMovingDiscFill.movingDiscChart c hR hsep b j
    let w : MarkedFullBaseGlobalSheet.projection ⁻¹' {f u} :=
      ⟨x.val.2, x.property.trans (congrArg f (discModelPoint_projects x))⟩
    let vertical : C(pathComponent b × PowerDisc.Punctured, _) :=
      ⟨fun z ↦ (u.1, z.2), continuous_const.prodMk continuous_snd⟩
    (hcover.monodromy ((l.toPath.map vertical).map f) w).val = w.val ↔
      (hp.monodromy l.toPath ⟨discModelPoint x, rfl⟩).val = discModelPoint x :=
  moving_disc_vertical_stabilizer hcover h c hR hsep b j x l

end MarkedCompactFibreProofs

end HodgeLean.Foundations.Program.G34Native.MarkedCompactTotal

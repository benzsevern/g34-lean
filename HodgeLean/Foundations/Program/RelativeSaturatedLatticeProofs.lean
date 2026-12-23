module

public import HodgeLean.Foundations.Program.TorusCohomologyDescent

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program

theorem latticeLocalSystem_saturatedImage_withOperator_aux
    {B : Type*} [TopologicalSpace B] (L : b2_LatticeLocalSystem B)
    (a j : ∀ b, Module.End ℤ (L.fiber b))
    (ha : ∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
      L.transport path (a b x) = a c (L.transport path x))
    (hj : ∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
      L.transport path (j b x) = j c (L.transport path x))
    (hcomm : ∀ b x, a b (j b x) = j b (a b x)) :
    ∃ (H : b2_LatticeLocalSystem B)
      (e : ∀ b, H.fiber b ≃+ b63l_saturation (LinearMap.range (a b)))
      (J : ∀ b, Module.End ℤ (H.fiber b)),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        (e c (H.transport path x) : L.fiber c) = L.transport path (e b x : L.fiber b)) ∧
      (∀ b (x : H.fiber b), (e b (J b x) : L.fiber b) = j b (e b x : L.fiber b)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : H.fiber b),
        H.transport path (J b x) = J c (H.transport path x)) := by
  obtain ⟨H, e, htransport⟩ := latticeLocalSystem_saturatedImage L a ha
  let S (b : B) := b63l_saturation (LinearMap.range (a b))
  have preserves (b : B) (x : L.fiber b) (hx : x ∈ S b) : j b x ∈ S b := by
    obtain ⟨n, hn, y, hy⟩ := hx
    refine ⟨n, hn, j b y, ?_⟩
    rw [hcomm b y, hy, map_zsmul]
  let restricted (b : B) : Module.End ℤ (S b) :=
    ((j b).comp (S b).subtype).codRestrict (S b) (fun x ↦ preserves b x x.property)
  let J (b : B) : Module.End ℤ (H.fiber b) :=
    (e b).symm.toIntLinearEquiv.toLinearMap.comp
      ((restricted b).comp (e b).toIntLinearEquiv.toLinearMap)
  have hoperator (b : B) (x : H.fiber b) :
      (e b (J b x) : L.fiber b) = j b (e b x : L.fiber b) := by
    change (e b ((e b).symm (restricted b (e b x))) : L.fiber b) = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  refine ⟨H, e, J, htransport, hoperator, ?_⟩
  intro b c path x
  apply (e c).injective
  apply Subtype.ext
  rw [htransport path (J b x), hoperator b x, hj path, hoperator c, htransport path x]

#print axioms latticeLocalSystem_saturatedImage_withOperator_aux

end HodgeLean.Foundations.Program

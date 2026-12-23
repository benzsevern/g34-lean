module

public import HodgeLean.Foundations.Program.G34Native.AttachmentAffineCoordinates

@[expose] public section

/-! # Continuous vertex coordinates on the actual quotient -/
set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The continuous barycentric coordinate associated to one labelled vertex.
Source: Hatcher, Algebraic Topology, §2.1; affine coordinates and the quotient universal property. -/
def attachmentVertexCoordinate {G : Type} [Group G] {r : ℕ} (g : Fin r → G)
    (hprod : (List.ofFn g).prod = 1) (v : hg2_Vert g) : C(AttachmentRealization g, ℝ) := by
  classical
  exact attachmentRealizationMap (attachmentAffineDelta g hprod (fun u => if u = v then 1 else 0))

/-- Vertex coordinates distinguish the vertex labels before any separation assumption on the quotient.
Source: Hatcher, Algebraic Topology, §2.1; vertex values of barycentric interpolation. -/
theorem attachment_vertex_coordinate_vertex {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (hprod : (List.ofFn g).prod = 1) (v : hg2_Vert g) :
    attachmentVertexCoordinate g hprod v ((attachmentDelta g).vert v) = 1 ∧
      ∀ u, u ≠ v → attachmentVertexCoordinate g hprod v ((attachmentDelta g).vert u) = 0 := by
  classical
  constructor
  · change (if v = v then (1 : ℝ) else 0) = 1
    simp only [ite_true]
  · intro u hu
    change (if u = v then (1 : ℝ) else 0) = 0
    rw [if_neg hu]

#print axioms attachment_vertex_coordinate_vertex

/-- The actual quotient vertex map is injective for every product-one tuple.
Source: Hatcher, Algebraic Topology, §2.1; continuous affine coordinates separate vertex labels. -/
theorem attachment_realization_vertices_injective {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (hprod : (List.ofFn g).prod = 1) :
    Function.Injective (attachmentDelta g).vert := by
  intro v u he
  by_contra hne
  have hc := congrArg (attachmentVertexCoordinate g hprod v) he
  rw [(attachment_vertex_coordinate_vertex g hprod v).1,
    (attachment_vertex_coordinate_vertex g hprod v).2 u (Ne.symm hne)] at hc
  norm_num at hc

#print axioms attachment_realization_vertices_injective

/-- On each labelled triangle, its vertex coordinates recover every barycentric weight.
Source: Hatcher, Algebraic Topology, §2.1; distinct triangle vertices and affine interpolation. -/
theorem attachment_vertex_coordinate_triangle {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (hprod : (List.ofFn g).prod = 1) (τ : hg2_Tri G r)
    (a : StdSimplex ℝ (Fin 3)) (i : Fin 3) :
    attachmentVertexCoordinate g hprod (attachmentTriangleVertices g τ i)
      ((attachmentDelta g).tri τ a) = a.weights i := by
  classical
  change (∑ j : Fin 3, a.weights j *
    (if attachmentTriangleVertices g τ j = attachmentTriangleVertices g τ i then 1 else 0)) = _
  simp [(attachment_triangle_vertices_injective g τ).eq_iff]

#print axioms attachment_vertex_coordinate_triangle

/-- Every triangle characteristic map is injective on its entire standard simplex.
Source: Hatcher, Algebraic Topology, §2.1; barycentric coordinates distinguish points of a simplex. -/
theorem attachment_realization_triangle_injective {G : Type} [Group G] {r : ℕ}
    (g : Fin r → G) (hprod : (List.ofFn g).prod = 1) (τ : hg2_Tri G r) :
    Function.Injective ((attachmentDelta g).tri τ) := by
  intro a b he
  apply StdSimplex.ext
  apply Finsupp.ext
  intro i
  have hc := congrArg (attachmentVertexCoordinate g hprod (attachmentTriangleVertices g τ i)) he
  simpa only [attachment_vertex_coordinate_triangle] using hc

#print axioms attachment_realization_triangle_injective
end HodgeLean.Foundations.Program.G34Native

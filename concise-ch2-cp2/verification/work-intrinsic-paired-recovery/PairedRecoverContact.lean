import SignedDiagEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}


/-- Any incident comparison, transferred to the axis, reads a
    self-adjoint scalar. This uses neither an anchor nor commutation. -/
theorem prc_edge_fixed (p : Spine Q e f o) (edge : ∃ x y, Q x y) :
    ∃ s, Q e s ∧ Adjoint Q e f s s := by
  obtain ⟨x,y,h⟩ := edge
  obtain ⟨s,rs,g,_⟩ := pair_value p x y
  have hit := (pair_hit p g).mp h
  obtain ⟨t,st⟩ := adjoint_exists p rs
  have te := (st.at_unit p (p.unit_left rs)).mpr hit
  have se := p.symmetric hit
  have eq : s=t := ((p.pencil rs (fun z => z e se) t).mpr st.1).resolve_right
    (fun none => none ⟨e,se,te⟩)
  exact ⟨s,hit,eq.symm ▸ st⟩

/-- On a line with no loops the edge reading cannot be a norm.
    A square root therefore represents its opposite as a norm,
    producing a pair of incident antipodes on that very line. -/
theorem prc_contact_axis (p : Spine Q e f o) (ab : Abelian Q e f)
    (roots : ∀ a, Radial Q e a → ∃ z, Times Q e f z z a)
    (edge : ∃ x y, Q x y) (free : ∀ x, Radial Q e x → ¬ Q x x) :
    ∃ b, Radial Q e b ∧ ContactUnit Q b := by
  obtain ⟨s,hit,ss⟩ := prc_edge_fixed p edge
  obtain ⟨_,sq⟩ := roots s ss.1
  rcases script_sign_fixed_root p ab sq ss with ⟨b,_,adj,m⟩|⟨_,neg,b,_,adj,m⟩
  · exact (free b adj.radial ((pair_hit p (line_pair p adj.radial adj m)).mpr hit)).elim
  have op := Seed.moves p.incidence p.moves
  obtain ⟨c,bc⟩ := op.solve p.origin adj.radial (zero_axis p.origin)
  have rc := ((p.incidence.projective_plus p.moves _ _ _).mpr bc).2.1
  obtain ⟨_,cm⟩ := p.product rc adj.1
  have eq := op.cancel p.origin (p.right_dist bc m cm (p.times_zero_left adj.1))
    (op.commute p.origin neg)
  have cb := (pair_hit p (line_pair p rc adj (eq ▸ cm : Times Q e f c _ s))).mpr hit
  exact ⟨b,adj.radial,_,c,half_turn p,half_of_sum p bc,p.symmetric cb⟩

theorem prc_contact (p : Spine Q e f o) (ab : Abelian Q e f)
    (roots : ∀ a, Radial Q e a → ∃ z, Times Q e f z z a)
    (edge : ∃ x y, Q x y) (free : ∀ x, ¬ Q x x) :
    ∃ b, ContactUnit Q b := by
  obtain ⟨b,_,h⟩ := prc_contact_axis p ab roots edge (fun x _ => free x)
  exact ⟨b,h⟩

theorem prc_free (p : Spine Q e f o) (anc : Anchor Q e) (_ab : Abelian Q e f) :
    ∀ x, ¬ Q x x := by
  intro x loop
  obtain ⟨_,ra,xx,_⟩ := pair_value p x x
  obtain ⟨_,zero,sum⟩ := (anchor_edge p.incidence p.moves anc ra).mp ((pair_hit p xx).mp loop)
  exact norm_sum_live p (unit_square p) (diagonal_square p anc xx) p.unit sum zero

theorem prc_edge (p : Spine Q e f o) (anc : Anchor Q e) : ∃ x y, Q x y := by
  obtain ⟨_,x,_,_,_,hit⟩ := anc
  exact ⟨e,x,p.symmetric hit⟩

#print axioms prc_edge_fixed
#print axioms prc_contact_axis
#print axioms prc_contact
#print axioms prc_free
#print axioms prc_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

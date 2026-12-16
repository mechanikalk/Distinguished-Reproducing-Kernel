import NativeIntrinsicBitsEntry

/-! A slide through the unit produces two neighbors with different incidence
rows. Paired and simultaneous motions carry this test to every nonempty row.
Excluding rectangles therefore gives thinness before any return scan. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open PencilMoves (zero_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o x y t : X} {B : X → Prop}

theorem ProbeFrame.origin_pin (p : ProbeFrame K e f o) (g : PathEquation K e f o B)
    (hx : Origin (Links K) x) : x=o :=
  (p.2.1 x ⟨_,zero_axis hx,fun _ => Iff.rfl⟩).resolve_right
    (fun m => m.live (p.active g) hx)

/-- Read a contact at the marked unit by first orienting its row and then
moving the opposite argument by the paired action. -/
theorem ProbeFrame.unit_contact (p : ProbeFrame K e f o) (g : PathEquation K e f o B) :
    ∃ a, Radial (Links K) e a ∧ Links K e a := by
  obtain ⟨x,z,hit⟩ := p.1.1
  obtain ⟨y,⟨_,d,xy⟩,r⟩ := (p.motions g).1 x
  obtain ⟨v,zv⟩ := d.1 z
  have h := ((Transport.links d).edge xy zv).mp hit
  rcases p.2.1 y r with rfl|⟨_,_,m,ey⟩
  · exact False.elim ((p.origin_row g).1 _ h)
  obtain ⟨u,uv⟩ := m.2.1.2.1 v
  have hu := (m.link ey uv).mpr h
  obtain ⟨a,s⟩ := p.1.addresses g u
  obtain ⟨M,N,j,ee⟩ := pair_self K e
  exact ⟨a,s.1,links_swap ((s.2 M N e e j ee ee).mp (links_swap hu))⟩

def DifferentNeighbors (Q : X → X → Prop) (x : X) :=
  ∃ a b, Q x a ∧ Q x b ∧ ¬ SameRow Q a b

theorem ProbeFrame.unit_neighbors (p : ProbeFrame K e f o) (g : PathEquation K e f o B) :
    DifferentNeighbors (Links K) e := by
  have ho := (p.origin_row g).1
  obtain ⟨a,ra,ea⟩ := p.unit_contact g
  obtain ⟨M,m,oe⟩ := (g.productive.mp p.1.populated).slides
  obtain ⟨D,d,ef,fe⟩ := (p.motions g).2.table
  have c := Transport.links d
  obtain ⟨v,ov⟩ := d.1 o
  have oo : D o o := p.origin_pin g ((c.origin ov).mp ho) ▸ ov
  have nf : ¬ Origin (Links K) f := fun h => p.active g ((c.origin ef).mpr h)
  rcases p.2.1 a ⟨a,ra,fun _ => Iff.rfl⟩ with rfl|⟨_,_,j,ja⟩
  · exact False.elim (ho e (links_swap ea))
  have low := (j.parallel.compare nf (j.fixes ho (fun h => p.origin_pin g h)) ja).mp (m.along oe)
  have s := via_slide c ef m
  have of' : Via D M o f := ⟨o,e,oo,oe,fe⟩
  obtain ⟨b,ab⟩ := s.total a
  have high := (s.compare nf of' ab).mp low
  refine ⟨a,b,ea,links_swap ((s.along ab e (.inl rfl)).mp (links_swap ea)),?_⟩
  intro row
  have ofsame : Same (Links K) f o f := link low (link (fun t _ => row t) (flip high))
  exact ho a ((c.same fe oo fe ofsame a ra).mpr ea)

/-- The two sides can use different relations, as happens for a linked pair. -/
theorem DifferentNeighbors.move {M N : X → X → Prop}
    (left : ∀ a, ∃ b, M a b) (right : ∀ a, ∃ b, N a b)
    (edge : ∀ {a b u v}, M a u → N b v → (Q a b ↔ Q u v))
    (sy : ∀ {a b}, Q a b → Q b a) (xy : M x y) (h : DifferentNeighbors Q x) :
    DifferentNeighbors Q y := by
  obtain ⟨a,b,ha,hb,ne⟩ := h
  obtain ⟨u,au⟩ := right a
  obtain ⟨v,bv⟩ := right b
  refine ⟨u,v,(edge xy au).mp ha,(edge xy bv).mp hb,?_⟩
  intro row
  apply ne
  intro t
  obtain ⟨w,tw⟩ := left t
  exact ⟨fun k => sy ((edge tw bv).mpr (sy ((row w).mp (sy ((edge tw au).mp (sy k)))))),
    fun k => sy ((edge tw au).mpr (sy ((row w).mpr (sy ((edge tw bv).mp (sy k))))))⟩

theorem ProbeFrame.two_neighbors (p : ProbeFrame K e f o) (g : PathEquation K e f o B)
    (x : X) (hx : ∃ z, Links K x z) : ∃ a b, a≠b ∧ Links K x a ∧ Links K x b := by
  obtain ⟨z,hit⟩ := hx
  obtain ⟨y,⟨_,d,xy⟩,r⟩ := (p.motions g).1 x
  have c := (Transport.links d).flip
  rcases p.2.1 y r with rfl|⟨_,_,m,ey⟩
  · exact False.elim (((Transport.links d).origin xy).mpr (p.origin_row g).1 z hit)
  have h := (p.unit_neighbors g).move m.1.1 m.2.1.1 m.link (fun k => links_swap k) ey
  obtain ⟨a,b,ha,hb,ne⟩ := h.move c.left c.left c.edge (fun k => links_swap k) xy
  exact ⟨a,b,fun eq => ne (eq ▸ (show SameRow (Links K) a a from fun _ => Iff.rfl)),ha,hb⟩

theorem ProbeFrame.thin_of_no_box (p : ProbeFrame K e f o) (g : PathEquation K e f o B)
    (no : ¬ Box (Links K)) : Thin (Links K) := by
  intro x y row ne
  have hx : Origin (Links K) x :=
    fun t h => separation_of_neighbors no (p.two_neighbors g) x y ne row ⟨t,h⟩
  have hy : Origin (Links K) y := fun t h => hx t ((row t).mpr h)
  exact ne ((p.origin_pin g hx).trans (p.origin_pin g hy).symm)

/-- Only representatives on the marked axis need positive identification. -/
theorem AxisCover.axis_of_distinct (r : AxisCover K e o) (d : DistinctAxis (Links K) e) :
    AxisOrbit K e o := by
  refine ⟨r,?_⟩
  intro x y u v
  obtain ⟨b,rb,s⟩ := v.aligned
  have ry : Radial (Links K) e y := (d rb (fun t => (s t).symm)).symm ▸ rb
  obtain ⟨a,ra,h⟩ := Partner.aligned (pair_then (pair_back u) v)
  exact d ry h ▸ ra

theorem ProbeFrame.separated_of_distinct (p : ProbeFrame K e f o) (g : PathEquation K e f o B)
    (d : DistinctAxis (Links K) e) : OrbitSeparated K e := by
  intro x y u v close
  apply ((p.2.1.axis_of_distinct d).2 x y u v).resolve_right
  intro no
  exact u.live (p.active g) (fun z h => close (fun eq => no ⟨z,h,eq ▸ h⟩))

theorem ProbeFrame.source_of_no_box (p : ProbeFrame K e f o) (g : PathEquation K e f o B)
    (d : DistinctAxis (Links K) e) (no : ¬ Box (Links K)) : OrbitSource K e f o :=
  ⟨p,p.separated_of_distinct g d,p.thin_of_no_box g no,B,g⟩

#print axioms ProbeFrame.origin_pin
#print axioms ProbeFrame.unit_contact
#print axioms DifferentNeighbors
#print axioms ProbeFrame.unit_neighbors
#print axioms DifferentNeighbors.move
#print axioms ProbeFrame.two_neighbors
#print axioms ProbeFrame.thin_of_no_box
#print axioms AxisCover.axis_of_distinct
#print axioms ProbeFrame.separated_of_distinct
#print axioms ProbeFrame.source_of_no_box
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

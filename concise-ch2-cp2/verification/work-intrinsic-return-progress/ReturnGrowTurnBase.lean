import ReturnGrowOrient

/-! Only the transverse exchange must respect the paired tests. Ordinary label transports give the slides and reach every live probe. -/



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
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


local notation "L" => Links K

def gr_setup (K : X → X → X → Prop) (e i o : X) (D : X → X → Prop) :=
  let Q := Links K
  Origin Q o ∧ (¬ Origin Q e) ∧ AxisCover K e o ∧ Orient K e ∧
  Coupled K D ∧ D e i ∧ D o o ∧
  (∀ x, Same Q i o x ↔ Aligned Q e x) ∧
  (∀ x, Same Q e o x ↔ Aligned Q i x) ∧
  (∀ x, ∃ a, Aligned Q e a ∧ Same Q e x a) ∧
  (∃ M, Slide Q i M ∧ M o e)

theorem gr_vertical (h : gr_setup K e i o D) (x : X) :
    ∃ a b, D a b ∧ Aligned L e a ∧ Aligned L i b ∧ Same L i x b := by
  obtain ⟨_,_,_,_,c,ei,_,_,_,ad,_⟩ := h
  obtain ⟨z,zx⟩ := c.2.1 x
  obtain ⟨a,aa,za⟩ := ad z
  obtain ⟨b,ab⟩ := c.1 a
  exact ⟨a,b,ab,aa,four_aligned c.bridge ei ab aa,c.bridge.same ei zx ab za⟩

theorem gr_pin (h : gr_setup K e i o D) (hz : Origin L z) : z=o := by
  obtain ⟨_,ne,ax,_⟩ := id h
  exact (ax z ⟨_,zero_axis hz,fun _ => Iff.rfl⟩).resolve_right (fun p => p.live ne hz)

theorem gr_live (h : gr_setup K e i o D) : ¬ Origin L i := by
  obtain ⟨_,ne,_,_,c,ei,_⟩ := id h
  exact fun z => ne ((c.bridge.origin ei).mpr z)

theorem gr_begin (h : gr_setup K e i o D) (a : Aligned L e z) :
    ∃ M, Slide L i M ∧ M o z := by
  have ni := gr_live h
  have pin : ∀ {z}, Origin L z → z=o := fun {_} => gr_pin h
  obtain ⟨ho,_,ax,_,_,_,_,_,_,_,A,s,oe⟩ := id h
  rcases ax z a with rfl|⟨M,N,m,ez⟩
  · refine ⟨Eq,⟨⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩,?_⟩,rfl⟩
    · rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl
    rintro _ _ rfl
    exact ident
  exact ⟨_,via_motion (linked_reverse m).parallel ni s,o,e,m.fixes ho pin,oe,ez⟩

theorem gr_slide (h : gr_setup K e i o D) (p : Same L i x y) :
    ∃ M, Slide L i M ∧ M x y := by
  have ni := gr_live h
  obtain ⟨ho,_,_,rot,_,_,_,low,_⟩ := id h
  obtain ⟨a,⟨U,u,xa⟩,aa⟩ := rot x
  obtain ⟨A,s,oa⟩ := gr_begin h aa
  obtain ⟨_,ob⟩ := u.1 o
  have oo : U o o := gr_pin h (((Transport.links u).origin ob).mp ho) ▸ ob
  have r := via_bridge (Transport.links u) s.toParallel
  have v : Generation.Parallel L (Reverse (Via U A)) :=
    ⟨r.onto,r.total,fun n l b => (r.compare n l b).symm⟩
  have xo : Reverse (Via U A) x o := ⟨o,a,oo,oa,xa⟩
  obtain ⟨b,yb⟩ := v.total y
  obtain ⟨_,m,ob⟩ := gr_begin h ((low _).mp ((v.compare ni xo yb).mp p))
  exact ⟨_,via_motion v ni m,o,b,xo,ob,yb⟩

theorem gr_total (h : gr_setup K e i o D) (x : X) : ∃ u, se_turn L D i x u := by
  obtain ⟨a,b,ab,aa,_,xb⟩ := gr_vertical h x
  obtain ⟨ho,ne,_,_,c,ei,oo,low,high,_⟩ := id h
  obtain ⟨z,xz⟩ := c.1 x
  obtain ⟨_,v,_,_,av,zv⟩ := gr_vertical h z
  obtain ⟨_,m,oa⟩ := gr_begin h aa
  obtain ⟨u,vu⟩ := m.total v
  obtain ⟨w,uw⟩ := c.1 u
  have au := (m.compare ne oa vu).mp ((high _).mpr av)
  exact ⟨u,⟨z,xz,link zv (m.along vu)⟩,w,uw,
    flip (link xb (c.bridge.same ei ab uw au))⟩

theorem gr_pair (h : gr_setup K e i o D)
    (nx : ¬ Origin L x) (ay : Aligned L x y) :
    y=o ∨ ∃ M N z, LinkedPair K M N ∧ M x z ∧ SameRow L z y := by
  obtain ⟨ho,_,ax,rot,_⟩ := id h
  obtain ⟨a,⟨U,c,xa⟩,aa⟩ := rot x
  obtain ⟨b,yb⟩ := c.1 y
  have pa := (ax a aa).resolve_left (fun eq => nx (((Transport.links c).origin xa).mpr (eq.symm ▸ ho)))
  have ab := four_aligned (Transport.links c) xa yb ay
  have eb : Aligned L e b := by
    obtain ⟨_,_,m,ea⟩ := pa
    exact total_on_axis m ea ab
  rcases ax b eb with eq|pb
  · exact .inl (gr_pin h (((Transport.links c).origin yb).mpr (eq.symm ▸ ho)))
  obtain ⟨M,N,m,v⟩ := total_orbit_transfer c xa yb pa pb
  exact .inr ⟨M,N,y,m,v,fun _ => Iff.rfl⟩

theorem gr_probes (h : gr_setup K e i o D) (ny : ¬ Origin L y)
    (test : ∀ M N z, LinkedPair K M N → M y z → (Links K x z ↔ Links K u z)) :
    Same L y x u := by
  intro a ra
  rcases gr_pair h ny ⟨a,ra,fun _ => Iff.rfl⟩ with eq|⟨M,N,z,m,yz,p⟩
  · subst a
    have ho := h.1
    exact ⟨fun q => (ho _ (links_swap q)).elim,fun q => (ho _ (links_swap q)).elim⟩
  have f (v : X) : Links K v a ↔ Links K v z :=
    ⟨fun q => links_swap ((p v).mpr (links_swap q)),fun q => links_swap ((p v).mp (links_swap q))⟩
  exact (f x).trans ((test M N z m yz).trans (f u).symm)

#print axioms gr_setup
#print axioms gr_vertical
#print axioms gr_pin
#print axioms gr_live
#print axioms gr_begin
#print axioms gr_slide
#print axioms gr_total
#print axioms gr_pair
#print axioms gr_probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ReturnUnitBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}


/-- Moving one layer exchanges perpendicular and reference directions.
Factor the action at the same time without introducing a counter. -/
theorem uc_factor (g : uc_base Q e o G) {W : (X → X → Prop) → X → X → Prop}
    (run : sc_run Q e S W) (sa : S a) (na : ¬ Origin Q a) (ea : Aligned Q e a)
    (m : sc_pair Q M N) : sc_factor Q M (W M) := by
  have h := run (fun A B =>
    ((∀ x, A x → sx_quiet Q e x) ∧ sc_factor Q M (Chain (B M) M)) ∨
    ((∀ x, A x → Aligned Q e x) ∧ sc_factor Q M (B M)))
    (.inl ⟨fun _ a => a,M,N,m,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩)
    (by
      rintro A B (⟨one,sq⟩|⟨two,sq⟩)
      · refine .inr ⟨?_,sq⟩
        rintro x ⟨y,ny,ay,yx⟩
        exact uc_angles g x ⟨y,ny,one _ ay,yx⟩
      refine .inl ⟨?_,sc_extend m sq⟩
      rintro x ⟨y,ny,ay,yx⟩
      exact uc_next g ny (two _ ay) yx)
  exact (h.resolve_left fun k => uc_away g na (k.1 a sa) ea).2

theorem uc_square (g : uc_base Q e o G) (ra : Radial Q e a) :
    a=o ∨ ∃ H J t, sc_pair Q H J ∧ H e t ∧ H t a := by
  obtain ⟨_,_,_,_,_,test⟩ := g.2.2.2.2
  rcases test _ ra with eq|⟨M,N,_,k,m,w,sa,ak,_⟩
  · exact .inl eq
  obtain ⟨_,r,ea⟩ := co_trace m w
  obtain ⟨H,J,p,_,sq⟩ := uc_factor g r sa
    (fun z => z k ak) ⟨a,ra,fun _ => Iff.rfl⟩ m
  obtain ⟨t,et,ta⟩ := (sq _ _).mp ea
  exact .inr ⟨H,J,t,p,et,ta⟩

theorem uc_roots (g : uc_base Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) {a : Y} (ra : Radial R E a) :
    ∃ t, Times R E I t t a := by
  obtain ⟨x,dx,_,rx⟩ := d.flip.ray de ra
  rcases uc_square g rx with rfl|⟨H,J,t,m,et,tx⟩
  · obtain rfl := sep _ _ (d.same_row dx dz)
    exact ⟨_,p.times_zero_left (zero_axis p.origin)⟩
  obtain ⟨b,db⟩ := d.left t
  have u := ir_pair d m
  have eb : ir_push F H E b := ⟨_,_,de,db,et⟩
  exact ⟨b,sc_product p u eb ((p.aligned_axis _).mp (u.1.aligned eb)) ⟨_,_,db,dx,tx⟩⟩

/-- The transverse trials already yield a separated chart. No assertion
about commutativity of the scalar products is needed for this step. -/
theorem uc_plane (g : uc_base Q e o M) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E I O : Y),
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ DistinctAxis Q e ∧
      G e E ∧ G o O ∧ Spine R E I O ∧ Anchor R E := by
  have sym := g.1
  have st := uc_stage g
  have zero := st.2.1
  have ne := ex_live_e sym g.2.1
  have loc := uc_initial g
  have ax := co_axes st
  have s := sx_graph sym zero ne
  have ret := loc.1
  have turns := g.2.2.2
  have turn := turns.1
  have move := uc_step g
  have step := gr_turn_step sym zero move turn ax ret
  have test := tr_resolve sym zero move
  obtain ⟨f,U,ef,br,fe,trial⟩ := turns.2
  have nf : ¬ Origin Q f := fun h => ne ((br.origin fe).mp h)
  have r := mt_probes st br trial
  have reach := sc_reach sym zero ne step ret s ax (gr_orient s turn) test nf ef
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := step
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  obtain ⟨Y,R,G,d,sep⟩ := gr_rows sym zero ne ax turn nf sl ao oe ae reach
  obtain ⟨E,de⟩ := d.left e
  obtain ⟨F,df⟩ := d.left f
  obtain ⟨O,dz⟩ := d.left o
  obtain ⟨A,da⟩ := d.left a
  have sy := ir_push_sym d sym
  have zo := (d.origin dz).mp zero
  have live : ¬ Origin R E := fun silent => ne ((d.origin de).mpr silent)
  have eq := sx_graph sy zo live
  have axis := rs_orbit sy zo live (rs_orbit_map d de dz sep loc)
  have rot : Orient (sx_edges R E O) E := by
    apply gr_orient eq
    intro b
    obtain ⟨x,xb⟩ := d.right b
    obtain ⟨y,T,m,xy,h⟩ := turn x
    obtain ⟨c,yc⟩ := d.left y
    have br : Bridge R R (ir_push G T) := by
      refine ⟨ir_total d m.left,ir_onto d m.right,?_⟩
      rintro _ _ _ _ ⟨a,u,xa,uc,r⟩ ⟨b,v,yb,vd,s⟩
      exact (d.edge xa yb).symm.trans ((m.edge r s).trans (d.edge uc vd))
    exact ⟨c,_,br,⟨x,y,xb,yc,xy⟩,(ir_aligned d de yc).mp h⟩
  have thin : Thin R := fun row no => no (sep _ _ row)
  have x0 : ir_push G M A O := ⟨_,_,da,dz,ao⟩
  have x1 : ir_push G M O E := ⟨_,_,dz,de,oe⟩
  obtain ⟨I,p,anc⟩ := gr_spine sy zo thin eq axis rot
    (rb_slide_map d df sl) x1 x0 ((d.edge da de).mp ae) (rb_reach_map d de df reach)
    ⟨E,_,ir_turn d sym r,⟨_,_,df,de,fe⟩,⟨E,.inl rfl,fun _ => Iff.rfl⟩⟩
  exact ⟨Y,R,G,E,I,O,d,sep,co_distinct st,de,dz,p,anc⟩

#print axioms uc_factor
#print axioms uc_square
#print axioms uc_roots
#print axioms uc_plane
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint


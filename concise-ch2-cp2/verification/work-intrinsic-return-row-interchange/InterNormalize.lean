import InterCore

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- The root of the motion from the new mark to a target row
    gives both steps there. Closing under row agreement makes the
    destination and the return endpoint literal names. -/
theorem dc_grid_at (w : dc_raw Q e o f M D P) (p : sc_pair Q H J)
    (ei : H e i) (ik : H i k) (ke : Q k e) :
    ∃ U, dc_closed Q i o U := by
  obtain ⟨U,phase,path⟩ := dc_paths w p ei
  refine ⟨U,phase,?_⟩
  intro a ai
  have ae := total_aligned_flip ((p.1.2.2 ei a).mpr (total_aligned_flip ai))
  rcases dc_raw_axis w ae with ao|⟨A,B,m,ea⟩
  · exact .inl ao
  obtain ⟨G,T,g,square⟩ := dc_raw_root w (sc_join (rb_shift_back p) m)
  obtain ⟨t,it⟩ := g.1.1 i
  obtain ⟨b,tb⟩ := g.1.1 t
  have ba := am_rev (square i a b ⟨e,ei,ea⟩ ⟨t,it,tb⟩)
  obtain ⟨R,r,inc⟩ := am_full g
  have ri := inc _ _ _ _ it am_refl am_refl
  have ra := inc _ _ _ _ tb am_refl ba
  refine .inr ⟨R,T,t,pmv_of r,ri,ra,?_,path _ _ _ (sc_join r r) ⟨t,ri,ra⟩⟩
  intro contact
  obtain ⟨y,by'⟩ := g.1.1 b
  obtain ⟨z,yz⟩ := g.1.1 y
  have zi := dc_period w p ei ik ke (sc_join g g) ⟨t,it,tb⟩ ((ba i).mpr contact) ⟨y,by',yz⟩
  exact ⟨y,inc _ _ _ _ by' ba am_refl,inc _ _ _ _ yz am_refl zi⟩

/-- An independent motion on the transverse line suffices to transport
    the second contact in the shift test. -/
theorem dc_shift_step (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J)
    (ei : H e i) (m : LineMotion Q A) (fj : A f j) (s : rw_step Q e f M) :
    rw_step Q i j (un_shift H J M) := by
  rintro x u ⟨a,b,ax,ab,bu⟩
  rcases s _ _ ab with ⟨t,r,bt⟩|⟨ae,w⟩
  · exact .inl (un_hit sym p ei bu r bt)
  refine .inr ⟨((sc_swap sym p).2.2 ax ei).mp ae,?_⟩
  rcases w with ea|⟨t,d,V,r,bt,g,ad,ed⟩
  · exact .inl (un_along p.1 ei ((p.2.1.2.2 ax e).mp ea))
  obtain ⟨v,tv⟩ := p.2.1.1 t
  have jv := un_along m fj ((p.2.1.2.2 tv f).mp (rw_align r))
  obtain ⟨l,rl,ul⟩ := rw_hit sym (rw_line.mpr jv) ((p.2.2 bu tv).mp bt)
  obtain ⟨c,xc⟩ := g.left x
  have dc : ir_push V J d c := ⟨a,x,ad,xc,ax⟩
  have ec := ((ir_pair g (sc_swap sym p)).1.2.2 dc e).mp ed
  exact .inr ⟨l,c,V,rl,ul,g,xc,un_along p.1 ei ec⟩

/-- The partner can use every name of the blank row. -/
theorem dc_move_shift (w : dc_raw Q e o f M D P)
    (p : sc_pair Q H J) (ei : H e i) (l : LineMotion Q A) (fj : A f j) :
    ∃ N, pmx_map Q N ∧ N o i ∧ rw_step Q i j N := by
  have q := sc_swap w.1 p
  obtain ⟨T,r,s⟩ := ge_saturate q
  obtain ⟨a,oa⟩ := q.1.1 o
  have z := dc_origin w
  have za := (sc_origin q oa).mp z
  have ao : SameRow Q a o :=
    fun t => ⟨fun h => (za t h).elim,fun h => (z t h).elim⟩
  have m := sc_swap w.1 r
  exact ⟨un_shift H T M,un_shift_map w.1 m w.2.1,
    ⟨o,e,s _ _ _ oa ao,w.2.2.1,ei⟩,dc_shift_step w.1 m ei l fj w.2.2.2.2.2.2.1⟩

/-- Keep the turn. Pull the new unit back through it to obtain the
    transverse mark. The conjugate motion reaches that mark directly. -/
theorem dc_normalize (w : dc_raw Q e o f M D P) :
    ∃ i j N U, dc_marked Q i o j N D U := by
  obtain ⟨H,J,i,k,p,ei,ik,ke⟩ := dc_incoming w
  have d := w.2.2.2.2.1
  obtain ⟨j,ji⟩ := d.right i
  have a := ir_pair d.flip p
  have fj : ir_push (fun x y => D y x) H f j := ⟨e,i,w.2.2.2.2.2.1,ji,ei⟩
  obtain ⟨N,m,oi,step⟩ := dc_move_shift w p ei a.1 fj
  obtain ⟨U,g⟩ := dc_grid_at w p ei ik ke
  refine ⟨i,j,N,U,w.1,m,oi,?_,d,ji,step,g⟩
  have quiet := oc_quiet w.1 a fj w.2.2.2.1
  intro t rt jt
  have te := (p.1.2.2 ei t).mpr (total_aligned_flip (rw_align rt))
  obtain ⟨b,rb,row⟩ := total_aligned_flip te
  exact quiet b rb ((rw_column w.1 row).mpr jt)

#print axioms dc_grid_at
#print axioms dc_shift_step
#print axioms dc_move_shift
#print axioms dc_normalize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

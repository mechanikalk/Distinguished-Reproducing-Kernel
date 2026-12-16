import ReturnCoOrigin
import ReturnCoProduct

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

theorem co_faithful (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (axis : pj_axis Q e o) (out : ¬ ∀ y, Aligned Q e y)
    (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (m : sc_pair Q M N) (p : sc_pair Q P T) (nx : ¬ Origin Q x)
    (xa : M x a) (xb : P x b) (row : SameRow Q a b)
    (yu : M y u) (yv : P y v) : SameRow Q u v := by
  obtain ⟨w,D,d,xw,al⟩ := rot x
  have neq : e≠o := fun eq => ne (eq.symm ▸ zero)
  obtain ⟨⟨U,V,h,ew⟩,_⟩ := (axis _ (co_radial axis neq al)).resolve_left
    (fun eq => nx ((d.origin xw).mpr (eq.symm ▸ zero)))
  obtain ⟨a',aa⟩ := d.left a
  obtain ⟨b',bb⟩ := d.left b
  obtain ⟨y',yy⟩ := d.left y
  obtain ⟨u',uu⟩ := d.left u
  obtain ⟨v',vv⟩ := d.left v
  obtain ⟨k,ky⟩ := h.1.2.1 y'
  exact (ir_push_row d uu vv).mpr (ge_determined sym (fun _ r => (axis _ r).imp id And.left)
    (fun _ => co_radial axis neq) out
    (sc_join h (ir_pair d m)) (sc_join h (ir_pair d p))
    ⟨w,ew,x,a,xw,aa,xa⟩ ⟨w,ew,x,b,xw,bb,xb⟩ ((ir_push_row d aa bb).mp row)
    (x:=k) ⟨y',ky,y,u,yy,uu,yu⟩ ⟨y',ky,y,v,yy,vv,yv⟩)

theorem co_natural (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (axis : pj_axis Q e o) (out : ¬ ∀ y, Aligned Q e y)
    (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (d : Bridge Q Q D) (m : sc_pair Q M N) (test : co_overlap Q D M) :
    rs_natural Q D M := by
  obtain ⟨j,u,v,w,ju,⟨y,jy,yv⟩,⟨l,ul,lw⟩,vw⟩ := co_cancel d m test
  obtain ⟨z,zw⟩ := d.right w
  have p := ir_pair d.flip m
  obtain ⟨k,jk⟩ := p.1.1 j
  have uz : ir_push (Reverse D) N u z := ⟨l,w,ul,zw,lw⟩
  have eq := ge_touch (ge_same_direction m p jy jk)
    ((d.edge yv zw).mpr vw) ((p.2.2 jk uz).mp ju)
  intro x a b c t xb xa at' bc
  obtain ⟨h,hc⟩ := d.right c
  exact (ir_push_row d at' hc).mp (co_faithful sym zero ne axis out rot m p
    (fun silent => silent _ ju) jy jk eq xa ⟨b,c,xb,hc,bc⟩)


/-- First extend compatibility along the chosen trajectory. Its endpoint
determines the action on all rows, including motions never tested. -/
theorem co_every (g : co_process Q e o G) (d : Bridge Q Q D)
    (t : co_trials Q e o D) (m : sc_pair Q M N) : rs_natural Q D M := by
  have ne := ex_live_e g.1 g.2.1
  have neq := co_ne g
  have ax := co_axis t
  have out := co_outside g.1 t neq
  obtain ⟨a,ea⟩ := m.1.1 e
  have ra := co_radial ax neq (m.1.aligned ea)
  obtain ⟨H,J,_,_,p,w,_,_,_,c⟩ := (t _ ra).resolve_left
    (fun eq => ne ((sc_origin m ea).mpr (eq.symm ▸ co_origin g)))
  obtain ⟨W,r,ha⟩ := co_trace p w
  have l : rs_natural Q D H := by
    intro x y i j k xi xy yk ij
    exact co_natural g.1 (co_origin g) ne ax out g.2.2.2.2.1.1 d p c xi xy yk ij
  have u := sc_pair_run r p
  intro x y i j k xi xy yk ij
  exact rs_transfer d u (fun xy xz => ge_determined g.1
    (fun _ q => (ax _ q).imp id And.left) (fun _ => co_radial ax neq)
    out m u ea ha (fun _ => Iff.rfl) xy xz) (co_iterate d p l r) xi xy yk ij

theorem co_probes (g : co_process Q e o G) (d : Bridge Q Q D)
    (t : co_trials Q e o D) : sc_turn Q D := by
  refine ⟨d.left,d.right,?_⟩
  intro x y u v xu yv M N m
  obtain ⟨a,ya⟩ := m.1.1 y
  obtain ⟨b,vb⟩ := m.1.1 v
  obtain ⟨c,ac⟩ := d.left a
  have row := co_every g d t m yv ya ac vb
  have move : Q u c ↔ Q u b :=
    ⟨fun r => g.1 _ _ ((row u).mp (g.1 _ _ r)),fun r => g.1 _ _ ((row u).mpr (g.1 _ _ r))⟩
  exact (rb_hit g.1 m ya x).trans ((d.edge xu ac).trans (move.trans (rb_hit g.1 m vb u).symm))


theorem co_one (g : co_process Q e o G) :
    ∃ f D, ¬ Origin Q f ∧ sx_quiet Q e f ∧ sc_turn Q D ∧ D f e := by
  obtain ⟨f,D,ef,d,fe,t⟩ := g.2.2.2.2.1.2
  exact ⟨f,D,fun z => ex_live_e g.1 g.2.1 ((d.origin fe).mp z),ef,co_probes g d t,fe⟩

#print axioms co_faithful
#print axioms co_natural
#print axioms co_every
#print axioms co_probes
#print axioms co_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

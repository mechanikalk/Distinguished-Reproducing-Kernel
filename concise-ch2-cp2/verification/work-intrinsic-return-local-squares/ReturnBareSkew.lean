import ReturnBareDifference
import ReturnCentralMarked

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
/-- Moving the unit twice to its opposite forces the adjoint to be
    the additive inverse. The normalized chart is internal to the proof. -/
theorem ls_skew (w : ls_marked Q e o f M D)
    (neg : mg_opposite Q e a) (h : pmv_pair Q H J)
    (ei : H e i) (ia : H i a) (je : J j e) :
    i≠j ∧ ls_star Q e o i j ∧ mg_opposite Q i j ∧ ls_mul Q e o i j e := by
  have fr := (ls_frame.mp ⟨f,D,w⟩).1
  have ok := ls_ok w
  have opp := mg_negative (ls_input.mp ⟨e,o,M,f,D,w⟩) fr
  obtain ⟨base,rec⟩ := ent_marked.mp (sgl_exact.mp fr)
  obtain ⟨A,N,_,s,g⟩ := ent_origin (sgl_exact.mp fr)
  obtain ⟨Y,R,F,E,I,O,d,sep,_,de,dz,p,anc⟩ := uc_plane g
  have cyc := (zcn_transfer base rec s g).mp ok
  have ab : Abelian R E I :=
    (uc_chart_iff g d de dz sep p anc).mp (uc_edges.mp cyc).2
  obtain ⟨v,da⟩ := d.left a
  obtain ⟨u,di⟩ := d.left i
  obtain ⟨r,dj⟩ := d.left j
  have m := (cpx_pairs base).1 _ _ h
  have ri := (ls_image base m ei).1
  have ra := ent_radial base m ia ri
  have rj := (ls_image base (rb_shift_back (sc_swap w.1 m)) (b:=j) je).1
  have negative := (ir_carry_sum d de da dz).mp ((mi_sum base.1 s).mpr
    ((opp e a).mp neg))
  have add := (p.incidence.projective_plus p.moves _ _ _).mp
    ⟨.inl rfl,ent_forward base s d de p ra da,zero_axis p.origin,negative⟩
  have square := (ent_times base ok s g d de dz p sep ri ri ra di di da).mp
    ((ls_action w h ei ri).mp ia)
  obtain ⟨k,star,unit,minus⟩ := sy_skew p ab add square
  have ad := rs_adjoint p anc (ir_pair d ((phl_pair base.1 s g).mp m))
    (a:=u) (b:=r) ⟨_,_,de,di,ei⟩ ⟨_,_,dj,de,je⟩
  obtain rfl := adjoint_unique p ad star
  have distinct : i≠j := fun eq => pure_distinct p star unit minus (sep _ _
    (d.same_row di (eq.symm ▸ dj)))
  have back := (mi_sum base.1 s).mp ((ir_carry_sum d di dj dz).mpr
    ((p.incidence.projective_plus p.moves _ _ _).mpr minus).2.2.2)
  exact ⟨distinct,.inr ⟨_,_,h,ei,je⟩,(opp _ _).mpr back,
    (ls_mul_iff w ri rj).mpr ((ent_times base ok s g d de dz p sep ri rj (.inl rfl)
      di dj de).mpr unit)⟩

/-- When the two components have the same preimage of the unit
    they agree on every row. The forward component itself preserves contact. -/
theorem ls_diagonal (base : cpx_base Q e o M) (p : pmv_pair Q H J)
    (he : H j e) (je : J j e) :
    (∀ {x y z}, H x y → J x z → SameRow Q y z) ∧ pmv_pair Q H H := by
  have m := (cpx_pairs base).1 _ _ p
  have n := sc_swap base.1 m
  have agree {x y z} (xy : H x y) (xz : J x z) : SameRow Q y z := by
    obtain ⟨u,uy⟩ := p.2.1.2.1 y
    have xu := ls_faithful base (rb_shift_back m) (rb_shift_back n)
      (i:=j) (j:=j) (x:=y) (u:=x) (v:=u) he je (fun _ => Iff.rfl) xy uy
    have zy := (ge_rows n xz uy).mp xu
    exact fun t => (zy t).symm
  refine ⟨fun xy xz => agree xy xz,p.1,p.1,?_⟩
  intro x y u v xu yv hit
  obtain ⟨z,yz⟩ := p.2.1.1 y
  exact base.1 _ _ ((agree yv yz _).mpr (base.1 _ _ (p.2.2 xu yz hit)))

#print axioms ls_skew
#print axioms ls_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

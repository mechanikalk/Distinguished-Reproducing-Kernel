import InterFormula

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

/-- Interchange the coefficients of e and f. No choice of names for
    the coordinates or their images is required. -/
def ixc_swap (Q : X → X → Prop) (e o f x y : X) :=
  ∃ a b u v, am_mul Q e o a f u ∧ am_mul Q e o b f v ∧
    IntrinsicSum Q a v x ∧ IntrinsicSum Q b u y

theorem ixc_rev (s : ixc_swap Q e o f x y) : ixc_swap Q e o f y x := by
  obtain ⟨a,b,u,v,af,bf,h,k⟩ := s
  exact ⟨b,a,v,u,bf,af,k,h⟩

theorem ixc_total (w : dc_marked Q e o f M D P) (x : X) :
    ∃ y, ixc_swap Q e o f x y := by
  obtain ⟨a,b,v,ra,_,bf,s⟩ := dc_av_coordinates w x
  obtain ⟨u,af,_⟩ := dc_am_total w ra f
  obtain ⟨y,t⟩ := (dc_an_group w).reversible.total b u
  exact ⟨y,a,b,u,v,af,bf,s,t⟩

/-- Swapping both arguments reverses the order of the two summands
    in the comparison. No commutativity of multiplication is used. -/
theorem ixc_compare (w : dc_marked Q e o f M D P)
    (s : ixc_swap Q e o f x y) (t : ixc_swap Q e o f z r) :
    ∃ k, ap_value Q e o x z k ∧ ap_value Q e o y r k := by
  obtain ⟨a,b,u,v,af,bf,ax,by'⟩ := s
  obtain ⟨c,d,g,h,cf,df,cz,dr⟩ := t
  obtain ⟨i,_,ci,_⟩ := dc_am_star_total w (dc_ad_axis w cf)
  obtain ⟨j,_,dj,_⟩ := dc_am_star_total w (dc_ad_axis w df)
  obtain ⟨p,ai,_⟩ := dc_am_total w (dc_ad_axis w af) i
  obtain ⟨q,bj,_⟩ := dc_am_total w (dc_ad_axis w bf) j
  obtain ⟨k,pq⟩ := (dc_an_group w).reversible.total p q
  exact ⟨k,dc_ap_formula w ax bf cz df ci dj ai bj pq,
    dc_ap_formula w by' af dr cf dj ci bj ai (dc_an_swap w pq)⟩

theorem ixc_bridge (w : dc_marked Q e o f M D P) : Bridge Q Q (ixc_swap Q e o f) := by
  refine ⟨ixc_total w,fun x => ?_,?_⟩
  · obtain ⟨y,h⟩ := ixc_total w x
    exact ⟨y,ixc_rev h⟩
  intro x y u v xu yv
  obtain ⟨_,p,q⟩ := ixc_compare w xu yv
  exact (ap_contact p).trans (ap_contact q).symm

theorem ixc_twice (w : dc_marked Q e o f M D P)
    (xy : ixc_swap Q e o f x y) (yz : ixc_swap Q e o f y z) :
    SameRow Q x z :=
  (ir_push_row (ixc_bridge w) xy (ixc_rev yz)).mpr am_refl

theorem ixc_axis (w : dc_marked Q e o f M D P) (af : am_mul Q e o a f x) :
    ixc_swap Q e o f a x := by
  have g := dc_an_group w
  exact ⟨a,o,x,o,af,am_zero_left,(g.reversible.zero g.origin a).2,
    (g.reversible.zero g.origin x).1⟩

/-- Each paired motion acts on the two recovered coordinates in the
    same way. In particular the square commutes on all rows. -/
theorem ixc_commute (w : dc_marked Q e o f M D P)
    (p : sc_pair Q H J) (xy : ixc_swap Q e o f x y) (xz : H x z) (yt : H y t) :
    ixc_swap Q e o f z t := by
  obtain ⟨a,b,u,v,af,bf,s,r⟩ := xy
  obtain ⟨i,ei⟩ := p.1.1 e
  obtain ⟨c,ac⟩ := p.1.1 a
  obtain ⟨d,bd⟩ := p.1.1 b
  obtain ⟨g,ug⟩ := p.1.1 u
  obtain ⟨h,vh⟩ := p.1.1 v
  exact ⟨c,d,g,h,dc_am_compose w (am_of p ei ac) af (am_of p ei ug),
    dc_am_compose w (am_of p ei bd) bf (am_of p ei vh),
    dc_ag_linear w p ac vh xz s,dc_ag_linear w p bd ug yt r⟩

/-- One interchange supplies all required squares at once. -/
theorem ixc_restore (w : dc_marked Q e o f M D P) :
    rw_marked Q e o f M (ixc_swap Q e o f) P := by
  have ef := ixc_axis w (am_one_left (x := f))
  refine ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,ixc_bridge w,ixc_rev ef,w.2.2.2.2.2.2.1,
    w.2.2.2.2.2.2.2.1,?_⟩
  intro a ra
  rcases w.2.2.2.2.2.2.2.2 a ra with ao|⟨H,J,i,p,ei,ia,close,path⟩
  · exact .inl ao
  have q := dc_am_exact w p
  obtain ⟨v,fv⟩ := q.1.1 f
  exact .inr ⟨H,J,i,f,v,p,ei,ia,ef,ixc_commute w q ef ei fv,fv,close,path⟩

#print axioms ixc_swap
#print axioms ixc_rev
#print axioms ixc_total
#print axioms ixc_compare
#print axioms ixc_bridge
#print axioms ixc_twice
#print axioms ixc_axis
#print axioms ixc_commute
#print axioms ixc_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

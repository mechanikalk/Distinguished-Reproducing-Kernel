import TransportLiteral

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

/-- Group the eight terms of the cubic as four consecutive pairs.
    The two middle pairs use the same representative. -/
theorem pz_terms (w : rw_marked Q e o f M D P)
    (pa : ac_shift Q e o x a) (sq : am_mul Q e o x x y) (xy : am_mul Q e o x y z) :
    ∃ r u h p j, IntrinsicSum Q e x r ∧ IntrinsicSum Q x y u ∧
      IntrinsicSum Q y z h ∧ IntrinsicSum Q r u p ∧ IntrinsicSum Q u h j ∧
      IntrinsicSum Q p j a := by
  have g := an_group w
  have ax := ad_axis w sq
  obtain ⟨r,p,ex,rr,rp⟩ := pa
  obtain ⟨u,xr,_⟩ := am_total w ax r
  obtain ⟨h,xu,_⟩ := am_total w ax u
  obtain ⟨j,xp,_⟩ := am_total w ax p
  have su := ag_distrib w ex (am_one_right w ax) sq xr
  have sp := ad_right w g ex am_one_left xr rr
  exact ⟨r,u,h,p,j,ex,su,ag_distrib w su sq xy xu,sp,ag_distrib w sp xr xu xp,
    ad_right w g ex am_one_left xp rp⟩

/-- Opposite inputs cancel the odd terms. The surviving sum is
    twice the unit plus six times the square, on the same rows. -/
theorem pz_polar (w : rw_marked Q e o f M D P) (ax : Aligned Q e x)
    (opp : IntrinsicSum Q x n o) (pa : ac_shift Q e o x a) (pb : ac_shift Q e o n b)
    (sq : am_mul Q e o x x y) (dbl : IntrinsicSum Q e e d) (tri : IntrinsicSum Q d e t)
    (six : IntrinsicSum Q t t s) (m : am_mul Q e o s y v) (sum : IntrinsicSum Q d v c) :
    IntrinsicSum Q a b c := by
  have g := an_group w
  obtain ⟨neg,en,_⟩ := g.inverse e
  have an := am_closed w ((an_left w en).mpr opp) ax
  obtain ⟨z,xy,_⟩ := am_total w ax y
  obtain ⟨z',ny,_⟩ := am_total w an y
  obtain ⟨r,u,h,p,j,er,xu,yh,rp,uj,pa'⟩ := pz_terms w pa sq xy
  obtain ⟨r',u',h',p',j',er',nu',yh',rp',uj',pb'⟩ :=
    pz_terms w pb (ro_neg_square w opp sq an) ny
  have zz := ad_right w g opp xy ny am_zero_left
  have ad := an_sum_axis w am_unit am_unit dbl
  obtain ⟨l,dy,_⟩ := am_total w ad y
  have yy := ad_right w g dbl am_one_left am_one_left dy
  have rr := raq_medial w dbl opp er er' (g.reversible.zero g.origin d).2
  have uu := raq_medial w opp yy xu nu' (g.reversible.zero g.origin l).1
  have hh := raq_medial w yy zz yh yh' (g.reversible.zero g.origin l).2
  obtain ⟨q,dd⟩ := g.reversible.total d d
  have qd := raq_medial w tri tri dd dbl six
  obtain ⟨k,qy,_⟩ := am_total w (an_sum_axis w ad ad dd) y
  have ll := ad_right w g dd dy dy qy
  have kl := ad_right w g qd qy dy m
  obtain ⟨i,dl⟩ := g.reversible.total d l
  have ik := an_swap w (az_rotate w kl (an_swap w dl) (an_swap w sum))
  exact raq_medial w (raq_medial w rr uu rp rp' dl) (raq_medial w uu hh uj uj' ll) pa' pb' ik

#print axioms pz_terms
#print axioms pz_polar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

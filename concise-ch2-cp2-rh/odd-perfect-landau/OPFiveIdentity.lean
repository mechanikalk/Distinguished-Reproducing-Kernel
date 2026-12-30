import OPFiveClass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For b = n² + 1 and c = b + 1, take s = b² + n². Now s + 1 = bc
    and (nc)² + c = b²c. Cancelling b gives (nc)² + 1 = bs. -/
theorem op_five_identity (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    :
    ∃ a b c s y u v, am_mul Q e o n n a ∧ IntrinsicSum Q a e b ∧ IntrinsicSum Q b e c ∧
      rc_count Q e o s ∧ IntrinsicSum Q s e u ∧ am_mul Q e o b c u ∧
      am_mul Q e o n c y ∧ am_mul Q e o y y v ∧
      ∃ z, IntrinsicSum Q v e z ∧ am_mul Q e o b s z := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨a,ha,n2⟩ := cd_mul w hn hn
  obtain ⟨b,ae⟩ := plus a e
  obtain ⟨c,be⟩ := plus b e
  have hb := rc_succ ha ae
  have hc := rc_succ hb be
  have unit := am_one_right w (cd_axis w hb)
  obtain ⟨i,hi,bb⟩ := cd_mul w hb hb
  obtain ⟨s,ia⟩ := plus i a
  have hs := count_add w hi ha ia
  obtain ⟨u,hu,bc⟩ := cd_mul w hb hc
  have se := bezout_translate w ae ia (ag_distrib w be bb unit bc)
  obtain ⟨y,hy,nc⟩ := cd_mul w hn hc
  obtain ⟨v,_,yy⟩ := cd_mul w hy hy
  obtain ⟨j,_,ny⟩ := cd_mul w hn hy
  have ac := am_compose w n2 nc ny
  have jc := am_compose w (aq_comm w ny (cd_axis w hy)) nc yy
  obtain ⟨x,_,ba⟩ := cd_mul w hb ha
  have xa := ad_right w law be ba am_one_left (aq_comm w ac (cd_axis w hc))
  have je := bezout_translate w ae xa (ag_distrib w ae ba unit bb)
  obtain ⟨t,_,bu⟩ := cd_mul w hb hu
  have vc := ad_right w law je jc am_one_left (am_compose w bb bc bu)
  obtain ⟨z,ve⟩ := plus v e
  have zb := bezout_translate w (an_swap w be) ve vc
  obtain ⟨r,_,bs⟩ := cd_mul w hb hs
  have rb := ag_distrib w se bs unit bu
  exact ⟨a,b,c,s,y,u,v,n2,ae,be,hs,se,bc,nc,yy,z,ve,
    am_move w bs am_refl am_refl (law.cancel (an_swap w rb) (an_swap w zb) am_refl)⟩

#print axioms op_five_identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

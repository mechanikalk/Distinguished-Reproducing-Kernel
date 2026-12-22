import OPGridEmpty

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

variable {H : X → X → Prop}

/-- The new visit pairs in both orders with precisely the old
    visits at that label. The prefix before the label is unchanged. -/
theorem op_grid_insert (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r)
    (read : OPGridBins Q e o H b n s) (rb : Smaller Q e o r b) (ne : IntrinsicSum Q n e l) :
    ∃ i a t u, SameRow Q i r ∧ H i a ∧ rc_count Q e o a ∧ IntrinsicSum Q a a t ∧
      IntrinsicSum Q s t u ∧ OPGridBins Q e o (OPGridInc Q e H r) b l u := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  refine (read (fun b n s => OPGridBins Q e o H b n s ∧
    ∀ l, Smaller Q e o r b → IntrinsicSum Q n e l →
      ∃ i a t u, SameRow Q i r ∧ H i a ∧ rc_count Q e o a ∧ IntrinsicSum Q a a t ∧
        IntrinsicSum Q s t u ∧ OPGridBins Q e o (OPGridInc Q e H r) b l u) ?_ ?_).2 l rb ne
  · intro i j k io jo ko
    refine ⟨fun _ start _ => start _ _ _ io jo ko,?_⟩
    intro l ri _
    exact (read_no_back w ri ⟨r,hr,an_swap w ((rc_add_zero w io).mpr am_refl)⟩).elim
  intro i j k b m u a g v old ib hit ha hg aa ag ja kg
  refine ⟨op_grid_push old.1 ib hit ha hg aa ag ja kg,?_⟩
  intro l rb ml
  rcases op_box_last w ib rb with ri|ri
  · obtain ⟨x,je⟩ := plus j e
    obtain ⟨d,h,t,y,dr,dh,hh,ht,kt,next⟩ := old.2 x ri je
    obtain ⟨z,ut⟩ := plus u t
    have diff : ¬ SameRow Q i r := fun ir => read_no_back w ri
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ir⟩
    have xa := an_swap w (az_rotate w (an_swap w ja) je ml)
    have yg := bezout_translate w kg (an_swap w kt) (an_swap w ut)
    exact ⟨d,h,t,z,dr,dh,hh,ht,ut,op_grid_push next ib
      ⟨a,hit,.inr ⟨diff,am_refl⟩⟩ ha hg aa ag xa yg⟩
  obtain ⟨h,ae⟩ := plus a e
  obtain ⟨t,atw⟩ := plus a a
  obtain ⟨y,gt⟩ := plus g t
  obtain ⟨z,ut⟩ := plus u t
  have prev := op_grid_skip w old.1 (show Within Q e o i r from
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ri)⟩)
  have hh := rc_succ ha ae
  obtain ⟨c,_,cc⟩ := cd_mul w hh hh
  obtain ⟨q,_,aq⟩ := cd_mul w ha hh
  have va := ag_distrib w ae aa (am_one_right w (cd_axis w ha)) aq
  have qh := ad_right w law ae aq am_one_left cc
  have qy := law.single (az_rotate w (an_swap w ag) atw va) gt
  have hy := an_swap w ((ag_rows w qy am_refl am_refl).mp qh)
  exact ⟨i,a,t,z,am_rev ri,hit,ha,atw,ut,op_grid_push prev ib
    ⟨a,hit,.inl ⟨am_rev ri,ae⟩⟩ hh (count_add w hg (count_add w ha ha atw) gt)
    cc hy (az_rotate w ja ae ml) (az_rotate w kg gt ut)⟩

#print axioms op_grid_insert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import RHLocalAnchor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- The common contact identifies a point on the second axis for
    every first-axis reading. The blank requires no paired motion. -/
theorem local_balance (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (de : Q d e) (df : Q d f) (ea : Contact.A Q e a) :
    ∃ b, Contact.A Q f b ∧ Same Q d a b ∧ sx_quiet Q e b := by
  rcases contact_reach sym loop run (frame_direction.mp ea) with za|⟨_,_,p,h⟩
  · exact ⟨a,.inr (fun ⟨t,_,at'⟩ => za t at'),fun _ _ => Iff.rfl,fun t _ => za t⟩
  obtain ⟨b,fb⟩ := p.1.1 f
  have ef := rb_shift_meet sym (sym _ _ de) (sym _ _ df)
  exact ⟨b,frame_direction.mpr ((p.1.2.2 fb f).mp am_unit),
    hs_pair_same sym (rb_shift_back p) h fb ef,
    oc_quiet sym p fb (fun t et => hs_perp_line rot fe (rw_align et))⟩

/-- A compatible change completes the diagram at each point for
    every possible name of the common contact. -/
theorem local_from_change (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e)
    (de : Q d e) (df : Q d f) (xz : M x z) : LocalAnchor Q e f d x z := by
  have run := ((raw_whole sym loop).mp whole).1
  have read := raw_projection sym loop whole
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run read
  have cover := contact_cover sym loop zero rot fe run both (fun p =>
    (read p).imp (fun _ r => ⟨frame_direction.mp r.1,(frame_directional sym).mp r.2⟩))
  obtain ⟨a,ea,xa⟩ := read x
  obtain ⟨b,fb,ab,quiet⟩ := local_balance sym loop rot fe run de df ea
  obtain ⟨u,au⟩ := m.1 a
  obtain ⟨c,bc⟩ := m.1 b
  have ne : ¬ Origin Q e := fun h => h e loop
  have nd : ¬ Origin Q d := fun h => h e de
  have bf : Same Q e b f := fun t et =>
    ⟨fun h => (quiet t et h).elim,fun h => (hs_perp_line rot fe (rw_align et) h).elim⟩
  have ce := (m.2.1 ne bc fy bf e (.inl rfl)).mpr ye
  have fa : sx_quiet Q f a := by
    rcases contact_reach sym loop run (frame_direction.mp ea) with za|⟨_,_,p,h⟩
    · exact fun t _ => za t
    exact oc_quiet sym p h (fun t ft et =>
      rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))
  have eu := (cover u).resolve_left (fun ⟨t,ft,ut⟩ => fa t ft ((m.2.2 au t ft).mpr ut))
  exact ⟨(frame_directional sym).mpr (m.2.2 xz),a,b,c,u,ea,xa,fb,
    (frame_directional sym).mpr ab,ce,(frame_directional sym).mpr (m.2.2 bc),
    frame_direction.mpr eu,(frame_directional sym).mpr (m.2.1 nd au bc ab),
    (frame_directional sym).mpr (m.2.1 ne xz au ((frame_directional sym).mp xa))⟩

/-- Every corner passes each simultaneous test. -/
theorem local_forward_pair (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (m : ContactForward Q f M) (fa : M f a) (ae : Q a e) (de : Q d e) (df : Q d f) :
    ∀ k x y, (¬ ∀ t, ¬ Q k t) → Contact.Agree Q k x y →
      ∃ u v, LocalAnchor Q e f d x u ∧ LocalAnchor Q e f d y v ∧ Contact.Agree Q k u v := by
  intro k x y nk same
  obtain ⟨u,xu⟩ := m.1 x
  obtain ⟨v,yv⟩ := m.1 y
  exact ⟨u,v,local_from_change sym loop whole rot fe both m fa ae de df xu,
    local_from_change sym loop whole rot fe both m fa ae de df yv,
    (frame_directional sym).mpr (m.2.1 nk xu yv ((frame_directional sym).mp same))⟩

/-- One compatible pair at a time suffices. Testing x against itself
    produces a completion. Uniqueness transfers every pair test to
    all completions without choosing any of their names. -/
theorem local_glue (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (de : Q d e) (df : Q d f)
    (test : ∀ k x y, (¬ ∀ t, ¬ Q k t) → Contact.Agree Q k x y →
      ∃ u v, LocalAnchor Q e f d x u ∧ LocalAnchor Q e f d y v ∧ Contact.Agree Q k u v) :
    ContactForward Q f (LocalAnchor Q e f d) := by
  refine ⟨?_,?_,fun h => (frame_directional sym).mp h.1⟩
  · intro x
    obtain ⟨u,_,xu,_⟩ := test e x x (fun z => z e loop) (fun _ _ => Iff.rfl)
    exact ⟨u,xu⟩
  intro k x y u v nk xu yv xy
  obtain ⟨p,q,xp,yq,pq⟩ := test k x y nk ((frame_directional sym).mpr xy)
  have up := local_unique sym loop rot fe run both de df xu xp
  have qv := local_unique sym loop rot fe run both de df yq yv
  exact (frame_directional sym).mp (fun t kt => (up t).trans ((pq t kt).trans (qv t)))

theorem local_forward_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) :
    (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) ↔
      ∃ d, Q d e ∧ Q d f ∧ ∀ k x y, (¬ ∀ t, ¬ Q k t) → Contact.Agree Q k x y →
        ∃ u v, LocalAnchor Q e f d x u ∧ LocalAnchor Q e f d y v ∧ Contact.Agree Q k u v := by
  constructor
  · rintro ⟨M,d,m,fd,de⟩
    have df := (m.2.2 fd f (.inl rfl)).mp ((rot.1.edge fe fe).mpr loop)
    exact ⟨d,de,df,local_forward_pair sym loop whole rot fe both m fd de de df⟩
  rintro ⟨d,de,df,test⟩
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  exact ⟨_,d,local_glue sym loop rot fe run both de df test,
    local_hit sym loop zero rot fe de df,de⟩

/-- Even the common contact can be local to each individual test.
    All its possible names determine the same row. -/
theorem local_pair_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) :
    (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) ↔
      ∀ k x y, (¬ ∀ t, ¬ Q k t) → Contact.Agree Q k x y →
        ∃ d u v, Q d e ∧ Q d f ∧ LocalAnchor Q e f d x u ∧
          LocalAnchor Q e f d y v ∧ Contact.Agree Q k u v := by
  apply (local_forward_iff sym loop whole rot fe both).trans
  constructor
  · rintro ⟨d,de,df,test⟩ k x y nk xy
    obtain ⟨u,v,xu,yv,uv⟩ := test k x y nk xy
    exact ⟨d,u,v,de,df,xu,yv,uv⟩
  intro test
  obtain ⟨d,_,_,de,df,_⟩ := test e e e (fun z => z e loop) (fun _ _ => Iff.rfl)
  refine ⟨d,de,df,?_⟩
  intro k x y nk xy
  obtain ⟨p,u,v,pe,pf,xu,yv,uv⟩ := test k x y nk xy
  have pd := local_corner sym both pe pf de df
  exact ⟨u,v,local_rename pd xu,local_rename pd yv,uv⟩

#print axioms local_balance
#print axioms local_from_change
#print axioms local_forward_pair
#print axioms local_glue
#print axioms local_forward_iff
#print axioms local_pair_iff

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

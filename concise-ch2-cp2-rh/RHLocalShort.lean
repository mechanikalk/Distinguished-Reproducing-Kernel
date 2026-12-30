import RHLocalRank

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

/-- Missing every common contact would put f on e's direction,
    contradicting the perpendicular constraint at the unit. -/
theorem short_corner_possible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) :
    ¬ ¬ ∃ d, Q d e ∧ Q d f := by
  intro none
  have along : Aligned Q e f := rw_align (.inr (fun ⟨t,et,ft⟩ =>
    none ⟨t,sym _ _ et,sym _ _ ft⟩))
  exact rot.2 f e fe e along loop

/-- One strict paired change excludes a strictly larger row through e.
    A common contact with the moved point would fix it and hence e. -/
theorem short_inclusion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (move : ∃ a H G, ¬ SameRow Q e a ∧ sc_pair Q H G ∧ H e a ∧ H a e)
    (xe : Q x e) (incl : ∀ t, Q e t → ¬ ¬ Q x t) : SameRow Q x e := by
  obtain ⟨a,_,_,diff,p,ea,_⟩ := move
  obtain ⟨b,xb⟩ := p.1.1 x
  have along : Aligned Q e b := by
    apply rw_align
    right
    rintro ⟨t,et,bt⟩
    apply incl t et
    intro xt
    have fixed := ge_touch (p.1.aligned xb) xt bt
    exact diff (ge_pass sym p xb fixed ea ⟨e,xe,loop⟩)
  exact am_rev (ge_touch ((p.1.2.2 xb e).mpr along) loop xe)

/-- Rotate the corner and project it onto the second axis. Move the
    first mark with the same paired change to recover the input a. -/
theorem short_corner (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (de : Q d e) (df : Q d f) (c : X) :
    ∃ a b, Contact.A Q e a ∧ sx_quiet Q f a ∧ Contact.A Q f b ∧
      Contact.Agree Q d a b ∧ Contact.Agree Q f b c := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨v,cv⟩ := rot.1.left c
  obtain ⟨u,eu,vu⟩ := raw_projection sym loop whole v
  obtain ⟨b,bu⟩ := rot.1.right u
  have fb := frame_direction.mpr ((ir_aligned rot.1 fe bu).mpr (frame_direction.mp eu))
  have cb := hs_turn_same rot.1.flip fe cv bu ((frame_directional sym).mp vu)
  have bc := (frame_directional sym).mpr (show Same Q f b c from fun t ft => (cb t ft).symm)
  rcases contact_reach sym loop run (frame_direction.mp eu) with z|⟨H,_,p,h⟩
  · have blank := (rot.1.origin bu).mpr z
    exact ⟨b,b,.inr (fun ⟨t,_,bt⟩ => blank t bt),fun t _ => blank t,fb,
      fun _ _ => Iff.rfl,bc⟩
  have q := ir_pair rot.1.flip p
  have step : ir_push (fun x y => R y x) H f b := ⟨e,u,fe,bu,h⟩
  obtain ⟨a,ea⟩ := q.1.1 e
  have ab := hs_pair_same sym (rb_shift_back q) ea step
    (rb_shift_meet sym (sym _ _ de) (sym _ _ df))
  have fa := oc_quiet sym q ea (show sx_quiet Q f e from fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))
  exact ⟨a,b,frame_direction.mpr ((q.1.2.2 ea e).mp am_unit),fa,fb,
    (frame_directional sym).mpr ab,bc⟩

/-- Every point missed by both marks can be reported at the same
    axial input. A blank output is among these reports. -/
theorem short_reports (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (zero : Origin Q o) (de : Q d e) (df : Q d f) :
    ∃ a, Contact.A Q e a ∧ ∀ x, sx_quiet Q e x → sx_quiet Q f x → LocalStep Q e f a x := by
  obtain ⟨c,dc⟩ := rot.1.left d
  obtain ⟨a,b,ea,fa,fb,ab,bc⟩ := short_corner sym loop whole rot fe de df c
  refine ⟨a,ea,?_⟩
  intro x ex fx
  have ax : Contact.Agree Q f a x := (frame_directional sym).mpr (fun t ft =>
    ⟨fun h => (fa t ft h).elim,fun h => (fx t ft h).elim⟩)
  have oc : Contact.Agree Q d o c := fun t dt =>
    ⟨fun h => (zero t h).elim,fun h =>
      (rot.2 d c dc t (total_aligned_flip (frame_direction.mp dt)) (sym _ _ h)).elim⟩
  have xo : Contact.Agree Q e x o := (frame_directional sym).mpr (fun t et =>
    ⟨fun h => (ex t et h).elim,fun h => (zero t h).elim⟩)
  exact ⟨d,de,df,ax,a,b,c,o,ea,fun _ _ => Iff.rfl,fb,ab,(rot.1.edge dc fe).mp df,bc,
    .inr (fun ⟨t,_,ot⟩ => zero t ot),oc,xo⟩

/-- Compare two outputs of one axial input, only in directions
    touching the unit. The blank and the input recovered from a
    rotated corner suffice to force the entire transverse fibre. -/
theorem local_short_fibre (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (turn : ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n)
    (test : ∀ k a u v, Q k e → Contact.A Q e a → LocalStep Q e f a u →
      LocalStep Q e f a v → Contact.Agree Q k u v) :
    ∀ x, Contact.Agree Q f x e → Contact.A Q e x := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  have possible := short_corner_possible sym loop rot fe
  have base : sx_quiet Q f e := fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et)
  have pin (x : X) (xe : Q x e) (fx : sx_quiet Q f x) : SameRow Q x e := by
    have same : Contact.Agree Q f x e := (frame_directional sym).mpr (fun t ft =>
      ⟨fun h => (fx t ft h).elim,fun h => (base t ft h).elim⟩)
    apply short_inclusion sym loop (early_orbit loop turn).2 xe
    intro t et miss
    apply possible
    rintro ⟨d,de,df⟩
    have oe : LocalStep Q e f o e := ⟨d,de,df,local_origin sym loop zero rot fe⟩
    have ox : LocalStep Q e f o x := ⟨d,de,df,local_at_blank sym loop zero rot fe xe same⟩
    have eo : Contact.A Q e o := .inr (fun ⟨k,_,ok⟩ => zero k ok)
    exact miss ((test t o e x (sym _ _ et) eo oe ox t (.inl (fun _ => Iff.rfl))).mp et)
  intro x fx
  have miss : sx_quiet Q f x := fun t ft xt =>
    base t ft ((fx t (frame_direction.mpr (rw_align ft))).mp xt)
  rcases pin_split sym loop whole pin miss with along|ex
  · exact frame_direction.mpr along
  right
  rintro ⟨t,et,xt⟩
  apply possible
  rintro ⟨d,de,df⟩
  obtain ⟨a,ea,out⟩ := short_reports sym loop whole rot fe zero de df
  have ao := out o (fun t _ => zero t) (fun t _ => zero t)
  have ax := out x ex miss
  exact zero t ((test t a x o (sym _ _ et) ea ax ao t (.inl (fun _ => Iff.rfl))).mp xt)

#print axioms short_corner_possible
#print axioms short_inclusion
#print axioms short_corner
#print axioms short_reports
#print axioms local_short_fibre
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

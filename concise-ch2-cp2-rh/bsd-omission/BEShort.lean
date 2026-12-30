import BEAfter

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

theorem be_earlier (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ne : ¬ SameRow Q p e)
    (nn : ¬ SameRow Q n o)
    (hi : rc_count Q e o i) (near : BENear Q e o p n i) : Smaller Q e o i n := by
  obtain ⟨b,_,_,pi',⟨d,hd,bd⟩,_⟩ := near
  have hn := count_add w (count_mul w hp hi pi') hd bd
  rcases hs_row_cases w i o with io|ni
  · exact ⟨n,hn,nn,an_swap w ((rc_add_zero w io).mpr am_refl)⟩
  obtain ⟨a,ha,na,ia⟩ := cd_drop w hi hp (aq_live w pi' np ni)
    (aq_comm w pi' (cd_axis w hi)) ne
  obtain ⟨c,ac⟩ := (an_group w).reversible.toProbeSum.total a d
  exact ⟨c,count_add w ha hd ac,fun co => na
    (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl co).mp ac)).1,az_rotate w ia ac bd⟩

theorem be_blank (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (no : SameRow Q n o) (read : BOTotal Q e o F n u) : BEBox Q e o k r n u := by
  have uo := bk_empty w no read
  exact ⟨o,o,o,am_move w (am_zero_right w (cd_axis w hk)) am_refl (am_rev uo) am_refl,
    am_move w am_zero_left (am_rev no) am_refl am_refl,
    am_zero_right w (cd_axis w hr),be_self w (rc_null am_refl)⟩

theorem be_short (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ne : ¬ SameRow Q p e)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (pk : am_mul Q e o p k j) (pj : am_mul Q e o p j l)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (earlier : ∀ i u, rc_count Q e o i → Smaller Q e o i n →
      BOTotal Q e o F i u → BEBox Q e o k r i u)
    (f1 : BKAt Q e o F n p y) (f2 : BKAt Q e o (BKStride Q e o F p) n p z) :
    BEBox Q e o j r n y ∧ BEBox Q e o l r n z := by
  have hj := count_mul w hp hk pk
  refine ⟨be_stride w data hp np hk hr pk hn nn (fun i u hi near =>
    earlier i u hi (be_earlier w hp np ne nn hi near)) f1,
    be_stride w (bk_stride w data hp np) hp np hj hr pj hn nn ?_ f2⟩
  intro i v hi near got
  rcases hs_row_cases w i o with io|ni
  · exact be_blank w hj hr io got
  obtain ⟨a,ha,na,ia⟩ := be_earlier w hp np ne nn hi near
  refine be_stride w data hp np hk hr pk hi ni ?_ got
  intro b x hb old
  obtain ⟨d,hd,nd,bd⟩ := be_earlier w hp np ne ni hb old
  obtain ⟨s,da⟩ := (an_group w).reversible.toProbeSum.total d a
  exact earlier b x hb ⟨s,count_add w hd ha da,fun so => nd
    (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl so).mp da)).1,az_rotate w bd da ia⟩

#print axioms be_earlier
#print axioms be_blank
#print axioms be_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

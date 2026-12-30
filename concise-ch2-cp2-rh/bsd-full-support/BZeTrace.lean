import BZdModel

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- For p different from two, p(p−2) reaches at least p and hence
    at least three. Thus p²−3 contains 2p. -/
theorem bze_trace_radius (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e v) (odd : ¬ SameRow Q p v)
    (three : IntrinsicSum Q v e g) (pp : am_mul Q e o p p q)
    (add : IntrinsicSum Q p p r) :
    ∃ d, rc_count Q e o d ∧ IntrinsicSum Q d g q ∧ Within Q e o g r ∧ Within Q e o r d := by
  obtain ⟨i,hi,ie⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ni : ¬ SameRow Q i o := fun io =>
    hp.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ie)))
  obtain ⟨k,hk,ke⟩ := (rc_cases hi).resolve_left ni
  have kv := az_rotate w ke two ie
  have nk : ¬ SameRow Q k o := fun ko => odd (am_rev ((rc_add_zero w ko).mp (an_swap w kv)))
  obtain ⟨b,hb,eb⟩ := be_pos w hk nk
  have gp : Within Q e o g p := ⟨b,hb,defect_assoc w three eb (an_swap w kv)⟩
  obtain ⟨j,_,pk⟩ := cd_mul w hp.1 hk
  have pj := be_mono w hp.1 (be_pos w hk nk) (am_one_right w (cd_axis w hp.1)) pk
  obtain ⟨z,hz,gz⟩ := within_trans w gp pj
  have jr := ad_right w (an_group w) kv (aq_comm w pk (cd_axis w hk))
    ((ri_double w two).mpr add) pp
  obtain ⟨d,rz⟩ := (an_group w).reversible.toProbeSum.total r z
  exact ⟨d,count_add w (count_add w hp.1 hp.1 add) hz rz,
    defect_assoc w rz (an_swap w gz) (an_swap w jr),
    within_trans w gp ⟨p,hp.1,add⟩,z,hz,rz⟩

/-- Read the opposite filter on G. The resulting filter on F has
    spacing q=p² and radius q−3 for its signed coefficient. -/
theorem bze_trace (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e v) (odd : ¬ SameRow Q p v)
    (three : IntrinsicSum Q v e g) (pp : am_mul Q e o p p q) :
    ∃ d, rc_count Q e o d ∧ IntrinsicSum Q d g q ∧
      ∀ a F G, BOData Q e o F → BOData Q e o G → Box Q e o a p → BEFilter Q e o p a F G →
        ∃ b c H, Box Q e o b p ∧ Box Q e o c d ∧ BOData Q e o H ∧
          BEFilter Q e o p b G H ∧ BEFilter Q e o q c F H := by
  have grp := an_group w
  obtain ⟨r,add⟩ := grp.reversible.toProbeSum.total p p
  obtain ⟨d,hd,dg,gr,rd⟩ := bze_trace_radius w hp two odd three pp add
  refine ⟨d,hd,dg,?_⟩
  intro a F G data out box rel
  have ha := be_integer w box
  obtain ⟨s,aa,_⟩ := am_total w (bx_box_axis w box) a
  obtain ⟨c,sum⟩ := grp.reversible.onto r s
  have bound := be_trace_box w (count_add w hp.1 hp.1 add) (whole_square w ha aa)
    (bk_upper w (bq_box_mul w box box aa pp)) dg gr rd sum
  obtain ⟨b,ab⟩ := grp.reversible.onto a o
  obtain ⟨H,hH,rev,even⟩ := be_square w data out hp.1 hp.2.1 ha rel pp aa add sum ab
  exact ⟨b,c,H,be_neg w ab box,bound,hH,rev,even⟩

#print axioms bze_trace_radius
#print axioms bze_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import RHPacketTraceGram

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

/-- All three power traces are unique on the recovered scalar axis.
    The intermediate columns of the square are unique as well. -/
theorem packet_trace_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    {F G H : X × X × X} (hf : hp_axes Q e F) (hg : hp_axes Q e G) (hh : hp_axes Q e H)
    (one : PacketTraces Q e o F G H d p q) (two : PacketTraces Q e o F G H a b c) :
    d = a ∧ p = b ∧ q = c := by
  have sum {a b c i j : X} (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c)
      (left : PacketSum Q a b c i) (right : PacketSum Q a b c j) : i = j := by
    obtain ⟨u,bu,au⟩ := left
    obtain ⟨v,bv,av⟩ := right
    have uv := (an_group w).single bu bv
    exact pin (rw_exact pin (an_sum_axis w ra (an_sum_axis w rb rc bv) av))
      ((an_group w).single ((ag_rows w am_refl uv am_refl).mp au) av)
  have dot {A B : X × X × X} {i j : X} (hb : hp_axes Q e B)
      (left : hp_dot Q e o A B i) (right : hp_dot Q e o A B j) : i = j :=
    pin (rw_exact pin (hp_dot_axis w hb right)) (hp_dot_unique w left right)
  have row₁ : hp_axes Q e (F.1,G.1,H.1) := ⟨hf.1,hg.1,hh.1⟩
  have row₂ : hp_axes Q e (F.2.1,G.2.1,H.2.1) := ⟨hf.2.1,hg.2.1,hh.2.1⟩
  have row₃ : hp_axes Q e (F.2.2,G.2.2,H.2.2) := ⟨hf.2.2,hg.2.2,hh.2.2⟩
  have column {A U V : X × X × X} (left : hp_mulVec Q e o F G H A U)
      (right : hp_mulVec Q e o F G H A V) : U = V :=
    Prod.ext (dot row₁ left.1 right.1)
      (Prod.ext (dot row₂ left.2.1 right.2.1) (dot row₃ left.2.2 right.2.2))
  obtain ⟨first,U,V,W,i,j,k,fu,gv,hw,second,ui,vj,wk,third⟩ := one
  obtain ⟨first',U',V',W',i',j',k',fu',gv',hw',second',ui',vj',wk',third'⟩ := two
  cases column fu fu'
  cases column gv gv'
  cases column hw hw'
  cases dot row₁ ui ui'
  cases dot row₂ vj vj'
  cases dot row₃ wk wk'
  exact ⟨sum hf.1 hg.2.1 hh.2.2 first first',
    sum (hp_vec_axes w hf hg hh fu).1 (hp_vec_axes w hf hg hh gv).2.1
      (hp_vec_axes w hf hg hh hw).2.2 second second',
    sum (hp_dot_axis w row₁ ui) (hp_dot_axis w row₂ vj) (hp_dot_axis w row₃ wk) third third'⟩

/-- The datum supplies the normalization domain of both affine charts
    and the first three traces on a common marked frame. The signed
    form in the interior uses the positive leading coordinate convention.
    Unit representatives, when used, are produced by the theorem. -/
def PacketTraceLaws (Q : X → X → Prop) (e o : X) :=
  let positive (sign : Bool) (A : X × X) :=
    ∃ i, hs_form Q e o sign A A i ∧ ro_positive Q e o i
  let live (sign : Bool) (A : X × X) :=
    Aligned Q e A.1 ∧ ¬ hs_form Q e o sign A A o
  (∀ x, positive true (e,x) ∧ (positive false (e,x) ↔ rball Q e o x)) ∧
  (∀ sign A, positive sign A → live sign A) ∧
  (∀ F G H d p q a b c, hp_axes Q e F → hp_axes Q e G → hp_axes Q e H →
    PacketTraces Q e o F G H d p q → PacketTraces Q e o F G H a b c →
    d = a ∧ p = b ∧ q = c) ∧
  ∀ sign A B C,
    let F := hs_form Q e o sign
    (live sign A → live sign B → live sign C →
      ∃ a b c r d, GramTriangle Q e o sign A B C a b c r d) ∧
    ∀ a b c r d, GramTriangle Q e o sign A B C a b c r d →
      PacketTraceTriangle Q e o (OutgoingRatio Q e o F) A B C a b c r d ∧
      (F A A e → F B B e → F C C e → PacketTraceTriangle Q e o F A B C a b c r d) ∧
      (positive sign A → positive sign B → positive sign C →
        ∃ i j k U V W, hs_smul Q e o i U A ∧ hs_smul Q e o j V B ∧ hs_smul Q e o k W C ∧
          ¬ SameRow Q i o ∧ ¬ SameRow Q j o ∧ ¬ SameRow Q k o ∧
          F U U e ∧ F V V e ∧ F W W e ∧ PacketTraceTriangle Q e o F U V W a b c r d ∧
          PacketTraceTriangle Q e o (Amplitude Q e o F) A B C a b c r d)

theorem packet_trace_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    PacketTraceLaws Q e o := by
  unfold PacketTraceLaws
  intro positive live
  refine ⟨?_,?_,fun _ _ _ _ _ _ _ _ _ => packet_trace_unique w pin,?_⟩
  · intro x
    obtain ⟨a,plus⟩ := hs_total w true am_unit am_unit x x
    obtain ⟨b,minus⟩ := hs_total w false am_unit am_unit x x
    exact ⟨⟨a,plus,compact_positive w plus⟩,
      fun ⟨_,h,p⟩ => (hs_ball w h).mpr p,fun h => ⟨b,minus,(hs_ball w minus).mp h⟩⟩
  · rintro sign A ⟨_,aa,pa⟩
    exact ⟨(hs_args w aa).1,fun az => pa.2 (hs_unique w aa az)⟩
  intro sign A B C F
  refine ⟨fun aa bb cc => gram_triangle_total w sign aa.1 bb.1 cc.1 aa.2 bb.2 cc.2,?_⟩
  intro a b c r d tri
  exact ⟨packet_trace_gram w pin tri,packet_trace_unit w pin tri,packet_trace_signed w pin tri⟩

theorem packet_trace_return (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧ PacketTraceLaws Q e o ∧
      hs_member K L (PacketTraceLaws Q e o) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have laws := packet_trace_laws w pin
  exact ⟨e,o,K,L,s,ra_origin w,laws,(hs_member_rule s _).mp laws⟩

theorem packet_trace_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧ PacketTraceLaws Q e o ∧
      hs_member K L (PacketTraceLaws Q e o) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,packet_trace_return h⟩

#print axioms packet_trace_unique
#print axioms PacketTraceLaws
#print axioms packet_trace_laws
#print axioms packet_trace_return
#print axioms packet_trace_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

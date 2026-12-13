import NativeBasisMeasure

/-! Complete a fragment that already witnesses the origin tests. The
extension keeps the measured entries and its own contact relation
recovers the same edges. A shared diagonal fixes the measurement tag. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin)
open Flow (Flow.Contact Channel Decodes Rebuild Fragment IsQuadrance)
variable {X : Type} {Q : X → X → Prop} {A B C : X → X → X → Prop}
variable {e f i o u v w z a b c d : X}

structure Sparse (A : X → X → X → Prop) (e f i o : X) : Prop where
  fragment : Fragment A e f i
  origin : Origin (Flow.Contact A) o
  equal : Matches A o e i
  column : Column (Flow.Contact A) e o A
  cover : Coverage (Flow.Contact A) e i
  limits : SelectedLimits (Flow.Contact A) e f i

theorem Measured.sparse (m : Measured Q e f i o A) : Sparse A e f i o := by
  have n := m.feedback
  exact ⟨(Flow.channel_recovery m.inputs m.reached m.channel).2.1,n.origin,n.equal,
    n.column,n.cover,n.limits⟩

namespace Sparse
variable (s : Sparse A e f i o)
include s

theorem lift (channel : Channel (Flow.Contact A) e B)
    (ext : ∀ x y a, A x y a → B x y a) : Measured (Flow.Contact A) e f i o B := by
  have preserve {x y} : Matches A o x y → Matches B o x y :=
    fun ⟨t,hx,hy⟩ => ⟨t,ext _ _ _ hx,ext _ _ _ hy⟩
  refine ⟨s.fragment.geometry,s.origin,channel,preserve s.equal,?_,s.cover,s.limits⟩
  intro x k
  obtain ⟨y,ry,m⟩ := s.column x k
  exact ⟨y,ry,preserve m⟩

theorem decode : ∃ B, Measured (Flow.Contact A) e f i o B ∧
    (∀ x y a, A x y a → B x y a) ∧ Decodes (Flow.Contact A) e B := by
  have full : ∃ B, Channel (Flow.Contact A) e B ∧ (∀ x y a, A x y a → B x y a) := by
    rcases s.fragment.correct with qu|sp
    · exact ⟨Projective.quadrance (Flow.Contact A) e true, .inl (fun _ _ _ => Iff.rfl),
        fun _ _ _ h => qu h⟩
    · exact ⟨Projective.spread (Flow.Contact A) e true, .inr (fun _ _ _ => Iff.rfl),
        fun _ _ _ h => sp h⟩
  obtain ⟨B,ch,ext⟩ := full
  have m := s.lift ch ext
  exact ⟨B,m,ext,(Flow.channel_recovery m.inputs m.reached ch).1⟩

theorem extend : ∃ B, Measured (Flow.Contact A) e f i o B ∧
    (∀ x y a, A x y a → B x y a) ∧ Equivalent (Flow.Contact A) (Flow.Contact B) := by
  obtain ⟨B,m,ext,d⟩ := s.decode
  exact ⟨B,m,ext,d.contact⟩

theorem inputs : Three (Flow.Contact A) e f i := by
  obtain ⟨_,m,_⟩ := s.extend
  exact m.inputs

theorem reached : ReachedStep (Flow.Contact A) e f i := by
  obtain ⟨_,m,_⟩ := s.extend
  exact m.reached

theorem full (total : ∀ x y, ∃ a, A x y a) : Measured (Flow.Contact A) e f i o A := by
  obtain ⟨B,m,ext,_⟩ := s.extend
  have eq (x y t : X) : A x y t ↔ B x y t := by
    refine ⟨ext _ _ _,fun ht => ?_⟩
    obtain ⟨a,ha⟩ := total x y
    exact m.sparse.fragment.single ht (ext _ _ _ ha) ▸ ha
  exact s.lift (m.channel.imp (fun q x y a => (eq x y a).trans (q x y a))
    (fun t x y a => (eq x y a).trans (t x y a))) (fun _ _ _ h => h)

theorem unique (m : Measured (Flow.Contact A) u v w z B)
    (ext : ∀ x y a, A x y a → B x y a) (x y q t : X) :
    Rebuild B x y q t ↔ Rebuild A x y q t := by
  obtain ⟨d,p,_⟩ := Flow.channel_recovery m.inputs m.reached m.channel
  exact s.fragment.unique p ext d.contact x y q t

theorem tag (m : Measured (Flow.Contact A) u v w z B)
    (ext : ∀ x y a, A x y a → B x y a) : IsQuadrance B ↔ IsQuadrance A := by
  have dec := (Flow.channel_recovery m.inputs m.reached m.channel).1
  constructor
  · intro isq
    obtain ⟨r,x,hx⟩ := s.fragment.reference
    rcases (dec.diagonal r).mp ⟨x,ext _ _ _ hx⟩ with ⟨_,zero⟩|⟨notq,_⟩
    · exact ⟨r,⟨x,hx⟩,zero⟩
    · exact False.elim (notq isq)
  · rintro ⟨r,⟨x,hx⟩,zero⟩
    exact ⟨r,⟨x,ext _ _ _ hx⟩,(dec.contact.origin r).mp zero⟩

theorem entry (m : Measured (Flow.Contact A) u v w z B)
    (ext : ∀ x y a, A x y a → B x y a) (x y a : X) :
    B x y a ↔ (IsQuadrance A ∧ ∃ t, Rebuild A x y a t) ∨
      (¬ IsQuadrance A ∧ ∃ q, Rebuild A x y q a) := by
  obtain ⟨dec,_,qu,sp⟩ := Flow.channel_recovery m.inputs m.reached m.channel
  have pair (q t : X) := (s.unique m ext x y q t).symm.trans (dec.read x y q t)
  have tag := s.tag m ext
  constructor
  · intro h
    rcases m.channel with g|g
    · obtain ⟨t,k⟩ := (g x y a).mp h
      exact .inl ⟨tag.mp (qu.mpr g),t,(pair a t).mpr k⟩
    · obtain ⟨q,k⟩ := (g x y a).mp h
      exact .inr ⟨fun isq => sp.mpr g (tag.mpr isq),q,(pair q a).mpr k⟩
  · rintro (⟨isq,t,k⟩|⟨notq,q,k⟩)
    · exact (qu.mp (tag.mpr isq) x y a).mpr ⟨t,(pair a t).mp k⟩
    · exact (sp.mp (fun isq => notq (tag.mp isq)) x y a).mpr ⟨q,(pair q a).mp k⟩

theorem unique_channel (m : Measured (Flow.Contact A) u v w z B)
    (n : Measured (Flow.Contact A) a b c d C) (ext : ∀ x y a, A x y a → B x y a)
    (more : ∀ x y a, A x y a → C x y a) : Agree B C :=
  fun x y t => (s.entry m ext x y t).trans (s.entry n more x y t).symm

#print axioms Sparse
#print axioms Measured.sparse
#print axioms lift
#print axioms decode
#print axioms extend
#print axioms inputs
#print axioms reached
#print axioms full
#print axioms unique
#print axioms tag
#print axioms entry
#print axioms unique_channel
end Sparse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis

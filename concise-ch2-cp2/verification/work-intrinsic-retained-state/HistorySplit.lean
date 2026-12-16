import HistoryMass

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Plus)

variable {X : Type} {K : X → X → X → Prop}
variable {e f o a b c : X}

open Growth Release Temperature

/-- At each numeral the retained stage and its new labels contribute disjointly.
The later stage contributes the same weight whenever either side does. -/
theorem partial_split (law : ReturnsAt K e f o) {i n j k : Nat} (le : n ≤ j)
    (a0 : PartialSum (Links K) e f (fun x w => Weight K e f x i w) (Growth.Stage K n) k a)
    (b0 : PartialSum (Links K) e f (fun x w => Weight K e f x i w)
      (fun x => Growth.Stage K j x ∧ ¬ Growth.Stage K n x) k b)
    (c0 : PartialSum (Links K) e f (fun x w => Weight K e f x i w) (Growth.Stage K j) k c) :
    Plus (Links K) e f a b c := by
  have p := (Release.geometry law).1
  have op := Seed.moves p.incidence p.moves
  induction k generalizing a b c with
  | zero =>
    obtain ⟨x,hx,ha⟩ := a0
    obtain ⟨y,hy,hb⟩ := b0
    obtain ⟨z,hz,hc⟩ := c0
    have eqx := p.pin hx
    subst x
    have eqy := p.pin hy
    subst y
    have eqz := p.pin hz
    subst z
    have old : Growth.Stage K n o := Growth.later (Nat.zero_le n) p.origin
    obtain ⟨_,wa⟩ := ha.resolve_right (fun h => h.1 old)
    obtain ⟨_,ob⟩ := hb.resolve_left (fun h => h.1.2 old)
    obtain ⟨_,wc⟩ := hc.resolve_right (fun h => h.1 (Growth.later le old))
    obtain ⟨_,_,_,_,only⟩ := weight law o i
    have eqa := (only _ wa).trans (only _ (reference law i)).symm
    subst a
    have eqc := (only _ wc).trans (only _ (reference law i)).symm
    subst c
    exact op.plus_zero (.inl rfl) ob
  | succ k ih =>
    obtain ⟨x,hx,ha⟩ := a0
    obtain ⟨y,hy,hb⟩ := b0
    obtain ⟨z,hz,hc⟩ := c0
    obtain ⟨_,_,_,unique⟩ := index_value p (k+1)
    have eqy := (unique _ hy).trans (unique _ hx).symm
    subst y
    have eqz := (unique _ hz).trans (unique _ hx).symm
    subst z
    obtain ⟨_,_,_,_,only⟩ := weight law x i
    rcases ha with ⟨old,u,w,sa,wa,aw⟩|⟨no,sa⟩
    · obtain ⟨_,sb⟩ := hb.resolve_left (fun h => h.1.2 old)
      obtain ⟨_,v,t,sc,wc,cw⟩ := hc.resolve_right (fun h => h.1 (Growth.later le old))
      obtain rfl := (only _ wa).trans (only _ wc).symm
      exact op.commute p.origin (add_chain p (op.commute p.origin (ih sa sb sc)) aw cw)
    rcases hb with ⟨fresh,u,w,sb,wb,bw⟩|⟨absent,sb⟩
    · obtain ⟨_,v,t,sc,wc,cw⟩ := hc.resolve_right (fun h => h.1 fresh.1)
      obtain rfl := (only _ wb).trans (only _ wc).symm
      exact add_chain p (ih sa sb sc) bw cw
    obtain ⟨_,sc⟩ := hc.resolve_left (fun h => absent ⟨h.1,no⟩)
    exact ih sa sb sc

/-- Mass gained between arbitrary stages is the mass of the set difference. -/
theorem split_later (law : ReturnsAt K e f o) {i n j : Nat} (le : n ≤ j)
    (a0 : Mass (Links K) e f (fun x w => Weight K e f x i w) (Growth.Stage K n) a)
    (b0 : Mass (Links K) e f (fun x w => Weight K e f x i w)
      (fun x => Growth.Stage K j x ∧ ¬ Growth.Stage K n x) b)
    (c0 : Mass (Links K) e f (fun x w => Weight K e f x i w) (Growth.Stage K j) c) :
    Plus (Links K) e f a b c := by
  obtain ⟨p,anc,_⟩ := Release.geometry law
  obtain ⟨r,ca,sa⟩ := a0
  obtain ⟨s,cb,sb⟩ := b0
  obtain ⟨t,cc,sc⟩ := c0
  have left : r ≤ r+s+t := Nat.le_trans (Nat.le_add_right r s) (Nat.le_add_right (r+s) t)
  have mid : s ≤ r+s+t := Nat.le_trans (Nat.le_add_left s r) (Nat.le_add_right (r+s) t)
  exact partial_split law le (pad p anc ca sa left) (pad p anc cb sb mid)
    (pad p anc cc sc (Nat.le_add_left t (r+s)))

/-- The mass of the next stage is exactly the old mass plus the mass of
the labels appearing for the first time. -/
theorem split (law : ReturnsAt K e f o) {i n : Nat}
    (a0 : Mass (Links K) e f (fun x w => Weight K e f x i w) (Growth.Stage K n) a)
    (b0 : Mass (Links K) e f (fun x w => Weight K e f x i w) (Layer K n) b)
    (c0 : Mass (Links K) e f (fun x w => Weight K e f x i w) (Growth.Stage K (n+1)) c) :
    Plus (Links K) e f a b c := by
  exact split_later law (Nat.le_succ n) a0 b0 c0

#print axioms partial_split
#print axioms split_later
#print axioms split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History

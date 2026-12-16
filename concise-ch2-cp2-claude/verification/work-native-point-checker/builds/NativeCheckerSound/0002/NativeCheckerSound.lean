import NativeCheckerLanguage

/-! Semantic preservation over arbitrary point programs. The proof
only needs to recognize high outputs in existing gates. In particular
it does not ask for a decision procedure for equality on the carrier. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.PointCheck
open NativeIncidencePlane (Origin Both EitherBit)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X}
variable {xs ys ks : List X} {T : Program X} {r : Step X}

structure GateRead (Q : X → X → Prop) (e f : X) : Prop where
  separate : ¬ Origin Q e
  disjunction : ∀ a b c, EitherBit Q e f a b c → (c=e ↔ a=e ∨ b=e)
  conjunction : ∀ a b c, Both Q e f a b c → (c=e ↔ a=e ∧ b=e)

theorem gate_read (h : Three Q e f i) : GateRead Q e f := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  refine ⟨p.unit_from_reflection r,?_,?_⟩
  · intro a b c g
    obtain ⟨u,rfl⟩ := (h.bit_iff ho a).mp g.1
    obtain ⟨v,rfl⟩ := (h.bit_iff ho b).mp g.2.1
    obtain rfl := (h.bit_or ho u v c).mp g
    cases u <;> cases v
    · exact ⟨Or.inl,fun k => k.elim id id⟩
    · exact ⟨Or.inr,fun _ => rfl⟩
    · exact ⟨Or.inl,fun _ => rfl⟩
    · exact ⟨Or.inl,fun _ => rfl⟩
  · intro a b c g
    obtain ⟨u,rfl⟩ := (h.bit_iff ho a).mp g.1
    obtain ⟨v,rfl⟩ := (h.bit_iff ho b).mp g.2.1
    obtain rfl := (h.bit_and ho u v c).mp g
    cases u <;> cases v
    · exact ⟨fun k => ⟨k,k⟩,And.left⟩
    · exact ⟨fun k => ⟨k,rfl⟩,And.left⟩
    · exact ⟨fun k => ⟨rfl,k⟩,And.right⟩
    · exact ⟨fun _ => ⟨rfl,rfl⟩,And.left⟩

theorem locate_mem (g : Locate Q e f T x r) : r ∈ T := by
  induction T generalizing x with
  | nil => exact False.elim g
  | cons a t ih =>
    rcases g with ⟨_,rfl⟩|⟨_,_,next⟩
    · exact .head _
    · exact .tail _ (ih next)

namespace GateRead
variable (d : GateRead Q e f)
include d

theorem same (g : Same Q e x y z) : z=e ↔ x=y := by
  rcases g with ⟨eq,high⟩|⟨ne,low⟩
  · exact ⟨fun _ => eq,fun _ => high⟩
  · exact ⟨fun eq => False.elim (d.separate (eq ▸ low)),fun eq => False.elim (ne eq)⟩

theorem contains (g : Contains Q e f x xs z) : z=e ↔ x ∈ xs := by
  induction xs generalizing z with
  | nil =>
    change Origin Q z at g
    exact ⟨fun eq => False.elim (d.separate (eq ▸ g)),fun m => nomatch m⟩
  | cons y ys ih =>
    obtain ⟨_,_,test,tail,gate⟩ := g
    apply (d.disjunction _ _ _ gate).trans
    constructor
    · rintro (a|b)
      · exact (d.same test).mp a ▸ List.Mem.head _
      · exact .tail _ ((ih tail).mp b)
    · intro m
      cases m with
      | head => exact .inl ((d.same test).mpr rfl)
      | tail _ hm => exact .inr ((ih tail).mpr hm)

theorem covers (g : Covers Q e f xs ys z) : z=e ↔ ∀ y, y ∈ ys → y ∈ xs := by
  induction ys generalizing z with
  | nil => exact ⟨(fun _ _ m => nomatch m),fun _ => g⟩
  | cons y ys ih =>
    obtain ⟨_,_,found,tail,gate⟩ := g
    apply (d.conjunction _ _ _ gate).trans
    constructor
    · rintro ⟨a,b⟩ v m
      cases m with
      | head => exact (d.contains found).mp a
      | tail _ hm => exact (ih tail).mp b _ hm
    · intro all
      exact ⟨(d.contains found).mpr (all y (.head _)),(ih tail).mpr (fun _ m => all _ (.tail _ m))⟩

theorem replay (g : Replay Q e f T xs ks ys) (V : X → Prop)
    (valid : ∀ r, r ∈ T → (∀ x, x ∈ r.1 → V x) → V r.2)
    (inputs : ∀ x, x ∈ xs → V x) : ∀ y, y ∈ ys → V y := by
  induction ks generalizing xs with
  | nil =>
    change xs=ys at g
    exact g ▸ inputs
  | cons k ks ih =>
    obtain ⟨r,loc,cover,tail⟩ := g
    have head := valid r (locate_mem loc) (fun x hx => inputs x ((d.covers cover).mp rfl x hx))
    apply ih tail
    intro x hx
    cases hx with
    | head => exact head
    | tail _ m => exact inputs _ m

end GateRead

theorem sound_of_gates (d : GateRead Q e f) (g : Accept Q e f T xs ys ks) (V : X → Prop)
    (valid : ∀ r, r ∈ T → (∀ x, x ∈ r.1 → V x) → V r.2)
    (inputs : ∀ x, x ∈ xs → V x) : ∀ y, y ∈ ys → V y := by
  obtain ⟨_,replay,cover⟩ := g
  exact fun y hy => d.replay replay V valid inputs y ((d.covers cover).mp rfl y hy)

theorem contains_read (h : Three Q e f i) (g : Contains Q e f x xs z) : z=e ↔ x ∈ xs :=
  (gate_read h).contains g

theorem covers_read (h : Three Q e f i) (g : Covers Q e f xs ys z) :
    z=e ↔ ∀ y, y ∈ ys → y ∈ xs :=
  (gate_read h).covers g

theorem covers_subset (h : Three Q e f i) (g : Covers Q e f xs ys e) :
    ∀ y, y ∈ ys → y ∈ xs :=
  (covers_read h g).mp rfl

theorem sound (h : Three Q e f i) (g : Accept Q e f T xs ys ks) (V : X → Prop)
    (valid : ∀ r, r ∈ T → (∀ x, x ∈ r.1 → V x) → V r.2)
    (inputs : ∀ x, x ∈ xs → V x) : ∀ y, y ∈ ys → V y :=
  sound_of_gates (gate_read h) g V valid inputs

#print axioms GateRead
#print axioms gate_read
#print axioms locate_mem
#print axioms GateRead.same
#print axioms GateRead.contains
#print axioms GateRead.covers
#print axioms GateRead.replay
#print axioms sound_of_gates
#print axioms contains_read
#print axioms covers_read
#print axioms covers_subset
#print axioms sound
end Concise.NativeIncidenceDiagram.LocalBook.PointCheck

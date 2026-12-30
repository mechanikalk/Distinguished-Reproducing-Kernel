import BCeCells
import BCeCount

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

/-- Distinct rational pairs. Neither membership on the cubic nor
    survival at a prime is required. -/
def BCeList (Q : X → X → Prop) (e o r i : X) (F : X → X → Prop) : Prop :=
  ∀ R : X → (X → X → Prop) → Prop,
    (∀ j, SameRow Q j o → R j (fun _ _ => False)) →
    (∀ j k H x y, R j H → IntrinsicSum Q j e k → BCeIn Q e o r x y →
      BCuFresh Q H x y → R k (BVInsert Q H x y)) → R i F

theorem bce_member (w : rw_marked Q e o f M D P)
    (list : BCeList Q e o r i F) (hit : F x y) : BCeIn Q e o r x y := by
  refine list (fun _ H => H x y → BCeIn Q e o r x y) (fun _ _ h => h.elim) ?_ hit
  rintro _ _ _ _ _ prev _ pair _ (old|⟨xa,yb⟩)
  · exact prev old
  exact bce_move w pair (am_rev xa) (am_rev yb)

/-- Every entry occupies exactly one distinct position. This
    statement also counts marks that fail the local equation. -/
theorem bce_marks (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (pp : am_mul Q e o p p m) (list : BCeList Q e o r i F) :
    ∃ s, CountRead Q e o (BVMarked Q e o p F) m i s ∧
      ∀ t, BVMarked Q e o p F t ∨ ¬ BVMarked Q e o p F t := by
  refine (list (fun j H => BCeList Q e o r j H ∧
    ∃ s, CountRead Q e o (BVMarked Q e o p H) m j s ∧
      ∀ t, BVMarked Q e o p H t ∨ ¬ BVMarked Q e o p H t) ?_ ?_).2
  · intro j jo
    have no : ∀ t, ¬ BVMarked Q e o p (fun _ _ => False) t :=
      fun _ ⟨_,_,bad,_⟩ => bad
    obtain ⟨a,s,read⟩ := count_read_exists (T:=BVMarked Q e o p (fun _ _ => False)) w
      (fun t _ => .inr (no t)) (count_mul w hp.1 hp.1 pp)
    have ao := bqp_empty w read (fun t hit => no t hit.2.2.2)
    exact ⟨fun _ base _ => base j jo,s,bce_read_move w read (am_trans ao (am_rev jo)),
      fun t => .inr (no t)⟩
  rintro j k H x y ⟨prev,s,read,test⟩ jk pair fresh
  obtain ⟨t,ht,nt,tm,cell⟩ := bce_seen w hp wide pp pair
  have unmarked : ¬ BVMarked Q e o p H t := by
    rintro ⟨u,v,uv,other⟩
    obtain ⟨xu,yv⟩ := bce_same w hp hr wide pair (bce_member w prev uv) cell other
    exact fresh u v uv xu yv
  obtain ⟨u,scan,_,decide⟩ := bce_count w hp pp read test ht nt tm cell unmarked jk
  exact ⟨fun R base step => step j k H x y (prev R base step) jk pair fresh,u,scan,decide⟩

#print axioms BCeList
#print axioms bce_member
#print axioms bce_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

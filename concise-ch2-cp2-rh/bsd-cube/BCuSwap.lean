import BCuDouble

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ u₁ v₁ t₁ p₁ q₁ s₁ : X}

/-- Keep the entire final closure, up to pointwise agreement. -/
def BCuMember (Q : X → X → Prop) (e o A B s : X) (C : X → Prop) (a b : X) : Prop :=
  ∃ H I, BVPick Q e o A B s H I ∧ (∀ z, C z ↔ H z) ∧ I a b

theorem bcu_extend (ij : IntrinsicSum Q i e j) (pt : BUPoint Q e o A B x y)
    (free : BUFree Q e o A B C x)
    (member : BCuMember Q e o A B i C a b) :
    BCuMember Q e o A B j (BUSpan Q e o A B C x) a b := by
  obtain ⟨H,I,pick,eq,hit⟩ := member
  exact ⟨_,_,fun R start more => more i j H I x y (pick R start more) ij pt
    (bcu_free eq free),bcu_sub eq,.inl hit⟩

/-- Every corner can be made one of the chosen generators without
    changing the depth or the family reached by the full chain. -/
theorem bcu_swap (w : rw_marked Q e o f M D P)
    (corners : BCuCorners Q e o A B s C F G) :
    ∀ a b, G a b → BCuMember Q e o A B s C a b := by
  refine (corners (fun s C F G => BCuCorners Q e o A B s C F G ∧
    (∀ a b, G a b → BCuMember Q e o A B s C a b)) ?_ ?_).2
  · exact fun _ io => ⟨fun _ start _ => start _ io,fun _ _ h => h.elim⟩
  rintro i j H I T U x b y ⟨prev,old⟩ ij pt free yb rule
  have pick := bcu_pick prev
  have sub := (bcu_inside w prev).2
  have add : BCuCorners Q e o A B j (BUSpan Q e o A B H x) (BVInsert Q I x b) U :=
    fun R start more => more i j H I T U x b y (prev R start more) ij pt free yb rule
  have closed := (bu_closed w (bv_forget w pick).1).2
  refine ⟨add,?_⟩
  intro a c hit
  rcases (rule a c).mp hit with (prior|last)|⟨u,v,z,t,_,_,uv,chord,az,ct⟩
  · exact bcu_extend ij pt free (old a c prior)
  · exact ⟨_,_,bcu_pick add,fun _ => Iff.rfl,.inr last⟩
  obtain ⟨other,same⟩ := bcu_exchange w closed free (sub u v uv) chord
  exact ⟨_,_,fun R start more => more i j H I z t (pick R start more) ij chord.2.2.1 other,
    same,.inr ⟨az,ct⟩⟩

#print axioms BCuMember
#print axioms bcu_extend
#print axioms bcu_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

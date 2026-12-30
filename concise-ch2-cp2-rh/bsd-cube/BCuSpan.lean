import BCuLift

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
variable {C' : X → Prop}

theorem bcu_span (w : rw_marked Q e o f M D P)
    (cu : C u) (chord : BCuChord Q e o A B x y u v z t m d) :
    BUSpan Q e o A B C x z ∧ BUSpan Q e o A B C z x :=
  ⟨fun _ closed inc hx => closed.2.2 x u z hx (inc u cu) (bcu_lines w chord).1,
    fun _ closed inc hz => closed.2.2 z u x hz (inc u cu) (bcu_lines w chord).2⟩

theorem bcu_outside (w : rw_marked Q e o f M D P)
    (closed : BUClosed Q e o A B C) (cx : ¬ C x)
    (cu : C u) (chord : BCuChord Q e o A B x y u v z t m d) : ¬ C z :=
  fun cz => cx ((bcu_span w cu chord).2 C closed (fun _ yes => yes) cz)

theorem bcu_sub
    (incl : ∀ t, C t ↔ C' t) (a : X) :
    BUSpan Q e o A B C x a ↔ BUSpan Q e o A B C' x a := by
  constructor
  · exact fun h R closed sub => h R closed (fun z cz => sub z ((incl z).mp cz))
  exact fun h R closed sub => h R closed (fun z cz => sub z ((incl z).mpr cz))

theorem bcu_free
    (incl : ∀ t, C t ↔ C' t) (free : BUFree Q e o A B C x) : BUFree Q e o A B C' x := by
  refine ⟨fun yes => free.1 ((incl x).mpr yes),?_⟩
  intro y new miss
  obtain ⟨z,yz,out,no⟩ := free.2 y ((bcu_sub incl y).mpr new) (fun yes => miss ((incl y).mp yes))
  exact ⟨z,(bcu_sub incl z).mp yz,fun yes => out ((incl z).mpr yes),
    fun zy => no ((bcu_sub incl y).mpr zy)⟩

/-- A point on the new side may itself be used as the new free
    generator. Each choice gives back the whole enlarged family. -/
theorem bcu_exchange (w : rw_marked Q e o f M D P)
    (closed : BUClosed Q e o A B C)
    (free : BUFree Q e o A B C x) (cu : C u)
    (chord : BCuChord Q e o A B x y u v z t m d) :
    BUFree Q e o A B C z ∧
    ∀ a, BUSpan Q e o A B C x a ↔ BUSpan Q e o A B C z a := by
  have both := bcu_span w cu chord
  exact ⟨bu_replace free both.1 (bcu_outside w closed free.1 cu chord),
    fun _ => ⟨bu_nested both.2,bu_nested both.1⟩⟩

#print axioms bcu_span
#print axioms bcu_outside
#print axioms bcu_sub
#print axioms bcu_free
#print axioms bcu_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

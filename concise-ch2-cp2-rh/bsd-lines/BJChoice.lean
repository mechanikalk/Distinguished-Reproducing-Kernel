import BJLaws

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


variable {g h A B C D' E F G H R S T U V W Y Z : X}
variable {J : X → X → Prop}

/-- Interchange the two comparisons on four measured answers. -/
theorem bj_interchange {A B R S : Prop} (da : A ∨ ¬ A) (ds : S ∨ ¬ S)
    (db : B ∨ ¬ B) (dr : R ∨ ¬ R) :
    ((A ↔ B) ↔ (R ↔ S)) ↔ ((A ↔ R) ↔ (B ↔ S)) := by
  have move : ∀ {a b r s : Prop}, (a ∨ ¬ a) → (s ∨ ¬ s) → (b ∨ ¬ b) → (r ∨ ¬ r) →
      ((a ↔ b) ↔ (r ↔ s)) → (a ↔ r) → (b ↔ s) := by
    intro a b r s ha hs hb hr eq ar
    constructor
    · intro yes
      rcases ha with pos|neg
      · exact (eq.mp ⟨fun _ => yes,fun _ => pos⟩).mp (ar.mp pos)
      rcases hs with pos|neg'
      · exact pos
      have rs : r ↔ s := ⟨fun r' => (neg (ar.mpr r')).elim,fun s' => (neg' s').elim⟩
      exact (neg ((eq.mpr rs).mpr yes)).elim
    intro yes
    rcases hr with pos|neg
    · exact (eq.mpr ⟨fun _ => yes,fun _ => pos⟩).mp (ar.mpr pos)
    rcases hb with pos|neg'
    · exact pos
    have ab : a ↔ b := ⟨fun a' => (neg (ar.mp a')).elim,fun b' => (neg' b').elim⟩
    exact (neg ((eq.mp ab).mpr yes)).elim
  exact ⟨fun h => ⟨move da ds db dr h,fun k => (move ds da dr db
    ⟨fun l => (h.mpr l.symm).symm,fun l => (h.mp l.symm).symm⟩ k.symm).symm⟩,
    fun h => ⟨move da ds dr db h,fun k => (move ds da db dr
      ⟨fun l => (h.mpr l.symm).symm,fun l => (h.mp l.symm).symm⟩ k.symm).symm⟩⟩

/-- All four assignments occur on the two live points of the
    original chord. This is a statement about the raw rule alone. -/
def BJChoice (Q : X → X → Prop) (e o n q c j : X) : Prop :=
  ∀ A B : Prop, (A ∨ ¬ A) → (B ∨ ¬ B) →
    ∃ J, BJRule Q e o n c J ∧ (J e q ↔ A) ∧ (J n j ↔ B)

theorem bj_choice (all : BFExact Q e o K L i p n q c W j k a)
    (ept : BJPoint Q e o c e q) (npt : BJPoint Q e o c n j)
    (trace : BJRule Q e o n c (fun x _ => BJTrace Q e o K L i p x))
    (even : BJRule Q e o n c (BFEven Q e o n c W)) : BJChoice Q e o n q c j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,et,es,ee,nt,ns,ne,_⟩ := all.2.2.1
  have no := fun h => es ((bj_trace all ept et).mp h)
  have yes := (bj_trace all npt nt).mpr ns
  intro A B da db
  rcases da with a'|na
  · rcases db with b'|nb
    · exact ⟨fun _ _ => A,fun _ _ _ _ _ _ _ _ _ _ =>
        ⟨fun _ => ⟨fun h => h,fun h => h⟩,fun _ => a'⟩,
        ⟨fun h => h,fun h => h⟩,⟨fun _ => b',fun _ => a'⟩⟩
    refine ⟨fun x y => BJTrace Q e o K L i p x ↔ BFEven Q e o n c W x y,?_,
      ⟨fun _ => a',fun _ => ⟨fun h => (no h).elim,fun h => (ee h).elim⟩⟩,
      ⟨fun h => (ne (h.mp yes)).elim,fun h => (nb h).elim⟩⟩
    intro x U y V z Z first last out line
    obtain ⟨tx,ex,_⟩ := bj_bits all first
    obtain ⟨ty,ey,_⟩ := bj_bits all last
    have t := trace x U y V z Z first last out line
    have r := even x U y V z Z first last out line
    exact (Iff.trans ⟨fun h => t.symm.trans (h.trans r),
      fun h => t.trans (h.trans r.symm)⟩ (bj_interchange tx ey ty ex))
  rcases db with b'|nb
  · exact ⟨_,trace,⟨fun h => (no h).elim,fun h => (na h).elim⟩,⟨fun _ => b',fun _ => yes⟩⟩
  exact ⟨_,even,⟨fun h => (ee h).elim,fun h => (na h).elim⟩,
    ⟨fun h => (ne h).elim,fun h => (nb h).elim⟩⟩

#print axioms bj_interchange
#print axioms BJChoice
#print axioms bj_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

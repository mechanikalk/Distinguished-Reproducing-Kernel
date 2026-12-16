import NativeRoleLeast

/-! Fix the proposed incidence. Each candidate generates itself from just its own diagonal. Only one of those labels needs to return. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def Alternative (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  PencilSite Q e f o ∧ Equivalent Q (Participation K) ∧
    Agree K (Evolve Q e f o (K e e)) ∧ HasReturn Q K e f o

def Irredundant (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  Alternative Q K e f o ∧ ∀ L, Alternative Q L e f o → Subtable L K → Subtable K L

theorem admits_equivalent (v : Equivalent Q (Participation K)) : AdmitsRoles Q K := by
  refine ⟨fun x y t => (v x y).mpr (participate t),fun x y k =>
    (v y x).mpr (participate_reverse ((v x y).mp k)),?_⟩
  intro x y r z
  exact (v x z).trans ((r.participates z).trans (v y z).symm)

theorem alternative_iff :
    Alternative Q K e f o ↔ Returning Q K e f o ∧ Equivalent Q (Participation K) := by
  constructor
  · rintro ⟨⟨a,b,c,u,m,r,s⟩,v,h,t⟩
    have inc := admits_equivalent v
    have w : WeakSite Q e f o :=
      ⟨a,fun _ => inc.2.1 _ _,b,c,fun {_} => u _,fun {_} => m _,r,s⟩
    obtain ⟨z,k,_⟩ := id t
    have g := expand_at w inc.1 ⟨e,e,z,k⟩ h
    exact ⟨⟨⟨g,g.recognizes inc.2.2⟩,t⟩,v⟩
  rintro ⟨⟨g,t⟩,v⟩
  exact ⟨pencil_of_weak g.1.1.weakSite,v,g.1.2.2.2,t⟩

theorem renew_alternative (d : DualTests Q e f o) :
    Alternative Q (Renew Q e f o) e f o := by
  have g := role_fixed_iff.mpr (renew_datum d)
  exact alternative_iff.mpr ⟨renew_returning d,fun x y =>
    ((renew_output d).1.near.edges x y).trans (g.edges x y).symm⟩

theorem irredundant_iff :
    Irredundant Q K e f o ↔ MinimalReturn Q K e f o := by
  constructor
  · rintro ⟨a,g⟩
    have v := (alternative_iff.mp a).1
    have d := v.1.tests
    have k := g _ (renew_alternative d) ((renew_observed d).least v)
    exact ⟨v,fun _ r _ x y z h => (renew_observed d).least r x y z (k x y z h)⟩
  intro g
  have v := minimal_role_iff.mp g
  exact ⟨alternative_iff.mpr ⟨g.1,fun x y => (v.2 x y).trans (v.1.edges x y).symm⟩,
    fun L h => g.2 L (alternative_iff.mp h).1⟩

theorem necessary_alternatives (d : DualTests Q e f o) (x y z : X) :
    Necessary Q e f o x y z ↔ ∀ L, Alternative Q L e f o → L x y z :=
  ⟨fun v L a => v L (alternative_iff.mp a).1,fun v =>
    (necessary_renew d x y z).mpr (v _ (renew_alternative d))⟩

#print axioms Alternative
#print axioms Irredundant
#print axioms admits_equivalent
#print axioms alternative_iff
#print axioms renew_alternative
#print axioms irredundant_iff
#print axioms necessary_alternatives
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

import BMvSaving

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

/-- A single exclusion and a single saving for all remaining columns.
    The coefficient is always read before the extra omission. -/
def BMvGap (Q : X → X → Prop) (e o A B h d s t : X) : Prop :=
  ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
    ¬ CountDvd Q e o p h ∧ ∀ a, BUCoeff Q e o A B h p a →
      ∃ c v x y, rc_count Q e o c ∧ Box Q e o a c ∧ IntrinsicSum Q c e v ∧
        am_mul Q e o s v x ∧ am_mul Q e o d p y ∧ Within Q e o x y

/-- The tested prime can change with each endpoint. The ratio n/p
    must be allowed to exceed any prescribed count b. -/
def BMvPick (Q : X → X → Prop) (e o A B h i t b k n : X) : Prop :=
  ∃ p g H x, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧
    (∀ c, am_mul Q e o p b c → Within Q e o c n) ∧
    am_mul Q e o p h g ∧ BORepeat Q e o (BUCoeff Q e o A B g) i H ∧
    BOTotal Q e o H n x ∧ BEBox Q e o k e n x

def BMvSome (Q : X → X → Prop) (e o A B h i t : X) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∀ b, rc_count Q e o b →
    ∃ m, rc_count Q e o m ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o m n → BMvPick Q e o A B h i t b k n

/-- One threshold on n/p suffices simultaneously for every retained
    prime, even for primes in the exceptional set used for contraction. -/
def BMvAll (Q : X → X → Prop) (e o A B h i : X) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ b, rc_count Q e o b ∧
    ∀ p g H n x, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      am_mul Q e o p h g → BORepeat Q e o (BUCoeff Q e o A B g) i H →
      rc_count Q e o n → ¬ SameRow Q n o →
      (∀ c, am_mul Q e o p b c → Within Q e o c n) →
      BOTotal Q e o H n x → BEBox Q e o k e n x

theorem bmv_gap (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    ∃ d s t, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q d e s ∧
      rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BMvGap Q e o A B h d s t := by
  obtain ⟨d,s,hd,nd,de,t,ht,nt,gap⟩ := bmv_saving w hA hB mask nh
  exact ⟨d,s,t,hd,nd,de,ht,nt,gap⟩

/-- Use any actual presentation of the new layer, including the one
    chosen by the test at this endpoint. -/
theorem bmv_filter (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (ph : am_mul Q e o p h g) (right : BORepeat Q e o (BUCoeff Q e o A B g) i H) :
    ∃ a, BUCoeff Q e o A B h p a ∧ Whole Q e o a ∧ Box Q e o a p ∧
      BOData Q e o H ∧ BEFilter Q e o p a G H := by
  have data := (bu_reading w hA hB mask).1
  have hh := ((bu_mask w hA hB).2 h mask).1
  have out := bu_data w (bu_law w hA hB (count_mul w hp.1 hh ph))
  obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
  have ha := data.2.1 p a hp.1 hp.2.1 pa
  obtain ⟨box,rel⟩ := be_column w hA hB hh hp keep ph pa
  obtain ⟨I,left,fit⟩ := be_walk w data out hp.1 hp.2.1 ha rel path
  have same := (bo_layers w out out left right am_refl).mpr
    (fun x _ _ hx nx => out.2.2 x x _ _ hx nx am_refl)
  refine ⟨a,pa,ha,box,(bo_layer w out right).2,?_⟩
  intro n x y z u hn nn read sy sz nu
  obtain ⟨v,nv⟩ := (bo_layer w out left).2.1 n hn nn
  obtain ⟨l,r,s,pl,ar,xl,vr⟩ := fit n x y z v hn nn read sy sz nv
  exact ⟨l,r,s,pl,ar,xl,(ag_rows w (same n v u hn nn nv nu) am_refl am_refl).mp vr⟩

#print axioms BMvGap
#print axioms BMvPick
#print axioms BMvSome
#print axioms BMvAll
#print axioms bmv_gap
#print axioms bmv_filter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

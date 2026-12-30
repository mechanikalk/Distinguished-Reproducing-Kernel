import BCeFit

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

/-- The original grid restricted to those hits that are marked. -/
def BCeTally (Q : X → X → Prop) (e o A B p : X) (F : X → X → Prop) (l : X) : Prop :=
  ∃ m s, am_mul Q e o p p m ∧ CountRead Q e o
    (fun t => BUHit Q e o A B p t ∧ BVMarked Q e o p F t) m l s

/-- The complement count and the signed increment give the same
    number of marked hits at every depth. No enumerated list is used. -/
theorem bce_tally (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (test : ∀ t, BVMarked Q e o p F t ∨ ¬ BVMarked Q e o p F t) :
    ∃ l, rc_count Q e o l ∧ BCeTally Q e o A B p F l ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        ∀ k, BCeFit Q e o A B p i k F (BOTotal Q e o G) ↔ SameRow Q k l := by
  have law := bu_reading w hA hB mask
  obtain ⟨N,grid,_⟩ := (law.2.1 p hp).1
  obtain ⟨m,c,u,pp,all,ce⟩ := id grid
  obtain ⟨l,a,s,b,both,rest,la,_⟩ := bqt_split (C:=BVMarked Q e o p F) w all
    (fun t _ => test t)
  have read : BARead Q e o A B p F a b := ⟨m,pp,rest⟩
  refine ⟨l,(count_read_counts w both).2.1,⟨m,s,pp,both⟩,?_⟩
  intro i G path
  have grp := an_group w
  have layer := law.2.2.2 i G path
  obtain ⟨q,ep⟩ := grp.reversible.toProbeSum.total e p
  obtain ⟨g,qi⟩ := grp.reversible.toProbeSum.total q i
  obtain ⟨v,gv⟩ := layer.1.1 p hp.1 hp.2.1
  have nv := layer.2.2.1 p N q g v hp ph grid ep qi gv
  have good : ∀ z t, IntrinsicSum Q a v z → IntrinsicSum Q p i t → IntrinsicSum Q z l t :=
    fun z t av pi => (bce_balance w la ((rc_add_zero w am_refl).mpr am_refl)
      ce nv ep qi av pi t).mpr ((rc_add_zero w am_refl).mpr am_refl)
  intro k
  constructor
  · rintro ⟨d,_,x,z,t,more,jump,dx,pi,zk⟩
    have av := (ag_rows w (ba_single w more read).1
      (am_rev ((bgd_jump w layer.1 hp gv).mp jump)) am_refl).mp dx
    exact grp.cancel zk (good z t av pi) am_refl
  intro kl
  obtain ⟨z,av⟩ := grp.reversible.toProbeSum.total a v
  obtain ⟨t,pi⟩ := grp.reversible.toProbeSum.total p i
  exact ⟨a,b,v,z,t,read,(bgd_jump w layer.1 hp gv).mpr am_refl,av,pi,
    (ag_rows w am_refl kl am_refl).mpr (good z t av pi)⟩

#print axioms BCeTally
#print axioms bce_tally
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

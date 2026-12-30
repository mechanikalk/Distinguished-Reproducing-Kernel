import BSrTrim
import BCeCommon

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

/-- Copy an arbitrary old list using centers already fixed. A common
    bound for the secants of the entire input box suffices. -/
theorem bxw_copy (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (old : BUClosed Q e o A B C)
    (poles : BUClosed Q e o A B (BPoFamily Q e o A B n₁ n₁))
    (path : BCuList Q e o A B a U) (inside : ∀ x y, U x y → C x)
    (input : ∀ x y, U x y → BCeGate Q e o n₁ s x y) (extent : Within Q e o s r₁)
    (order : BPoOrder Q e o A B C I)
    (centers : ∀ u v, I u v → BCeGate Q e o n₁ r₁ u v ∧ ¬ C u)
    (copies : ∀ u v, I u v → ∀ y, IntrinsicSum Q y v o → ∀ z t,
      BCuSide Q e o A B u y (fun a b => BUPoint Q e o A B a b ∧
        BCeGate Q e o n₁ s a b ∧ ¬ SameRow Q u a) z t → BCeIn Q e o r₁ z t)
    (chosen : BVList Q e o A B l H) (part : ∀ x y, H x y → I x y)
    (lm : IntrinsicSum Q l e m) (ad : IntrinsicSum Q a e d) (md : am_mul Q e o m d n) :
    ∃ V r, BCuList Q e o A B r V ∧ IntrinsicSum Q r e n ∧
      (∀ x y, U x y → V x y) ∧ (∀ x y, V x y → BCeGate Q e o n₁ r₁ x y) ∧
      BSrBlocks Q e o A B d C U H V ∧
      ∀ u v, H u v → ∃ y, IntrinsicSum Q y v o ∧ ∀ z t, BCuSide Q e o A B u y U z t → V z t := by
  have grp := an_group w
  have hd := rc_succ (bsg_length path) ad
  refine (chosen (fun i F => rc_count Q e o i ∧ ∀ m n,
    (∀ x y, F x y → I x y) → IntrinsicSum Q i e m → am_mul Q e o m d n →
    ∃ V r, BCuList Q e o A B r V ∧ IntrinsicSum Q r e n ∧
      (∀ x y, U x y → V x y) ∧ (∀ x y, V x y → BCeGate Q e o n₁ r₁ x y) ∧
      BSrBlocks Q e o A B d C U F V ∧
      ∀ u v, F u v → ∃ y, IntrinsicSum Q y v o ∧ ∀ z t, BCuSide Q e o A B u y U z t → V z t)
    ?_ ?_).2 m n part lm md
  · intro i io
    refine ⟨rc_null io,?_⟩
    intro m n _ im md
    have em := (rc_add_zero w io).mp (an_swap w im)
    have dn := am_congr w (show am_mul Q e o e d d from am_one_left) md em am_refl
    exact ⟨U,a,path,(ag_rows w am_refl am_refl dn).mp ad,fun _ _ uv => uv,
      fun u v uv => ⟨bce_extend w extent (input u v uv).1,(input u v uv).2⟩,
      ⟨fun _ _ bad => bad.elim,fun _ _ hit => .inl hit⟩,fun _ _ bad => bad.elim⟩
  rintro i j F x y ⟨hi,ih⟩ ij pt fresh
  have hj := rc_succ hi ij
  refine ⟨hj,?_⟩
  intro m n inc jm md
  have sub : ∀ p q, F p q → I p q := fun p q hit => inc p q (.inl hit)
  obtain ⟨b,_,jd⟩ := cd_mul w hj hd
  obtain ⟨V,r,list,rb,keep,prior,classes,sides⟩ := ih j b sub ij jd
  have xy := inc x y (.inr ⟨am_refl,am_refl⟩)
  obtain ⟨rx,cx⟩ := centers x y xy
  have separate := bsr_exclude old inside classes order sub xy cx fresh
  obtain ⟨L,copy,cls,seed,only⟩ := bsr_copy w hA hB mask nh old poles path
    (fun p q hit => ⟨inside p q hit,old.1 p (inside p q hit),(input p q hit).2⟩)
    pt ⟨⟨y,pt⟩,rx.2⟩ cx ad
  have away : ∀ p q, L p q → BVFresh Q V p := by
    intro p q hit u v uv pu
    obtain ⟨xp,px⟩ := (cls p q hit).2
    exact separate u v uv
      ⟨fun H ok into hx => ok.2.1 p u (xp H ok into hx) pu,
       fun H ok into hu => px H ok into (ok.2.1 u p hu (am_rev pu))⟩
  obtain ⟨c,rd⟩ := grp.reversible.toProbeSum.total r d
  obtain ⟨S,all,eq⟩ := bsr_join w list copy rd away
  have bd := ad_right w grp jm jd am_one_left md
  have cn := (rc_add_step w rb (an_swap w rd)).mp (an_swap w bd)
  refine ⟨S,c,all,cn,fun p q hit => (eq p q).mpr (.inl (keep p q hit)),?_,
    bsr_partition old cx separate classes copy (fun p q hit => (cls p q hit).2)
      (fun p q px qy => (seed p q px qy).1) eq,?_⟩
  · intro p q hit
    rcases (eq p q).mp hit with earlier|last
    · exact prior p q earlier
    refine ⟨?_,(cls p q last).1.2⟩
    obtain ⟨u,yu⟩ := grp.reversible.onto y o
    have uy := an_swap w yu
    rcases only u uy p q last with ⟨px,qy⟩|⟨a,b,z,t,g,l,ab,chord,pz,qt⟩
    · exact bce_move w rx.1 (am_rev px) (am_rev qy)
    exact copies x y xy u uy p q ⟨a,b,z,t,g,l,
      ⟨bcu_points w path a b ab,input a b ab,fun xa =>
        cx (old.2.1 a x (inside a b ab) (am_rev xa))⟩,chord,pz,qt⟩
  rintro p q (hit|⟨px,qy⟩)
  · obtain ⟨u,uq,side⟩ := sides p q hit
    exact ⟨u,uq,fun z t st => (eq z t).mpr (.inl (side z t st))⟩
  obtain ⟨u,uq,side⟩ := (seed p q px qy).2
  exact ⟨u,uq,fun z t st => (eq z t).mpr (.inr (side z t st))⟩

#print axioms bxw_copy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

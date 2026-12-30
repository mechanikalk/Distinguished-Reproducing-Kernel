import BCuRecover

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

/-- The new side consists of all signed third intersections, taken
    up to agreement of both rows. -/
def BCuSide (Q : X → X → Prop) (e o A B x y : X) (F : X → X → Prop) (a b : X) : Prop :=
  ∃ u v z t m d, F u v ∧ BCuChord Q e o A B x y u v z t m d ∧
    SameRow Q a z ∧ SameRow Q b t

theorem bcu_index (w : rw_marked Q e o f M D P)
    (path : BCuList Q e o A B i F) (ij : SameRow Q i j) : BCuList Q e o A B j F := by
  refine path (fun k H => ∀ l, SameRow Q k l → BCuList Q e o A B l H)
    (fun _ io _ il => bcu_empty (am_trans (am_rev il) io)) ?_ j ij
  intro k r _ _ _ prev kr pt free l rl
  exact bcu_insert (prev k am_refl) ((ag_rows w am_refl am_refl rl).mp kr) pt free

/-- Append a full copy to an existing list. A collision on the
    copied side would recover a collision in the old list. -/
theorem bcu_lift (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (pt : BUPoint Q e o A B x y) (path : BCuList Q e o A B i F)
    (base : BCuList Q e o A B j G) (ji : IntrinsicSum Q j i k)
    (apart : BVFresh Q F x)
    (avoid : ∀ u v z t m d, F u v → BCuChord Q e o A B x y u v z t m d →
      BCuFresh Q G z t) :
    ∃ H, BCuList Q e o A B k H ∧
      ∀ a b, H a b ↔ G a b ∨ BCuSide Q e o A B x y F a b := by
  refine path (fun i F => ∀ k, IntrinsicSum Q j i k → BVFresh Q F x →
    (∀ u v z t m d, F u v → BCuChord Q e o A B x y u v z t m d → BCuFresh Q G z t) →
    ∃ H, BCuList Q e o A B k H ∧ ∀ a b, H a b ↔ G a b ∨ BCuSide Q e o A B x y F a b)
    ?_ ?_ k ji apart avoid
  · intro i io k ji _ _
    refine ⟨G,bcu_index w base ((rc_add_zero w io).mp ji),fun _ _ => ⟨Or.inl,?_⟩⟩
    rintro (ok|⟨_,_,_,_,_,_,bad,_⟩)
    · exact ok
    exact bad.elim
  intro i l F u v prev il other fresh k jl apart avoid
  have hit : BVInsert Q F u v u v := .inr ⟨am_refl,am_refl⟩
  have ne := apart u v hit
  obtain ⟨z,t,m,d,chord⟩ := bcu_secant w hA hB pt other ne
  obtain ⟨r,ji⟩ := (an_group w).reversible.toProbeSum.total j i
  obtain ⟨H,old,eq⟩ := prev r ji (fun _ _ h => apart _ _ (.inl h))
    (fun _ _ _ _ _ _ h => avoid _ _ _ _ _ _ (.inl h))
  have new : BCuFresh Q H z t := by
    intro a b hab za tb
    rcases (eq a b).mp hab with gab|⟨u₁,v₁,z₁,t₁,m₁,d₁,uv,next,az,bt⟩
    · exact avoid u v z t m d hit chord a b gab za tb
    have same := bcu_recover w hA hB mask nh chord next ne (apart _ _ (.inl uv))
      (am_trans za az) (am_trans tb bt)
    exact fresh u₁ v₁ uv same.1 same.2
  refine ⟨_,bcu_insert old ((rc_add_step w il ji).mp jl) chord.2.2.1 new,?_⟩
  intro a b
  constructor
  · rintro (hab|⟨az,bt⟩)
    · rcases (eq a b).mp hab with gab|⟨q,s,Z,T,M',D',qs,third,az,bt⟩
      · exact .inl gab
      exact .inr ⟨q,s,Z,T,M',D',.inl qs,third,az,bt⟩
    exact .inr ⟨u,v,z,t,m,d,hit,chord,az,bt⟩
  rintro (gab|⟨q,s,Z,T,M',D',qs,third,az,bt⟩)
  · exact .inl ((eq a b).mpr (.inl gab))
  rcases qs with old'|⟨qu,sv⟩
  · exact .inl ((eq a b).mpr (.inr ⟨q,s,Z,T,M',D',old',third,az,bt⟩))
  have same := bcu_third w third chord (fun xq => ne (am_trans xq qu)) qu sv
  exact .inr ⟨am_trans az same.1,am_trans bt same.2⟩

#print axioms BCuSide
#print axioms bcu_index
#print axioms bcu_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BSgLists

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

/-- All marked abscissas are in a single new span, at the prescribed
    threshold and outside C. A further free point lies below them all. -/
def BSgInside (Q : X → X → Prop) (e o A B n t : X) (C : X → Prop) (x : X)
    (F : X → X → Prop) : Prop :=
  ∃ z, BULive Q e o A B z ∧ BUFree Q e o A B C z ∧ BUSpan Q e o A B C x z ∧
    ∀ a b, F a b → BUSpan Q e o A B C x a ∧ BPoAt Q e o n t a ∧
      ¬ BUSpan Q e o A B C z a

/-- One adjoining supplies arbitrarily many distinct marks. At each
    step choose the remaining marks strictly lower in the same span. -/
theorem bsg_many (w : rw_marked Q e o f M D P)
    (reach : BInReach Q e o A B n t) (old : BUClosed Q e o A B C)
    (hk : rc_count Q e o k) (pt : BULive Q e o A B x) (free : BUFree Q e o A B C x) :
    ∃ F, BCuList Q e o A B k F ∧ BSgInside Q e o A B n t C x F := by
  refine rc_induct hk (fun i => ∀ u, BULive Q e o A B u → BUFree Q e o A B C u →
    ∃ F, BCuList Q e o A B i F ∧ BSgInside Q e o A B n t C u F) ?_ ?_ x pt free
  · exact fun _ io u pu fu => ⟨_,bcu_empty io,u,pu,fu,bu_seed,fun _ _ bad => bad.elim⟩
  intro i j _ ih ij u pu fu
  obtain ⟨v,⟨⟨b,pv⟩,tv⟩,uv,fv⟩ := reach.2 C u old pu fu
  obtain ⟨y,vy,cy,no⟩ := fv.2 v bu_seed fv.1
  have py := (bu_span w old ⟨b,pv⟩).1 y vy
  obtain ⟨H,marks,z,pz,fz,yz,all⟩ := ih y py (bu_replace fv vy cy)
  have uy := bu_nested uv vy
  have new : BCuFresh Q H v b :=
    fun a c hit va _ => no ((bu_span w old py).2.1 a v (all a c hit).1 (am_rev va))
  refine ⟨_,bcu_insert marks ij pv new,z,pz,fz,bu_nested uy yz,?_⟩
  rintro a c (hit|⟨av,_⟩)
  · obtain ⟨ya,ta,za⟩ := all a c hit
    exact ⟨bu_nested uy ya,ta,za⟩
  exact ⟨(bu_span w old pu).2.1 v a uv (am_rev av),bpo_move w tv (am_rev av),
    fun za => no (bu_nested yz ((bu_span w old pz).2.1 a v za av))⟩

/-- Avoid an arbitrary finite list of signed pairs. If a candidate
    list meets its last pair, the entire span below the candidate
    excludes that pair. Apply the shorter avoidance there. -/
theorem bsg_avoid (w : rw_marked Q e o f M D P)
    (reach : BInReach Q e o A B n t) (old : BUClosed Q e o A B C)
    (hk : rc_count Q e o k) (prior : BCuList Q e o A B i H)
    (pt : BULive Q e o A B x) (free : BUFree Q e o A B C x) :
    ∃ F, BCuList Q e o A B k F ∧ BSgInside Q e o A B n t C x F ∧
      ∀ a b, H a b → BCuFresh Q F a b := by
  refine prior (fun _ I => ∀ u, BULive Q e o A B u → BUFree Q e o A B C u →
    ∃ F, BCuList Q e o A B k F ∧ BSgInside Q e o A B n t C u F ∧
      ∀ a b, I a b → BCuFresh Q F a b) ?_ ?_ x pt free
  · intro _ _ u pu fu
    obtain ⟨F,marks,inside⟩ := bsg_many w reach old hk pu fu
    exact ⟨F,marks,inside,fun _ _ bad => bad.elim⟩
  intro _ _ I a b ih _ _ _ u pu fu
  obtain ⟨F,marks,inside,clean⟩ := ih u pu fu
  rcases bsg_cases (x := a) (y := b) w marks with hit|new
  · obtain ⟨z,pz,fz,uz,all⟩ := inside
    obtain ⟨J,list,⟨r,pr,fr,zr,low⟩,away⟩ := ih z pz fz
    refine ⟨J,list,⟨r,pr,fr,bu_nested uz zr,fun c d pair =>
      ⟨bu_nested uz (low c d pair).1,(low c d pair).2⟩⟩,?_⟩
    rintro c d (early|⟨ca,_⟩)
    · exact away c d early
    exact fun v y pair cv _ => (all a b hit).2.2
      ((bu_span w old pz).2.1 v a (low v y pair).1 (am_trans (am_rev cv) ca))
  refine ⟨F,marks,inside,?_⟩
  rintro c d (early|⟨ca,db⟩)
  · exact clean c d early
  exact fun v y pair cv dy => new v y pair (am_trans (am_rev ca) cv) (am_trans (am_rev db) dy)

#print axioms BSgInside
#print axioms bsg_many
#print axioms bsg_avoid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

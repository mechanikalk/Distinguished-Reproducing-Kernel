import RHLiftOrbit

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Project the second input onto the direction of the first. If the
    representative is live, project one of its contacts back onto its
    own direction. That supplies the test needed to read this cell. -/
theorem lift_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ t, Contact.A Q e t) (run : Contact.Reproduce Q e)
    (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (orbit : ∀ x y, Contact.A Q x y →
      Origin Q x ∨ Origin Q y ∨ (∃ t, Q y t) ∧ ∃ H G, sc_pair Q H G ∧ H x y) (x y : X) : ∃ a, RawRead Q e x y a := by
  obtain ⟨a,xa,ya⟩ := project x y
  rcases orbit x a xa with z|z|⟨⟨s,as'⟩,_,_,p,h⟩
  · exact ⟨x,.inr (fun ⟨t,_,xt⟩ => z t xt),fun _ _ q i j xi _ =>
      ⟨fun iy => ((sc_origin (repeat_paired.mp q) xi).mp z y iy).elim,
       fun jx => (z j (sym _ _ jx)).elim⟩,.inl z⟩
  · exact ⟨a,lift_quiet sym z fun t xt yt => z t ((ya t xt).mp yt)⟩
  obtain ⟨t,at',st⟩ := project a s
  have ta := (st a (.inl (fun _ => Iff.rfl))).mp (sym _ _ as')
  have xt := local_incidence (frame_direction.mpr ((p.1.2.2 h t).mpr
    (total_aligned_flip (frame_direction.mp at'))))
  have ty := sym _ _ ((ya t xt).mpr (sym _ _ ta))
  rcases orbit x t xt with z|z|⟨_,_,_,q,g'⟩
  · exact ((sc_origin p h).mp z s as').elim
  · exact (z y ty).elim
  exact lift_detect sym loop off run q g' ty

/-- The all-cell return law, including the equality of every reference
    name, follows without a positive common-contact hypothesis. -/
theorem lift_return (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (test : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a := by
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (project e)
  have orbit := lift_orbit sym loop run rot fe project test zero
  have total := lift_total sym loop off run project orbit
  exact self_return_iff.mpr ⟨sym,loop,(raw_whole sym loop).mpr ⟨run,total⟩⟩

/-- The direction test (5) can now be read by varying a single input
    with paired changes. This holds in every live direction. -/
theorem lift_agree (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (test : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) (nk : ¬ Origin Q k) :
    Contact.Agree Q k x y ↔ Contact.Match Q k x k y := by
  constructor
  · intro eq H G p i j ki kj
    have a := (p.1.2.2 ki k).mp (.inl (fun _ => Iff.rfl))
    have row := sc_row (repeat_paired.mp p) ki kj y
    exact Iff.trans ⟨fun ix => sym _ _ ((eq i a).mp (sym _ _ ix)),
      fun iy => sym _ _ ((eq i a).mpr (sym _ _ iy))⟩ row
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (project e)
  intro m t kt
  rcases lift_orbit sym loop run rot fe project test zero k t kt with z|z|⟨_,_,_,p,h⟩
  · exact (nk z).elim
  · exact ⟨fun q => (z x (sym _ _ q)).elim,fun q => (z y (sym _ _ q)).elim⟩
  have eq := m _ _ (repeat_paired.mpr p) t t h h
  exact ⟨fun q => sym _ _ (eq.mp (sym _ _ q)),fun q => sym _ _ (eq.mpr (sym _ _ q))⟩

#print axioms lift_total
#print axioms lift_return
#print axioms lift_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

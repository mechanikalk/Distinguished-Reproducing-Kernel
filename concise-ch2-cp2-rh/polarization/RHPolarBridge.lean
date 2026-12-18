import RHPolarAxis

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

omit ret total in
theorem polar_across (kt : Q k t) (et : Q e t) (tp : Contact.A Q t p) :
    ∀ R, SameViews Q R → (R k p ↔ R e p) := by
  intro R r
  obtain ⟨b,pb⟩ := (views_paired (bare_symmetric bare) r).2.1.2.1 p
  have tb := ((views_paired (bare_symmetric bare) r).2.1.2.2 pb t).mpr tp
  exact (pb k).symm.trans ((bare_meeting_reading bare kt et b tb).trans (pb e))

/-- With a common test, move both additions to its direction.
    The points on the intermediate axis need only exist under
    double negation because the comparison to be proved is stable. -/
theorem polar_shared (zero : Origin Q o) (kt : Q k t) (et : Q e t)
    (xy : ActiveLink Q o x y z) (ab : ActiveLink Q o a b c)
    (xa : ∀ R, SameViews Q R → (R k x ↔ R e a))
    (yb : ∀ R, SameViews Q R → (R k y ↔ R e b)) :
    ∀ R, SameViews Q R → (R k z ↔ R e c) := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have hit : ∃ i j, Q i j := ⟨k,t,kt⟩
  apply polar_match bare total ret hit
  intro no
  apply polar_project bare live zero kt x
  rintro ⟨p,tp,xp⟩
  apply polar_project bare live zero kt y
  rintro ⟨q,tq,yq⟩
  obtain ⟨g,gg,dir⟩ := pencil_cover bare live (sym _ _ kt)
  obtain ⟨u,pq⟩ := affine_total bare live hit total zero p q
  have tu := (dir u).mp (polar_axis_sum bare live total gg zero pq
    ((dir p).mpr tp) ((dir q).mpr tq))
  have move {w a p : X} (h : ∀ R, SameViews Q R → (R k w ↔ R e a))
      (wp : Contact.Agree Q k w p) (tp : Contact.A Q t p) : Contact.Agree Q e a p :=
    (polar_read bare ret et a p).mp (fun R r => (h R r).symm.trans
      (((polar_read bare ret kt w p).mpr wp R r).trans (polar_across bare kt et tp R r)))
  have zu := polar_agree_sum bare live total hit zero xy pq xp yq
  have cu := polar_agree_sum bare live total hit zero ab pq (move xa xp tp) (move yb yq tq)
  exact no (fun R r => ((polar_read bare ret kt z u).mpr zu R r).trans
    ((polar_across bare kt et tu R r).trans ((polar_read bare ret et c u).mpr cu R r).symm))

/-- Live references either share a test, or a perpendicular
    intermediate reference shares tests with both under double negation. -/
theorem polar_transfer (zero : Origin Q o) (ee : Q e e) (ki : Q k i)
    (xy : ActiveLink Q o x y z) (ab : ActiveLink Q o a b c)
    (xa : ∀ R, SameViews Q R → (R k x ↔ R e a))
    (yb : ∀ R, SameViews Q R → (R k y ↔ R e b)) :
    ∀ R, SameViews Q R → (R k z ↔ R e c) := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  apply polar_match bare total ret ⟨e,e,ee⟩
  intro no
  have ek : Contact.A Q e k := .inr (fun ⟨_,et,kt⟩ =>
    no (polar_shared bare ret total zero kt et xy ab xa yb))
  obtain ⟨f,ff,off,_⟩ := overlap_perpendicular bare live ee
  have diff : ¬ Contact.A Q e f := fun ef => off f ef ff
  apply diff
  right
  rintro ⟨t,et,ft⟩
  obtain ⟨_,_,m,h⟩ := overlap_reach live sym ee ek ki
  apply diff
  refine local_incidence ((m.1.2.2 h f).mpr (local_incidence (Or.inr ?_)))
  rintro ⟨j,kj,fj⟩
  apply polar_possible bare ret ff x k
  rintro ⟨p,_,px⟩
  apply polar_possible bare ret ff y k
  rintro ⟨q,_,qy⟩
  obtain ⟨u,pq⟩ := affine_total bare live ⟨e,e,ee⟩ total zero p q
  have first := polar_shared bare ret total zero kj fj xy pq px qy
  have last := polar_shared bare ret total zero ft et pq ab
    (fun R r => (px R r).symm.trans (xa R r)) (fun R r => (qy R r).symm.trans (yb R r))
  exact no (fun R r => (first R r).trans (last R r))

/-- Additivity in the point argument, including a blank reference. -/
theorem polar_first (zero : Origin Q o) (ee : Q e e) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∀ k x y z a b c, ActiveLink Q o x y z → ActiveLink Q o a b c →
      value x k a → value y k b → value z k c := by
  intro value k x y z a b c xy ab xa yb
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  refine ⟨polar_axis_sum bare live total ee zero ab xa.1 yb.1,?_⟩
  rcases total k with blank|⟨i,ki⟩
  · have empty {u d : X} (h : value u k d) : Contact.Agree Q e d o :=
      (polar_read bare ret ee d o).mp (fun R r =>
        ⟨fun rd => (polar_quiet bare blank r ((h.2 R r).mpr rd)).elim,
         fun ro => (polar_quiet bare zero (polar_adj bare r) ro).elim⟩)
    have co := polar_agree_sum bare live total ⟨e,e,ee⟩ zero ab
      (z:=c) (c:=o) (fun _ _ => Iff.rfl) (empty xa) (empty yb)
    exact fun R r => ⟨fun h => (polar_quiet bare blank r h).elim,
      fun h => (polar_quiet bare zero (polar_adj bare r)
        (((polar_read bare ret ee c o).mpr co R r).mp h)).elim⟩
  exact polar_transfer bare ret total zero ee ki xy ab xa.2 yb.2

#print axioms polar_across
#print axioms polar_shared
#print axioms polar_transfer
#print axioms polar_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

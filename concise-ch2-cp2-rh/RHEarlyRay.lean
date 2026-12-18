import RHEarlyConjSilent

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

/-- A live diagonal can be detected by an actual paired test.
    Otherwise comparison with the blank would succeed identically. -/
theorem early_diagonal_hit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (whole : WholeReading Q e) (live : ¬ RawRead Q e c c o) :
    ∃ H G i, sc_pair Q H G ∧ H c i ∧ Q i c := by
  obtain ⟨_,m⟩ := ((raw_whole sym loop).mp whole).2 c c
  rcases m.2.2 with z|⟨_,_,i,p,h,q⟩
  · apply False.elim
    apply live
    refine ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),?_,.inl zero⟩
    intro H G r a b ca eb
    exact ⟨fun ab => (z b (sym _ _ ((m.2.1 H G r a b ca eb).mp ab))).elim,
      fun bo => (zero b (sym _ _ bo)).elim⟩
  exact ⟨_,_,i,repeat_paired.mp p,h,q⟩

/-- Every c-reading can be represented by a point silent along its
    perpendicular. Only the diagonal at c is tested. -/
theorem early_perp_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o) (x : X) :
    ∃ z, Same Q c x z ∧ Same Q d o z := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  obtain ⟨_,m⟩ := total c x
  rcases m.2.2 with blank|⟨_,_,t,p,ct,tx⟩
  · refine ⟨o,?_,fun _ _ => Iff.rfl⟩
    intro t along
    refine ⟨?_,fun h => (zero t h).elim⟩
    intro h
    obtain ⟨_,_,q,kt⟩ := early_line_motion sym loop zero rot fe run cover ce (rw_align along)
      (fun z => z x (sym _ _ h))
    obtain ⟨j,ej⟩ := q.1.1 e
    exact (blank j (sym _ _ ((m.2.1 _ _ (repeat_paired.mpr q) t j kt ej).mp (sym _ _ h)))).elim
  obtain ⟨_,_,i,q,ci,ic⟩ := early_diagonal_hit sym loop zero whole live
  have pair := repeat_paired.mp p
  have change := sc_join (rb_shift_back q) pair
  obtain ⟨z,cz⟩ := change.2.1.1 c
  have tz := (change.2.2 ⟨c,ci,ct⟩ cz).mp ic
  have read := rsl_read sym (rb_shift_back pair) ct (rb_shift_meet sym (sym _ _ tx) (sym _ _ tz))
  have miss : sx_quiet Q d z := oc_quiet sym (sc_swap sym change) cz
    (fun u du => hs_perp_line rot cd (rw_align du))
  exact ⟨z,read,fun u du =>
    ⟨fun h => (zero u h).elim,fun h => (miss u du h).elim⟩⟩

#print axioms early_diagonal_hit
#print axioms early_perp_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

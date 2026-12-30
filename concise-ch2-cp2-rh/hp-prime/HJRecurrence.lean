import HJEliminate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {A B C E G H I J N U V W Y Z : X}


/-- On every representative of the walk, the same trace outputs occur. -/
theorem hj_read_trace (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (dd : am_mul Q e o d d z)
    (pow : rpow_at Q e o p a x) (walk : ProbeWalk Q e o K L i d x u h v g) :
    ProbeTrace Q e o K L i d x t ↔ IntrinsicSum Q u g t := by
  constructor
  · rintro ⟨U,H,V,G,other,UG⟩
    have xx := associate_self w hi x
    obtain ⟨uu,_,_,gg⟩ := hj_unique w k' l' hi hp pn dd pow x x U H V G u h v g xx xx other walk
    exact (ag_rows w uu gg am_refl).mp UG
  exact fun ug => ⟨u,h,v,g,walk,ug⟩

/-- Consecutive powers. The coefficient t is measured by the walk to
    the prime itself. The conclusion determines the whole next trace. -/
theorem hj_recur (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (dd : am_mul Q e o d d z)
    (pow : rpow_at Q e o p a x) (px : am_mul Q e o p x y) (py : am_mul Q e o p y m)
    (lead : ProbeTrace Q e o K L i d p t)
    (first : ProbeTrace Q e o K L i d x A) (middle : ProbeTrace Q e o K L i d y B)
    (na : am_mul Q e o n A r) (tb : am_mul Q e o t B s) :
    ProbeTrace Q e o K L i d m C ↔ IntrinsicSum Q C r s := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,en⟩ := add e n
  have qt := (hj_trace w k' l' hi hp pn dd en).mp lead
  obtain ⟨b,ab⟩ := add a e
  obtain ⟨c,bc⟩ := add b e
  have by' := rpow_succ pow ab px
  have cm := rpow_succ by' bc py
  obtain ⟨u,h,v,g,start,ug⟩ := first
  obtain ⟨U,H,V,G,next,one,two⟩ := hj_extend w k' l' hi hp pn dd start px
  obtain ⟨Y,J,Z,N,last,three,four⟩ := hj_extend w k' l' hi hp pn dd next py
  have mid := (hj_read_trace w k' l' hi hp pn dd by' next).mp middle
  refine (hj_read_trace w k' l' hi hp pn dd cm last).trans ⟨?_,?_⟩
  · exact fun out => hj_diagonals w en qt one two three four ug mid out na tb
  intro cr
  obtain ⟨D,yn⟩ := add Y N
  have dr := hj_diagonals w en qt one two three four ug mid yn na tb
  exact (ag_rows w am_refl am_refl ((an_group w).cancel (an_swap w dr) (an_swap w cr) am_refl)).mp yn

#print axioms hj_read_trace
#print axioms hj_recur
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

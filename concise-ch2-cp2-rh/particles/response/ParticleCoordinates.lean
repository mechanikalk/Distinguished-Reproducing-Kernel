import ParticleMoments

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f h k a b c d I J N W : X}

/-- Coefficients obtained by combining the four measured moments.
    The weights h and k occupy the two middle positions. -/
def DegreeCoordinates (Q : X → X → Prop) (e o h k a b c d I J N W : X) : Prop :=
  SameRow Q a I ∧ ∃ u v w g p, am_mul Q e o h b u ∧ am_mul Q e o k b v ∧
    am_mul Q e o h c w ∧ IntrinsicSum Q a u J ∧ IntrinsicSum Q a v g ∧
    IntrinsicSum Q g w N ∧ IntrinsicSum Q a b p ∧
    ∃ l, IntrinsicSum Q p c l ∧ IntrinsicSum Q l d W

theorem particle_coordinates (w : rw_marked Q e o f M D₀ P)
    (rh : Aligned Q e h) (rk : Aligned Q e k)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d) :
    ∃ I J N W, Aligned Q e I ∧ Aligned Q e J ∧ Aligned Q e N ∧ Aligned Q e W ∧
      DegreeCoordinates Q e o h k a b c d I J N W := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,hb,_⟩ := am_total w rh b
  obtain ⟨v,kb,_⟩ := am_total w rk b
  obtain ⟨y,hc,_⟩ := am_total w rh c
  obtain ⟨J,au⟩ := add a u
  obtain ⟨g,av⟩ := add a v
  obtain ⟨N,gy⟩ := add g y
  obtain ⟨p,ab⟩ := add a b
  obtain ⟨l,pc⟩ := add p c
  obtain ⟨W,ld⟩ := add l d
  have rJ := an_sum_axis w ra (am_closed w hb rb) au
  have rg := an_sum_axis w ra (am_closed w kb rb) av
  have rN := an_sum_axis w rg (am_closed w hc rc) gy
  have rl := an_sum_axis w (an_sum_axis w ra rb ab) rc pc
  exact ⟨a,J,N,W,ra,rJ,rN,an_sum_axis w rl rd ld,am_refl,
    u,v,y,g,p,hb,kb,hc,au,av,gy,ab,l,pc,ld⟩

/-- Recover b and c by dividing two successive differences by h.
    Subtracting the first three coefficients gives d. -/
theorem particle_coordinates_back (w : rw_marked Q e o f M D₀ P)
    (rh : Aligned Q e h) (rk : Aligned Q e k) (nh : ¬ SameRow Q h o)
    (rI : Aligned Q e I) (rJ : Aligned Q e J) (rN : Aligned Q e N) (rW : Aligned Q e W) :
    ∃ a b c d, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧
      DegreeCoordinates Q e o h k a b c d I J N W := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,iu⟩ := (an_group w).reversible.onto I J
  obtain ⟨b,bh⟩ := ap_divide w rh (az_diff_axis w rI rJ iu) nh
  have rb := ad_axis w bh
  obtain ⟨v,kb,_⟩ := am_total w rk b
  obtain ⟨g,iv⟩ := add I v
  have rg := an_sum_axis w rI (am_closed w kb rb) iv
  obtain ⟨y,gy⟩ := (an_group w).reversible.onto g N
  obtain ⟨c,ch⟩ := ap_divide w rh (az_diff_axis w rg rN gy) nh
  have rc := ad_axis w ch
  obtain ⟨p,ib⟩ := add I b
  obtain ⟨l,pc⟩ := add p c
  obtain ⟨d,ld⟩ := (an_group w).reversible.onto l W
  have rl := an_sum_axis w (an_sum_axis w rI rb ib) rc pc
  exact ⟨I,b,c,d,rI,rb,rc,az_diff_axis w rl rW ld,am_refl,
    u,v,y,g,p,aq_comm w bh rh,kb,aq_comm w ch rh,iu,iv,gy,ib,l,pc,ld⟩

#print axioms DegreeCoordinates
#print axioms particle_coordinates
#print axioms particle_coordinates_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

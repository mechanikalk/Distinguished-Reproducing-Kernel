import ThermalTransportOrder

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- From the two channel inequalities obtain a single interval
    between the two endpoint amplitudes times its raw weight. -/
theorem thermal_transport_limits (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (nj : ro_real_square Q e o j) (pp : ro_positive Q e o p)
    (pv : am_mul Q e o p v q) (pr : am_mul Q e o p d r) (ps : am_mul Q e o p j s)
    (va : am_mul Q e o v A X₁) (vf : am_mul Q e o v F X₂)
    (ay : ro_less Q e o X₁ Y) (ya : ro_less Q e o Y A)
    (fb : ro_less Q e o X₂ B) (bf : ro_less Q e o B F)
    (ry : am_mul Q e o r Y u) (sb : am_mul Q e o s B z) (uz : IntrinsicSum Q u z t) :
    ∃ i l m a b, am_mul Q e o d A i ∧ am_mul Q e o j F l ∧ IntrinsicSum Q i l m ∧
      am_mul Q e o q m a ∧ am_mul Q e o p m b ∧ ro_less Q e o a t ∧ ro_less Q e o t b := by
  have add := (an_group w).reversible.toProbeSum.total
  have rd := am_star_axis w (ro_self w pd.1)
  have rj := am_star_axis w (ro_self w nj)
  obtain ⟨i,da,_⟩ := am_total w rd A
  obtain ⟨l,jf,_⟩ := am_total w rj F
  obtain ⟨m,il⟩ := add i l
  obtain ⟨a,qm,_⟩ := am_total w (am_closed w pv (ad_axis w va)) m
  obtain ⟨b,pm,_⟩ := am_total w (ad_axis w pv) m
  obtain ⟨c,vm,_⟩ := am_total w (ad_axis w va) m
  obtain ⟨h,pc,_⟩ := am_total w (ad_axis w pv) c
  have pa := am_move w pc am_refl am_refl (am_rev (am_assoc w pv vm qm pc))
  obtain ⟨i',l',di,jl,sum⟩ := thermal_transport_scale w da jf il va vf vm
  obtain ⟨g,dy,_⟩ := am_total w rd Y
  obtain ⟨k,jb,_⟩ := am_total w rj B
  obtain ⟨w',gk⟩ := add g k
  obtain ⟨U,pg,_⟩ := am_total w (ad_axis w pv) g
  obtain ⟨Z,pk,_⟩ := am_total w (ad_axis w pv) k
  obtain ⟨H,pw,_⟩ := am_total w (ad_axis w pv) w'
  have pu := am_move w pg am_refl am_refl (am_rev (am_assoc w pr dy ry pg))
  have pz := am_move w pk am_refl am_refl (am_rev (am_assoc w ps jb sb pk))
  have pt := am_move w pw am_refl am_refl ((an_group w).single (ag_distrib w gk pu pz pw) uz)
  have left := thermal_transport_order w pd nj di jl sum dy jb gk ay fb
  have right := thermal_transport_order w pd nj dy jb gk da jf il ya bf
  exact ⟨i,l,m,a,b,da,jf,il,qm,pm,(ro_dilate w pp pa pt).mp left,
    (ro_dilate w pp pt pm).mp right⟩

#print axioms thermal_transport_limits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

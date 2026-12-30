import HOAdjoint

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

variable {φ ψ ρ σ : (X → X → X) → X}
variable {A B C E G J N P' S : X × ((X → X → X) → X)}
variable {U V W Y Z : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))}
variable {l x' y' z' p' q' u' v' a' b' c' d' : X}

/-- Shift the actual action by h. The target (u,v) is arbitrary.
    The square of the action is absent from this test. -/
def HOShift (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (p r h x y u v : X) : Prop :=
  ∃ U V z t a b, HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V ∧
    HORep Q e o r U x y ∧ HORep Q e o r V z t ∧
    am_mul Q e o h x a ∧ am_mul Q e o h y b ∧ IntrinsicSum Q a u z ∧ IntrinsicSum Q b v t

/-- Eliminate the first coordinate without dividing. The remaining
    product has coefficient q minus h squared. -/
theorem ho_eliminate (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (hh : am_mul Q e o h h s) (sd : IntrinsicSum Q s d q)
    (hv : am_mul Q e o h v l) (lu : IntrinsicSum Q l u m) :
    HOShift Q e o K L p r h x y u v ↔
      am_mul Q e o d y m ∧ ∃ b, am_mul Q e o h y b ∧ IntrinsicSum Q b v x := by
  have rh := ad_axis w hh
  have rs := am_closed w hh rh
  have rq := am_star_axis w (ro_self w (ho_positive w pr pn en).1)
  have rd := az_diff_axis w rs rq sd
  constructor
  · rintro ⟨U,V,z,t,a,b,act,one,two,hx,hy,au,bv⟩
    obtain ⟨qy,tx⟩ := ho_law w k' l' pr pn en one two (ho_symmetry w act)
    have bx := (ag_rows w am_refl am_refl tx).mp bv
    obtain ⟨i,hb,_⟩ := am_total w rh b
    obtain ⟨j,dy,_⟩ := am_total w rd y
    have iz := ad_right w (an_group w) sd (am_compose w hh hy hb) dy qy
    have im := az_rotate w (ag_distrib w bx hb hv hx) lu au
    exact ⟨am_move w dy am_refl am_refl ((an_group w).cancel iz im am_refl),b,hy,bx⟩
  rintro ⟨dy,b,hy,bx⟩
  obtain ⟨U,one⟩ := ho_present w k' l' pr x y
  obtain ⟨V,z,act,two,qy⟩ := ho_total w k' l' pr pn en one
  obtain ⟨i,hb,_⟩ := am_total w rh b
  obtain ⟨a,hx,_⟩ := am_total w rh x
  have iz := ad_right w (an_group w) sd (am_compose w hh hy hb) dy qy
  exact ⟨U,V,z,x,a,b,act,one,two,hx,hy,defect_assoc w (ag_distrib w bx hb hv hx) lu iz,bx⟩

/-- At a root, even the target (1,0) fails. At every other scalar
    the shifted action has a unique preimage by rows for every target. -/
theorem ho_resolve (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) (rh : Aligned Q e h) :
    (∀ u v, ∃ x y, HOShift Q e o K L p r h x y u v ∧
      ∀ a b, HOShift Q e o K L p r h a b u v → SameRow Q a x ∧ SameRow Q b y) ↔
      ¬ am_mul Q e o h h q := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  constructor
  · intro all hh
    obtain ⟨x,y,shift,_⟩ := all e o
    have dy := ((ho_eliminate w k' l' pr pn en hh (zero q).2 (am_zero_right w rh)
      (zero e).1).mp shift).1
    exact am_one_live w ((am_zero w dy).mpr (.inl am_refl))
  intro nonroot u v
  obtain ⟨s,hh,_⟩ := am_total w rh h
  obtain ⟨d,sd⟩ := (an_group w).reversible.onto s q
  have rd := az_diff_axis w (am_closed w hh rh)
    (am_star_axis w (ro_self w (ho_positive w pr pn en).1)) sd
  have nd := fun blank : SameRow Q d o =>
    nonroot (am_move w hh am_refl am_refl ((rc_add_zero w blank).mp sd))
  obtain ⟨l,hv,_⟩ := am_total w rh v
  obtain ⟨m,lu⟩ := (an_group w).reversible.toProbeSum.total l u
  obtain ⟨i,id'⟩ := ap_divide w rd am_unit nd
  obtain ⟨y,iy,_⟩ := am_total w (ad_axis w id') m
  obtain ⟨z,dy,_⟩ := am_total w rd y
  have dm := am_move w dy am_refl am_refl (am_rev (am_assoc w (am_reverse w id') iy am_one_left dy))
  obtain ⟨b,hy,_⟩ := am_total w rh y
  obtain ⟨x,bx⟩ := (an_group w).reversible.toProbeSum.total b v
  have eq := fun {a c : X} => ho_eliminate (x:=a) (y:=c) w k' l' pr pn en hh sd hv lu
  refine ⟨x,y,eq.mpr ⟨dm,b,hy,bx⟩,?_⟩
  intro a c alt
  obtain ⟨dc,j,hc,ja⟩ := eq.mp alt
  have cy := (am_cancel w nd dc dm).mpr am_refl
  exact ⟨(an_group w).single ((ag_rows w (am_congr w hc hy am_refl cy) am_refl am_refl).mp ja) bx,cy⟩

#print axioms HOShift
#print axioms ho_eliminate
#print axioms ho_resolve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

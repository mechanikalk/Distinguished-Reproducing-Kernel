import RHIncidenceValue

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The common contact of two perpendicular marks is their sum.
    The two agreements hold even before a
    uniqueness test on the corner. -/
theorem incidence_corner (w : rw_marked Q e o f M D P)
    (live : ∃ t, Q g t) (eg : ∀ t, Contact.A Q e t → ¬ Q g t)
    (ge : ∀ t, Contact.A Q g t → ¬ Q e t) (sum : IntrinsicSum Q e g d) :
    Contact.Agree Q e d e ∧ Contact.Agree Q g d g := by
  obtain ⟨t,gt⟩ := live
  have z := ra_origin w
  have p := (an_group w).reversible.toProbeSum
  have go : Same Q e g o := fun t et =>
    ⟨fun h => ((spin_quiet w.1).mpr eg t et h).elim,fun h => (z t h).elim⟩
  have eo : Same Q g e o := fun t gt =>
    ⟨fun h => ((spin_quiet w.1).mpr ge t gt h).elim,fun h => (z t h).elim⟩
  have de := p.compatible (fun h => am_one_live w ((am_is_zero w).mp h)) (fun _ _ => Iff.rfl) go sum (p.zero z e).2
  have dg := p.compatible (fun h => h t gt) eo (fun _ _ => Iff.rfl) sum (p.zero z g).1
  exact ⟨(frame_directional w.1).mpr de,(frame_directional w.1).mpr dg⟩

/-- Two scalar readings in the first slot can be represented
    simultaneously in the second slot of the reference pair. -/
theorem incidence_dual (w : rw_marked Q e o f M D P)
    (ea : Aligned Q e a) (eb : Aligned Q e b) :
    ∃ r, ap_value Q e o e r a ∧ ap_value Q e o f r b := by
  obtain ⟨i,ei,_,ia,_⟩ := am_star_total w ea
  obtain ⟨j,ej,_,jb,_⟩ := am_star_total w eb
  obtain ⟨u,ju,_⟩ := am_total w ej f
  obtain ⟨r,ir⟩ := (an_group w).reversible.toProbeSum.total i u
  obtain ⟨re,rf⟩ := ap_coordinates w ir ju ei
  exact ⟨r,ap_swap w re ia,ap_swap w rf jb⟩

/-- Read the same three cells in two ways. The equality for every
    t determines addition on the whole carrier, including repeated
    names. No addition table is quantified in PathSum. -/
theorem incidence_sum (w : rw_marked Q e o f M D P) :
    PathSum Q e x y z ↔ IntrinsicSum Q x y z := by
  have p := (an_group w).reversible.toProbeSum
  constructor
  · rintro ⟨g,d,gg,eg,ge,_,_,only,reads⟩
    obtain ⟨m,em⟩ := p.total e g
    obtain ⟨me,mg⟩ := incidence_corner w gg eg ge em
    have ed := (ag_rows w am_refl am_refl (only m me mg)).mp em
    obtain ⟨u,xu⟩ := p.total x y
    refine (ag_rows w am_refl am_refl ?_).mp xu
    intro t
    obtain ⟨r,hx,hy,hz⟩ := reads t
    obtain ⟨a,xa,_⟩ := ap_total w x t
    obtain ⟨b,yb,_⟩ := ap_total w y t
    obtain ⟨c,ab⟩ := p.total a b
    have er := (incidence_cell w xa).mp hx
    have gr := (incidence_cell w yb).mp hy
    have dr := ap_add w er gr ed ab
    have uc := ap_add w xa yb xu ab
    have zc : ap_value Q e o z t c := by
      obtain ⟨v,zv,_⟩ := ap_total w z t
      exact ap_compat w zv am_refl am_refl
        (ap_unique w ((incidence_cell w zv).mp hz) dr)
    exact (ap_contact uc).trans (ap_contact zc).symm
  intro xy
  have ff := (ag_classify w f).resolve_left (rsl_nf w)
  have ef := (spin_quiet w.1).mp w.2.2.2.1
  have fe := (spin_quiet w.1).mp (rsl_reverse w (rsl_nf w) w.2.2.2.1)
  obtain ⟨d,ed⟩ := p.total e f
  obtain ⟨de,df⟩ := incidence_corner w ff ef fe ed
  refine ⟨f,d,ff,ef,fe,de,df,fun m me mf =>
    av_separate w ((frame_directional w.1).mp (fun t et => (me t et).trans (de t et).symm))
      ((frame_directional w.1).mp (fun t ft => (mf t ft).trans (df t ft).symm)),?_⟩
  intro t
  obtain ⟨a,xa,_⟩ := ap_total w x t
  obtain ⟨b,yb,_⟩ := ap_total w y t
  obtain ⟨r,er,fr⟩ := incidence_dual w xa.1 yb.1
  obtain ⟨c,ab⟩ := p.total a b
  exact ⟨r,(incidence_cell w xa).mpr er,(incidence_cell w yb).mpr fr,
    (incidence_cell w (ap_add w xa yb xy ab)).mpr (ap_add w er fr ed ab)⟩

#print axioms incidence_corner
#print axioms incidence_dual
#print axioms incidence_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

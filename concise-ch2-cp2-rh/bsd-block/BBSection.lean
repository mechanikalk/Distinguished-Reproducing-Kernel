import BBImage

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Project onto the two recovered axes before testing membership.
    The signed discrepancy is measured by the same cells at every prime. -/
def BBSection (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B x y z : X) : Prop :=
  ∃ R, BBPlane Q e o f R x y ∧ BBImage Q e o f K L A B R x z

theorem bb_section (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rx : Aligned Q e x) (ry : Aligned Q e y) :
    BBSection Q e o f K L A B x y z ↔ BUError Q e o A B x y z := by
  constructor
  · rintro ⟨_,plane,img⟩
    exact (bb_image w kc lc plane).mp img
  intro err
  obtain ⟨R,plane⟩ := bb_plane w rx ry
  exact ⟨R,plane,(bb_image w kc lc plane).mpr err⟩

theorem bb_point (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y) :
    BUPoint Q e o A B x y ↔ BBSection Q e o f K L A B x y o := by
  have same := bb_section (A := A) (B := B) (z := o) w kc lc (zr_axis w rx) (zr_axis w ry)
  exact ⟨fun pt => same.mpr pt.2.2,fun hit => ⟨rx,ry,same.mp hit⟩⟩

def BBHit (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B p t : X) : Prop :=
  ∃ x y z r, BQCell Q e o p t x y ∧ BBSection Q e o f K L A B x y z ∧
    am_mul Q e o z z r ∧ CountDvd Q e o p r

theorem bb_hit (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BBHit Q e o f K L A B p t ↔ BUHit Q e o A B p t := by
  have test : ∀ x y z, BQCell Q e o p t x y →
      (BBSection Q e o f K L A B x y z ↔ BUError Q e o A B x y z) := by
    rintro x y z ⟨_,_,div⟩
    exact bb_section w kc lc (cd_axis w div.2.1) (cd_axis w div.1)
  constructor
  · rintro ⟨x,y,z,r,cell,proj,zz,hit⟩
    exact ⟨x,y,z,r,cell,(test x y z cell).mp proj,zz,hit⟩
  rintro ⟨x,y,z,r,cell,err,zz,hit⟩
  exact ⟨x,y,z,r,cell,(test x y z cell).mpr err,zz,hit⟩

/-- One prime label from the cells. The affine tally plus the label is p. -/
def BBLabel (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B p a : X) : Prop :=
  ∃ m c s, am_mul Q e o p p m ∧ CountRead Q e o (BBHit Q e o f K L A B p) m c s ∧
    IntrinsicSum Q c a p

theorem bb_label (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h) :
    BBLabel Q e o f K L A B p a ↔ BUCoeff Q e o A B h p a := by
  have grp := an_group w
  obtain ⟨N,grid,hN,unique⟩ := bu_count w hA hB hp
  obtain ⟨R,ep⟩ := grp.reversible.toProbeSum.total e p
  obtain ⟨b,fb,Nb⟩ := bu_prime w hp hN grid keep ep
  obtain ⟨m,c,s,pp,read,ce⟩ := grid
  have cb : IntrinsicSum Q c b p := by
    obtain ⟨u,cu⟩ := grp.reversible.toProbeSum.total c b
    have ue := defect_assoc w (an_swap w cu) ce (an_swap w Nb)
    exact (ag_rows w am_refl am_refl (grp.cancel (an_swap w ue) ep am_refl)).mp cu
  have data := bu_data w (bu_law w hA hB hh)
  constructor
  · rintro ⟨n,d,t,sq,other,da⟩
    obtain ⟨v,de⟩ := grp.reversible.toProbeSum.total d e
    have nv := unique p v am_refl ⟨n,d,t,sq,bv_scan other (fun _ => bb_hit w kc lc),de⟩
    have cd := grp.cancel (an_swap w ce) (an_swap w de) nv
    exact bu_move w fb am_refl (grp.cancel ((ag_rows w cd am_refl am_refl).mp cb) da am_refl)
  intro fa
  have ba := data.2.2 p p b a hp.1 hp.2.1 am_refl fb fa
  exact ⟨m,c,s,pp,bv_scan read (fun _ => (bb_hit w kc lc).symm),
    (ag_rows w am_refl ba am_refl).mp cb⟩

#print axioms BBSection
#print axioms bb_section
#print axioms bb_point
#print axioms BBHit
#print axioms bb_hit
#print axioms BBLabel
#print axioms bb_label
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

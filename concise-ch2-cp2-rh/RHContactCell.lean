import RHRepeatSupply
import RHCalibrationClosure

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

/-- A full reading cannot be live. Its perpendicular would agree
    with a blank on this reading and thus on the entire table. -/
theorem contact_full (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) :
    CalFull (Contact.Agree Q) x ↔ Origin Q x := by
  constructor
  · intro full
    obtain ⟨u,xu⟩ := rot.1.left x
    have same : Same Q x u o := by
      intro t rt
      exact ⟨fun h => (rot.2 x u xu t (total_aligned_flip (rw_align rt))
        (sym _ _ h)).elim,fun h => (zero t h).elim⟩
    have row := (Contact.whole Q u o).mpr (full u o ((frame_directional sym).mpr same))
    exact (rot.1.origin xu).mpr (fun t h => zero t ((row t).mp h))
  intro z u v same
  exact (Contact.whole Q u v).mp
    (fun t => same t (.inr (fun ⟨a,xa,_⟩ => z a xa)))

/-- Test at the contact itself. If its direction is full, both
    entries must be absent. Otherwise inclusion supplies agreement. -/
theorem contact_probe_blank (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (x : X) :
    CalBlank (CalAxis (Contact.Agree Q)) x ↔ Origin Q x := by
  constructor
  · intro blank
    apply (contact_full sym zero rot).mp
    intro u v same
    apply (Contact.whole Q u v).mp
    intro t
    rcases blank t with full|pass
    · have z := (contact_full sym zero rot).mp full
      exact ⟨fun h => (z u (sym _ _ h)).elim,fun h => (z v (sym _ _ h)).elim⟩
    exact pass u v same t (.inl (fun _ => Iff.rfl))
  intro z k
  exact .inr (fun u v same => (contact_full sym zero rot).mpr z u v same k)

/-- A positive entry is enough to run a comparison step backwards.
    It certifies that the fixed argument has a live row. -/
theorem contact_back (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (move : CalMove (Contact.Agree Q) o k x y) (hit : Q y k) : Q x k := by
  have live : ¬ CalRow (Contact.Agree Q) k o :=
    fun row => zero y ((calibration_row.mp row y).mp (sym _ _ hit))
  exact (move live k (.inl (fun _ => Iff.rfl))).mpr hit

theorem contact_value (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (row : SameRow Q i e)
    (value : CalValue (CalAxis (Contact.Agree Q)) (Contact.Agree Q) i o e e a) :
    Q a e := by
  obtain ⟨_,q,t,p,aq,it,qp,te,pe⟩ := value
  have p1 := contact_back sym zero pe loop
  have p2 := contact_back sym zero te (sym _ _ p1)
  have p3 := contact_back sym zero qp (sym _ _ p2)
  have p4 := contact_back sym zero it (sym _ _ p3)
  exact (rw_column sym row).mp (contact_back sym zero aq (sym _ _ p4))

/-- The comparisons at a mark may use any name of the unit.
    An axial reading touching the mark must name the unit row. -/
theorem contact_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (row : SameRow Q i e) (axis : CalAxis (Contact.Agree Q) i a) (hit : Q a e) :
    SameRow Q e a := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have incl := axis.resolve_left (fun full => (contact_full sym zero rot).mp full e hit)
  have ea : Aligned Q e a := by
    apply (cover a).resolve_left
    rintro ⟨t,ft,at'⟩
    have same : Contact.Agree Q i t o := by
      intro u iu
      have eu := total_aligned_flip (am_along (total_aligned_flip (frame_direction.mp iu)) row)
      have quiet := hs_axis_quiet sym rot fe zero
        (hs_closure_axes zero sym (repeat_closure sym loop run)) off eu
      exact ⟨fun h => (quiet t ft (sym _ _ h)).elim,fun h => (zero u h).elim⟩
    exact zero a ((incl t o same a (.inl (fun _ => Iff.rfl))).mp (sym _ _ at'))
  exact ge_touch ea loop hit

/-- Saturate only the first input and the output under row equality. -/
theorem contact_transfer {T : X → X → X → Prop} (probe : ProbeSum Q T)
    (ea : SameRow Q e a) (orow : SameRow Q o r) (abr : T a b r) :
    ∃ U, ProbeSum Q U ∧ U e b o := by
  let U := fun x y z => ∃ i j, SameRow Q x i ∧ SameRow Q z j ∧ T i y j
  refine ⟨U,⟨?_,?_,?_⟩,a,r,ea,orow,abr⟩
  · intro x y
    obtain ⟨z,h⟩ := probe.total x y
    exact ⟨z,x,z,am_refl,am_refl,h⟩
  · intro p zero x
    obtain ⟨left,right⟩ := probe.zero zero x
    exact ⟨⟨p,x,am_refl,am_refl,left⟩,x,x,am_refl,am_refl,right⟩
  rintro k x u y v z w nk xu yv ⟨i,j,xi,zj,ij⟩ ⟨l,m,ul,wm,lm⟩
  have same : Same Q k i l := fun t rt =>
    (xi t).symm.trans ((xu t rt).trans (ul t))
  exact fun t rt => (zj t).trans ((probe.compatible nk same yv ij lm t rt).trans (wm t).symm)

/-- The second evaluation of just the self-contacting cell supplies
    a compatible total probe in which the unit has an opposite. -/
theorem contact_cell (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (row : SameRow Q i e) (z : CalSecond (Contact.Agree Q) i e e c) :
    ∃ T, ProbeSum Q T ∧ ∃ b, T e b o := by
  obtain ⟨r,full,a,b,_,value,add,_⟩ := z
  have zr := (contact_full sym zero rot).mp full
  have hit := contact_value sym loop zr row value
  have ea := contact_axis sym loop zero rot fe run cover row value.1 hit
  obtain ⟨T,probe,abr⟩ := (calibration_add_of (contact_probe_blank sym zero rot)
    (fun _ _ _ => frame_directional sym)).mp add
  have orow : SameRow Q o r := fun t =>
    ⟨fun h => (zero t h).elim,fun h => (zr t h).elim⟩
  obtain ⟨U,p,u⟩ := contact_transfer probe ea orow abr
  exact ⟨U,p,b,u⟩

#print axioms contact_full
#print axioms contact_probe_blank
#print axioms contact_back
#print axioms contact_value
#print axioms contact_axis
#print axioms contact_transfer
#print axioms contact_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

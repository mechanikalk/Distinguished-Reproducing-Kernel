import RHRepeatForce
import RHRepeatUnique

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

/-- Change the two inputs separately. Corresponding preimages of
    the same output must agree on direction membership. -/
def ContactTransport (Q U V : X → X → Prop) :=
  (∀ x, ∃ u, U x u) ∧ (∀ u, ∃ x, U x u) ∧
  (∀ x, ∃ u, V x u) ∧ (∀ u, ∃ x, V x u) ∧
  (∀ {x y u v}, U x u → V y v → (Q x y ↔ Q u v)) ∧
  ∀ {x y u}, U x u → V y u → ∀ k, Contact.A Q k x ↔ Contact.A Q k y

theorem contact_transport (d : Bridge Q Q U) :
    ContactTransport Q U U := by
  refine ⟨d.left,d.right,d.left,d.right,d.edge,?_⟩
  intro x y u xu yu k
  obtain ⟨t,kt⟩ := d.left k
  exact frame_direction.trans ((ir_aligned d kt xu).trans
    ((ir_aligned d kt yu).symm.trans frame_direction.symm))

/-- Compare the two ways of returning from a common output. -/
theorem contact_cross (sym : ∀ x y, Q x y → Q y x) (tr : ContactTransport Q U V) :
    sc_pair Q (fun x y => ∃ u, U x u ∧ V y u) (fun x y => ∃ u, V x u ∧ U y u) := by
  obtain ⟨ul,ur,vl,vr,edge,dir⟩ := tr
  apply repeat_paired.mp
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨u,xu⟩ := ul x
    obtain ⟨y,yu⟩ := vr u
    exact ⟨y,u,xu,yu⟩
  · intro y
    obtain ⟨u,yu⟩ := vl y
    obtain ⟨x,xu⟩ := ur u
    exact ⟨x,u,xu,yu⟩
  · rintro x y ⟨u,xu,yu⟩ k
    exact dir xu yu k
  · intro x
    obtain ⟨u,xu⟩ := vl x
    obtain ⟨y,yu⟩ := ur u
    exact ⟨y,u,xu,yu⟩
  · intro y
    obtain ⟨u,yu⟩ := ul y
    obtain ⟨x,xu⟩ := vr u
    exact ⟨x,u,xu,yu⟩
  · rintro x y ⟨u,xu,yu⟩ k
    exact (dir yu xu k).symm
  rintro x y z t ⟨u,xu,zu⟩ ⟨v,yv,tv⟩
  exact (edge xu yv).trans
    ((Iff.intro (sym u v) (sym v u)).trans
      ((edge tv zu).symm.trans (Iff.intro (sym t z) (sym z t))))

/-- One fixed row forces the whole first motion to fix every row.
    The blank case is handled at the point where it occurs. -/
theorem contact_fixed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ y, Contact.A Q e y) (run : Contact.Reproduce Q e)
    (p : sc_pair Q H G) (eb : H e b) (be : SameRow Q b e) (yz : H y z) :
    SameRow Q y z := by
  obtain ⟨A,q,sat⟩ := ge_saturate p
  have ee := sat _ _ _ eb be
  have az := sat _ _ _ yz am_refl
  rcases pmv_spread sym (pmv_of q) az with row|sep
  · exact row
  rcases repeat_roots sym loop run y (rw_align (sep e e ee am_refl)) with blank|⟨B,C,u,r,eu,uy⟩
  · have zero := (sc_origin p yz).mp blank
    exact fun t => ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩
  exact repeat_fixed sym off (pmv_of q) ee az (sc_join r r).1 ⟨u,eu,uy⟩

/-- A contact at the unit survives using the first transport in
    both slots. This fixes the discrepancy at the unit, hence everywhere. -/
theorem contact_agree (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ y, Contact.A Q e y) (run : Contact.Reproduce Q e)
    (tr : ContactTransport Q U V) (xe : Q x e) (xa : U x a) (ei : U e i) (ai : Q a i)
    (yu : U y u) (zu : V z u) : SameRow Q y z := by
  obtain ⟨b,bi⟩ := tr.2.2.2.1 i
  have p := contact_cross sym tr
  have xb := (tr.2.2.2.2.1 xa bi).mpr ai
  have be := ge_touch (total_aligned_flip ((p.1.2.2 ⟨i,ei,bi⟩ e).mp am_unit))
    (sym x b xb) (sym x e xe)
  exact contact_fixed sym loop off run p ⟨i,ei,bi⟩ be ⟨u,yu,zu⟩

/-- All contacts are now preserved and reflected with one transport. -/
theorem contact_bridge (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ y, Contact.A Q e y) (run : Contact.Reproduce Q e)
    (tr : ContactTransport Q U V) (xe : Q x e) (xa : U x a) (ei : U e i) (ai : Q a i) :
    Bridge Q Q U := by
  refine ⟨tr.1,tr.2.1,?_⟩
  intro p q u v pu qv
  obtain ⟨z,zv⟩ := tr.2.2.2.1 v
  have qz := contact_agree sym loop off run tr xe xa ei ai qv zv
  exact (rw_column sym qz).trans (tr.2.2.2.2.1 pu zv)

/-- For the perpendicular transport, self-contact of one image suffices. -/
theorem contact_perp (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (off : ¬ ∀ y, Contact.A Q e y) (run : Contact.Reproduce Q e)
    (tr : ContactTransport Q U V) (ei : U e i) (ii : Q i i)
    (quiet : ∀ x u, U x u → ∀ y, Contact.A Q y x → ¬ Q y u) :
    hs_perp_motion Q U :=
  ⟨contact_bridge sym loop off run tr loop ei ei ii,
    fun x u xu y yx => quiet x u xu y (frame_direction.mpr yx)⟩

#print axioms ContactTransport
#print axioms contact_transport
#print axioms contact_cross
#print axioms contact_fixed
#print axioms contact_agree
#print axioms contact_bridge
#print axioms contact_perp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

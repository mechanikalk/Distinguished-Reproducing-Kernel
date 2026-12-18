import RHEarlyAdjoint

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


/-- The perpendicular motion changes a paired scale to the inverse
    of its partner. This identity holds on every row. -/
theorem early_conj_motion (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (h : sc_pair Q H G) (xa : H x a) (xt : R x t) (au : R a u) (bt : G b t) :
    SameRow Q u b := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun v ev => hs_perp_line rot fe (rw_align ev))
  have axes : ∀ {v}, Aligned Q e v → SameRow Q o v ∨ ∃ L J, pmv_pair Q L J ∧ L e v :=
    fun hv => hs_closure_axes zero sym (repeat_closure sym loop run) hv
  intro i
  obtain ⟨j,ij⟩ := h.1.1 i
  have eq := (h.2.2 ij bt).trans (hs_pencil_balance sym rot fe zero slide oe axes off h ij xa xt au)
  exact ⟨fun q => sym _ _ (eq.mpr (sym _ _ q)),fun q => sym _ _ (eq.mp (sym _ _ q))⟩

/-- A live contact of p with the unit separates all points on the
    reference direction by their readings along p. -/
theorem early_conj_line (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ep : Q e p)
    (ex : Aligned Q e x) (ey : Aligned Q e y) (read : Same Q p x y) : SameRow Q x y := by
  rcases contact_reach sym loop run ex with zx|⟨_,_,h,k⟩
  · rcases contact_reach sym loop run ey with zy|⟨_,_,h,k⟩
    · exact fun t => ⟨fun q => (zx t q).elim,fun q => (zy t q).elim⟩
    obtain ⟨t,pt⟩ := h.2.1.1 p
    have hit := (h.2.2 k pt).mp ep
    have same := (rw_same sym).mpr read t (rw_line.mpr ((h.2.1.2.2 pt p).mp am_unit))
    exact (zx t (same.mpr hit)).elim
  obtain ⟨t,pt⟩ := h.2.1.1 p
  have hit := (h.2.2 k pt).mp ep
  have same := (rw_same sym).mpr read t (rw_line.mpr ((h.2.1.2.2 pt p).mp am_unit))
  have xy := total_aligned_flip ((h.1.2.2 k y).mp (total_aligned_flip ey))
  exact ge_touch xy hit (same.mp hit)

/-- Pull back a common axial reading through a slide. The two
    preimages are silent along e. Turning them back puts both on
    the reference direction, where p separates them. -/
theorem early_two_reads (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (m : Slide Q f M) (oa : M o a) (ax : Same Q e a x) (ay : Same Q e a y)
    (pd : R p d) (ep : Q e p) (dxy : Same Q d x y) : SameRow Q x y := by
  have ne : ¬ Origin Q e := fun h => h e loop
  have nd : ¬ Origin Q d := fun h => (rot.1.origin pd).mpr h e (sym _ _ ep)
  obtain ⟨i,ix⟩ := m.toParallel.onto x
  obtain ⟨j,jy⟩ := m.toParallel.onto y
  obtain ⟨u,ui⟩ := rot.1.right i
  obtain ⟨v,vj⟩ := rot.1.right j
  have axis {b c z : X} (bc : R b c) (cz : M c z) (az : Same Q e a z) : Aligned Q e b := by
    have oc := (m.toParallel.compare ne oa cz).mpr az
    have quiet := rr_quiet rot.1.flip fe bc (fun t et ct => zero t ((oc t et).mpr ct))
    exact (cover b).resolve_left (fun ⟨t,ft,bt⟩ => quiet t ft bt)
  have uv := hs_turn_same rot.1.flip pd ui vj ((m.toParallel.compare nd ix jy).mpr dxy)
  have row := early_conj_line sym loop run ep (axis ui ix ax) (axis vj jy ay) uv
  apply pmx_row sym (pmx_of m.toParallel) ix jy
  intro t
  obtain ⟨l,lt⟩ := rot.1.right t
  exact (rot.1.edge ui lt).symm.trans ((row l).trans (rot.1.edge vj lt))

#print axioms early_conj_motion
#print axioms early_conj_line
#print axioms early_two_reads
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

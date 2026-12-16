import ReturnMeetBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}


/-- A stationary row anywhere forces the reference row to be stationary
when the turns and paired motions cover each direction. -/
theorem mt_mv_still (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (fixed : rb_still Q y) : rb_still Q e := by
  obtain ⟨a,D,d,ya,ea⟩ := turn y
  have fixedA : rb_still Q a := by
    intro H J p z az
    obtain ⟨w,wz⟩ := d.right z
    exact (ir_push_row d ya wz).mp
      (fixed _ _ (ir_pair d.flip p) w ⟨a,z,ya,wz,az⟩)
  obtain ⟨_,_,p,u⟩ := ex_cover_axis axes ea
  intro H J h z ez t
  exact (fixedA _ _ (rb_shift_back p) _ u t).symm.trans
    (fixedA _ _ (sc_join (rb_shift_back p) h) _ ⟨e,u,ez⟩ t)

/-- A turn transports the reference contact alternative to any line. -/
theorem mt_mv_decide (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (self : sx_quiet Q e e) (k x : X) :
    (∃ a, Radial Q k a ∧ Q x a) ∨ sx_quiet Q k x := by
  obtain ⟨c,D,d,kc,ec⟩ := turn k
  obtain ⟨u,xu⟩ := d.left x
  rcases mt_decide sym step self u with ⟨t,rt,ut⟩|q
  · obtain ⟨b,bt⟩ := d.right t
    have ct := ex_transitive sym axes turn (total_aligned_flip ec)
      (show Aligned Q e t from ⟨_,rt,fun _ => Iff.rfl⟩)
    obtain ⟨a,ra,row⟩ := (ir_aligned d kc bt).mpr ct
    exact .inl ⟨a,ra,sym _ _ ((row x).mpr (sym _ _ ((d.edge xu bt).mpr ut)))⟩
  exact .inr (rr_quiet d.flip kc xu
    (ex_reverse sym axes turn (ex_along sym axes turn ec (ex_reverse sym axes turn q))))

/-- The isolated contact stays unique up to rows after moving the column
along its line. -/
theorem mt_mv_pin (sym : ∀ x y, Q x y → Q y x)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (pin : ∀ z, sx_quiet Q e z → Q z k → z=e)
    (kb : Aligned Q k b) (qx : sx_quiet Q e x) (qz : sx_quiet Q e z)
    (xb : Q x b) (zb : Q z b) : SameRow Q x z := by
  obtain ⟨_,_,p,bk⟩ := ex_orbit sym axes turn (total_aligned_flip kb)
  obtain ⟨u,xu⟩ := p.2.1.1 x
  obtain ⟨v,zv⟩ := p.2.1.1 z
  have ue := pin u (ex_along sym axes turn (p.2.1.aligned xu) qx)
    (sym _ _ ((p.2.2 bk xu).mp (sym _ _ xb)))
  have ve := pin v (ex_along sym axes turn (p.2.1.aligned zv) qz)
    (sym _ _ ((p.2.2 bk zv).mp (sym _ _ zb)))
  apply (ge_rows (sc_swap sym p) xu zv).mpr
  subst u
  subst v
  exact fun _ => Iff.rfl

/-- A common column on a line gives the same reading on the whole line. -/
theorem mt_mv_common (sym : ∀ x y, Q x y → Q y x)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (kb : Aligned Q k b) (xb : Q x b) (zb : Q z b) : Same Q k x z := by
  intro t rt
  obtain ⟨a,ra,row⟩ := ex_transitive sym axes turn (total_aligned_flip kb)
    (show Aligned Q k t from ⟨_,rt,fun _ => Iff.rfl⟩)
  have equiv (w : X) : Q w a ↔ Q w t :=
    ⟨fun h => sym _ _ ((row w).mp (sym _ _ h)),fun h => sym _ _ ((row w).mpr (sym _ _ h))⟩
  exact (equiv x).symm.trans ((rb_shift_meet sym xb zb a ra).trans (equiv z))

/-- Moving both positive readings first by a paired motion and then
by the displacement reduces their joint uniqueness to the given pin. -/
theorem mt_mv_cross (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (self : sx_quiet Q e e)
    (pin : ∀ z, sx_quiet Q e z → Q z k → z=e)
    (ky : M k y) (still : sx_quiet Q k y)
    (ea : Aligned Q e a) (kb : Aligned Q k b)
    (xa : Q x a) (za : Q z a) (xb : Q x b) (zb : Q z b) : SameRow Q x z := by
  obtain ⟨_,_,p,ae⟩ := ex_orbit sym axes turn (total_aligned_flip ea)
  obtain ⟨c,bc⟩ := p.1.1 b
  obtain ⟨u,xu⟩ := p.2.1.1 x
  obtain ⟨v,zv⟩ := p.2.1.1 z
  have ue := sym _ _ ((p.2.2 ae xu).mp (sym _ _ xa))
  have ve := sym _ _ ((p.2.2 ae zv).mp (sym _ _ za))
  have uc := sym _ _ ((p.2.2 bc xu).mp (sym _ _ xb))
  have vc := sym _ _ ((p.2.2 bc zv).mp (sym _ _ zb))
  have kc := (p.1.2.2 bc k).mp kb
  have nk := ex_live (ex_live_e sym step) axes turn k
  obtain ⟨w,uw⟩ := step.1.total u
  obtain ⟨j,vj⟩ := step.1.total v
  have same := (step.1.compare nk uw vj).mp (mt_mv_common sym turn axes kc uc vc)
  have off := (ex_contact_of sym step self).2
  rcases mt_mv_decide sym step turn axes self k w with ⟨r,rr,wr⟩|q
  · have row := mt_mv_pin sym turn axes pin ⟨r,rr,fun _ => Iff.rfl⟩
      ((off _ _ uw).mp ue) ((off _ _ vj).mp ve) wr ((same r rr).mp wr)
    exact (ge_rows (sc_swap sym p) xu zv).mpr
      (dc_parallel_row sym (parallel_reverse step.1) uw vj row)
  have sk : Same Q k w y := fun t rt =>
    ⟨fun h => (q _ rt h).elim,fun h => (still _ rt h).elim⟩
  obtain ⟨r,rr,row⟩ := kc
  have ur := sym _ _ ((row u).mpr (sym _ _ uc))
  exact (ex_self sym axes turn self k _ rr (((step.1.compare nk uw ky).mpr sk r rr).mp ur)).elim

/-- Conjugate the displacement by a turn taking k to the reference
line. This brings two points quiet on both lines back to points with
a shared positive reading on the k-line. -/
theorem mt_mv_joint (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (self : sx_quiet Q e e)
    (pin : ∀ z, sx_quiet Q e z → Q z k → z=e)
    (ky : M k y) (still : sx_quiet Q k y)
    (qx : sx_quiet Q e x) (qz : sx_quiet Q e z)
    (kx : sx_quiet Q k x) (kz : sx_quiet Q k z) : SameRow Q x z := by
  obtain ⟨a,D,d,ka,ea⟩ := turn k
  obtain ⟨b,be⟩ := d.right e
  have kb := (ir_aligned d ka be).mpr (total_aligned_flip ea)
  let T := ir_push (fun u v => D v u) M
  have g : Generation.Parallel Q T := ir_parallel d.flip step.1
  have positive : ∀ i w, T i w → sx_quiet Q k w → Q i b := by
    rintro i w ⟨u,v,iu,wv,uv⟩ kw
    have av := rr_quiet d ka wv kw
    have ev := ex_reverse sym axes turn
      (ex_along sym axes turn (total_aligned_flip ea) (ex_reverse sym axes turn av))
    exact (d.edge iu be).mpr (((ex_contact_of sym step self).2 _ _ uv).mpr ev)
  obtain ⟨i,ix⟩ := g.onto x
  obtain ⟨j,jz⟩ := g.onto z
  have ib := positive i x ix kx
  have jb := positive j z jz kz
  have same := (g.compare (ex_live_e sym step) ix jz).mpr
    (fun t rt => ⟨fun h => (qx _ rt h).elim,fun h => (qz _ rt h).elim⟩)
  apply dc_parallel_row sym g ix jz
  rcases mt_decide sym step self i with ⟨r,rr,ir⟩|qi
  · exact mt_mv_cross sym step turn axes self pin ky still
      ⟨r,rr,fun _ => Iff.rfl⟩ kb ir ((same r rr).mp ir) ib jb
  exact mt_mv_pin sym turn axes pin kb qi
    (fun t rt jt => qi t rt ((same t rt).mpr jt)) ib jb

/-- If the displacement preserves silence on k's line, its image of k
is quiet on both lines. Every paired motion fixes that row, and a turn
carries this conclusion back to the reference. -/
theorem mt_preserved (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (self : sx_quiet Q e e) (ek : Q e k)
    (pin : ∀ z, sx_quiet Q e z → Q z k → z=e)
    (ky : M k y) (still : sx_quiet Q k y) : rb_still Q e := by
  have ey := ((ex_contact_of sym step self).2 _ _ ky).mp (sym _ _ ek)
  apply mt_mv_still axes turn (y:=y)
  intro H J p z yz
  have a := p.1.aligned yz
  exact mt_mv_joint sym step turn axes self pin ky still ey
    (ex_along sym axes turn a ey) still (ex_along sym axes turn a still)

#print axioms mt_mv_still
#print axioms mt_mv_decide
#print axioms mt_mv_pin
#print axioms mt_mv_common
#print axioms mt_mv_cross
#print axioms mt_mv_joint
#print axioms mt_preserved
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

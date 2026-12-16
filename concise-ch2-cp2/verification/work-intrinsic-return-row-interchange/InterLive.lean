import UnitSelect
import ReturnArithmeticForm

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- A free reference and a transverse contact symmetry. No relation between the turn and paired motions is specified. -/
def dc_grid (Q : X → X → Prop) (e o : X) (P : X → X → Prop) :=
  (∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j) ∧
  ∀ a, Aligned Q e a → SameRow Q a o ∨
    ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      op_path P (Chain H H) (Chain J J) e a

theorem dc_axes (g : dc_grid Q e o P) {a : X} (al : Aligned Q e a) :
    SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  rcases g.2 _ al with row|⟨H,J,i,pair,ei,ia,_⟩
  · exact .inl (fun t => (row t).symm)
  exact .inr ⟨_,_,pmv_join pair pair,i,ei,ia⟩

/-- A positive contact on the reference axis determines its row.
    The two possible exceptional representatives need not be equal. -/
theorem dc_touch (g : dc_grid Q e o P) (ax : Aligned Q e x)
    (ay : Aligned Q e y) (xt : Q x t) (yt : Q y t) : SameRow Q x y := by
  rcases dc_axes g ax with ox|⟨_,_,p,ex⟩
  · rcases dc_axes g ay with oy|⟨_,_,p,ey⟩
    · exact fun k => (ox k).symm.trans (oy k)
    exact ge_touch ((p.1.2.2 ey x).mp (total_aligned_flip ax)) xt yt
  exact ge_touch (total_aligned_flip ((p.1.2.2 ex y).mp (total_aligned_flip ay))) xt yt

def il_raw (Q : X → X → Prop) (e o f : X) (M P : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ (¬ Origin Q f) ∧ rw_step Q e f M ∧ dc_grid Q e o P

def il_at (Q : X → X → Prop) (e : X) :=
  ∃ o f M P, il_raw Q e o f M P

theorem il_outside (w : il_raw Q e o f M P) : ¬ ∀ y, Aligned Q e y := by
  exact ge_off w.1 w.2.2.2.2.1 w.2.2.2.1

/-- Exact contact preservation follows for every positive pair on
    the raw relation, including presentations with repeated rows. -/
theorem il_reflection (h : il_at Q e) : ∀ H J, pmv_pair Q H J → sc_pair Q H J := by
  obtain ⟨o,f,M,P,w⟩ := h
  exact fun _ _ p => rw_motion_reflect w.1 (dc_axes w.2.2.2.2.2.2) (il_outside w) p

theorem il_moving (w : il_raw Q e o f M P) : ¬ rb_still Q e := by
  intro still
  have upgrade := il_reflection (Q := Q) (e := e) ⟨o,f,M,P,w⟩
  obtain ⟨T,i,j,p,ei,je,no⟩ := w.2.2.2.2.2.2.1
  have pair := upgrade _ _ p
  exact no fun k => (still _ _ pair i ei k).symm.trans
    (still _ _ (rb_shift_back (sc_swap w.1 pair)) j je k)

/-- An exceptional row cannot be the destination of any paired motion. -/
theorem il_excluded (w : il_raw Q e o f M P) (p : sc_pair Q A B)
    (ea : A e a) : ¬ SameRow Q a o := by
  intro ao
  have moving := il_moving w
  have upgrade := il_reflection (Q := Q) (e := e) ⟨o,f,M,P,w⟩
  obtain ⟨sym,m,oe,q,_,s,g⟩ := w
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩
  have contact := (pmx_contact sym step q).2
  have part {x u} (xu : M x u) (xe : Q x e) :=
    ((s _ _ xu).resolve_left (fun ⟨t,rt,ut⟩ => (contact _ _ xu).mp xe t rt ut)).2
  have loc : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
    intro x xe
    obtain ⟨u,xu⟩ := m.1 x
    rcases part xu xe with rx|⟨_,a,V,_,_,v,xa,ra⟩
    · exact ⟨x,Eq,⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
        by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,rx⟩
    exact ⟨a,V,v,xa,ra⟩
  have pin {x u} (xu : M x u) (eu : sx_quiet Q e u) (fu : sx_quiet Q f u) :=
    (part xu ((contact _ _ xu).mpr eu)).resolve_right
      (fun ⟨t,_,_,rt,ut,_⟩ => fu t rt ut)
  have joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
      sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
    intro x y ex fx ey fy
    obtain ⟨i,ix⟩ := m.2.1 x
    obtain ⟨j,jy⟩ := m.2.1 y
    exact pmx_row sym m ix jy (dc_touch g (pin ix ex fx) (pin jy ey fy)
      ((contact _ _ ix).mpr ex) ((contact _ _ jy).mpr ey))
  apply pmx_fixed sym step loc q joint _ moving
  intro x rx
  rcases dc_axes g (rw_align rx) with ox|⟨_,_,h,ex⟩
  · obtain ⟨H,w,hit⟩ := ge_saturate p
    exact ⟨_,_,w,hit _ _ _ ea (fun k => (ao k).trans (ox k))⟩
  exact ⟨_,_,upgrade _ _ h,ex⟩

theorem il_raw_exact (w : il_raw Q e o f M P) (p : pmv_pair Q H J) : sc_pair Q H J :=
  il_reflection (Q := Q) (e := e) ⟨o,f,M,P,w⟩ _ _ p

theorem il_step (w : il_raw Q e o f M P) : pmx_step Q e o M := by
  obtain ⟨_,m,oe,_,_,s,_⟩ := w
  exact ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩

theorem il_raw_axis (w : il_raw Q e o f M P) (ax : Aligned Q e a) :
    SameRow Q a o ∨ ∃ H J, sc_pair Q H J ∧ H e a := by
  rcases dc_axes w.2.2.2.2.2.2 ax with ox|⟨H,J,p,ea⟩
  · exact .inl (fun t => (ox t).symm)
  exact .inr ⟨H,J,il_reflection ⟨o,f,M,P,w⟩ _ _ p,ea⟩

theorem il_raw_part (w : il_raw Q e o f M P) (xu : M x u) (xe : Q x e) :
    Aligned Q e x ∨ ∃ t a V, Radial Q f t ∧ Q u t ∧ Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  have off := ((pmx_contact w.1 (il_step w) w.2.2.2.1).2 _ _ xu).mp xe
  exact ((w.2.2.2.2.2.1 _ _ xu).resolve_left (fun ⟨t,rt,ut⟩ => off t rt ut)).2

theorem il_raw_local (w : il_raw Q e o f M P) :
    ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  intro x xe
  obtain ⟨u,xu⟩ := w.2.1.1 x
  rcases il_raw_part w xu xe with rx|⟨_,a,V,_,_,v,xa,ra⟩
  · exact ⟨x,Eq,⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
      by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,rx⟩
  exact ⟨a,V,v,xa,ra⟩

theorem il_pin (w : il_raw Q e o f M P) (xu : M x u) (eu : sx_quiet Q e u)
    (fu : sx_quiet Q f u) : Aligned Q e x :=
  (il_raw_part w xu (((pmx_contact w.1 (il_step w) w.2.2.2.1).2 _ _ xu).mpr eu)).resolve_right
    (fun ⟨t,_,_,rt,ut,_⟩ => fu t rt ut)

theorem il_joint (w : il_raw Q e o f M P) :
    ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
  intro x y ex fx ey fy
  obtain ⟨i,ix⟩ := w.2.1.2.1 x
  obtain ⟨j,jy⟩ := w.2.1.2.1 y
  have contact := (pmx_contact w.1 (il_step w) w.2.2.2.1).2
  exact pmx_row w.1 w.2.1 ix jy (dc_touch w.2.2.2.2.2.2
    (il_pin w ix ex fx) (il_pin w jy ey fy)
    ((contact _ _ ix).mpr ex) ((contact _ _ jy).mpr ey))

theorem il_miss (w : il_raw Q e o f M P) : ¬ ∃ k, Q e k ∧ Q o k := by
  rintro ⟨k,ek,ok⟩
  apply pmx_fixed w.1 (il_step w) (il_raw_local w) w.2.2.2.1 (il_joint w) _ (il_moving w)
  intro a ra
  apply (il_raw_axis w (rw_align ra)).resolve_left
  intro ao
  obtain rfl := ra.resolve_right fun h => h ⟨k,ek,(ao k).mpr ok⟩
  exact il_excluded w (sc_refl Q) rfl ao

theorem il_fixed (w : il_raw Q e o f M P) : rb_still Q o := by
  intro A B p z oz
  have al := (p.1.2.2 oz e).mp (rw_align (.inr (il_miss w)))
  rcases il_raw_axis w al with zo|⟨_,_,h,ez⟩
  · exact fun k => (zo k).symm
  exact (il_excluded w (sc_join h (rb_shift_back p)) ⟨z,ez,oz⟩ (fun _ => Iff.rfl)).elim

theorem il_alone (w : il_raw Q e o f M P) (ox : Q o x) : SameRow Q x o := by
  have stop := rb_still_next w.1 (il_fixed w) ox
  have rx : Radial Q e x := by
    right
    rintro ⟨k,ek,xk⟩
    exact il_moving w (rb_still_next w.1 (rb_still_next w.1 stop xk) (w.1 _ _ ek))
  rcases il_raw_axis w (rw_align rx) with row|⟨_,_,p,ex⟩
  · exact row
  have row := stop _ _ (rb_shift_back p) e ex
  obtain ⟨b,be⟩ := (pmx_contact w.1 (il_step w) w.2.2.2.1).1
  obtain rfl := rx.resolve_right fun h => h ⟨b,w.1 _ _ be,(row b).mpr (w.1 _ _ be)⟩
  exact (il_moving w stop).elim

/-- A loop at the exception would force the forward shift to send
    neighbors of one contact into its row. This forces the transverse
    mark onto the reference axis, contradicting its quiet readings. -/
theorem il_origin (w : il_raw Q e o f M P) : Origin Q o := by
  have step := il_step w
  have q := w.2.2.2.1
  have sym := w.1
  intro r h
  have oo : Q o o := (il_alone w h o).mp (sym _ _ h)
  have fo : ¬ SameRow Q f o := fun row => q o (.inr (il_miss w)) ((row o).mpr oo)
  have oe : ¬ Q o e := fun hit => il_excluded w (sc_refl Q) rfl (il_alone w hit)
  obtain ⟨t,rt,et⟩ := (step.2.2 _ _ step.2.1).resolve_left oe
  obtain ⟨_,_,p,pt⟩ := (il_raw_axis w (rw_align rt)).resolve_left
    (fun row => oe ((row e).mp (sym _ _ et)))
  have out : ¬ Aligned Q e f := by
    intro ef
    obtain ⟨_,_,m,ef'⟩ := (il_raw_axis w ef).resolve_left fo
    exact oc_quiet sym (rb_shift_back m) ef' q t rt et
  obtain ⟨v,tv⟩ := step.1.1 t
  have vo : ¬ SameRow Q v o := fun row => ((pmx_contact sym step q).2 _ _ tv).mp (sym _ _ et)
    o (.inr (il_miss w)) ((row o).mpr oo)
  have live {i u} (iu : M i u) (uo : SameRow Q u o) (io : SameRow Q i o) : False :=
    oe (sym _ _ ((pmx_row sym step.1 iu step.2.1 io o).mp ((uo o).mpr oo)))
  have spread {i j u v k} (iv : M i v) (vo : SameRow Q v o)
      (ju : M j u) (ik : Q i k) (jk : Q j k) : SameRow Q u o := by
    have ko : Radial Q k o := by
      right
      rintro ⟨s,ks,os⟩
      have kEq := il_alone w ((il_alone w os k).mp (sym _ _ ks))
      exact live iv vo (il_alone w ((kEq i).mp (sym _ _ ik)))
    have same := step.1.2.2 (fun z => z i (sym _ _ ik)) iv ju (rb_shift_meet sym ik jk)
    exact il_alone w (sym _ _ ((same _ ko).mp ((vo o).mpr oo)))
  obtain ⟨x,xo⟩ := step.1.2.1 o
  have idO : SameRow Q o o := fun _ => Iff.rfl
  have tx : Aligned Q t x :=
    rw_align (.inr fun ⟨k,tk,xk⟩ => vo (spread xo idO tv xk tk))
  have ex := total_aligned_flip ((p.1.2.2 pt x).mpr (total_aligned_flip tx))
  obtain ⟨_,_,l,px⟩ := (il_raw_axis w ex).resolve_left (live xo idO)
  obtain ⟨u,fu⟩ := step.1.1 f
  have uo : ¬ SameRow Q u o := fun row => out (total_aligned_flip ((p.1.2.2 pt f).mpr
    (rw_align (.inr fun ⟨k,fk,tk⟩ => vo (spread fu row tv fk tk)))))
  exact out (total_aligned_flip ((l.1.2.2 px f).mpr
    (rw_align (.inr fun ⟨k,fk,xk⟩ => uo (spread xo idO fu xk fk)))))

#print axioms dc_grid
#print axioms dc_axes
#print axioms dc_touch
#print axioms il_raw
#print axioms il_at
#print axioms il_outside
#print axioms il_reflection
#print axioms il_moving
#print axioms il_excluded
#print axioms il_raw_exact
#print axioms il_step
#print axioms il_raw_axis
#print axioms il_raw_part
#print axioms il_raw_local
#print axioms il_pin
#print axioms il_joint
#print axioms il_miss
#print axioms il_fixed
#print axioms il_alone
#print axioms il_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import UnitReturn
import UnitModels

/-! Transverse symmetry from contacts. Start with ixc_select and ixc_return.
    This is a standalone module relative to the earlier Lean build.
    Do not import the other Inter modules into this file. -/

namespace Concise.ContactInput

def transverse {X : Type} (Q : X → X → Prop) : Prop :=
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let along (x y : X) := row x y ∨ ¬ ∃ z, Q x z ∧ Q y z
  let same (k x y : X) := ∀ w, along k w → (Q x w ↔ Q y w)
  let motion (T : X → X → Prop) :=
    (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧ ∀ {x y}, T x y → ∀ k, along k x ↔ along k y
  let pair (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → Q x y → Q u v
  let turn (D : X → X → Prop) :=
    (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧ ∀ {x y u v}, D x u → D y v → (Q x y ↔ Q u v)
  let shift (M : X → X → Prop) :=
    (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧ ∀ {k x y u v}, ¬ (∀ w, ¬ Q k w) →
      M x u → M y v → same k x y → same k u v
  let twice (A : X → X → Prop) (x y : X) := ∃ z, A x z ∧ A z y
  ∃ e o f M P, (∀ x y, Q x y → Q y x) ∧ shift M ∧ M o e ∧
    (∀ t, along e t → ¬ Q f t) ∧ (¬ ∀ t, ¬ Q f t) ∧
    (∀ x u, M x u → (∃ t, along e t ∧ Q u t) ∨ Q x e ∧
      (along e x ∨ ∃ t a V, along f t ∧ Q u t ∧ turn V ∧ V x a ∧ along e a)) ∧
    (∃ T i j, pair P T ∧ P e i ∧ T j e ∧ ¬ row i j) ∧
    ∀ a, along e a → row a o ∨
      ∃ H J i, pair H J ∧ H e i ∧ H i a ∧
        ∃ b c d z, twice J b e ∧ P b c ∧ twice H c z ∧ twice J d a ∧ P d z

#print axioms transverse
end Concise.ContactInput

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

/- 1. The five witnesses, contact reflection, and the blank row -/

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

/- 2. Reading the starting condition -/

theorem ixc_literal : Concise.ContactInput.transverse Q ↔ ∃ e, il_at Q e := by
  constructor
  · rintro ⟨e,o,f,M,P,sym,⟨ml,mr,shift⟩,oe,q,nf,split,
      ⟨T,i,j,⟨p,t,pair⟩,ei,je,ne⟩,grid⟩
    refine ⟨e,o,f,M,P,sym,⟨ml,mr,?_⟩,oe,fun x r => q x (rw_line.mpr (rw_align r)),
      nf,?_,⟨T,i,j,⟨rw_pair_literal.mp p,rw_pair_literal.mp t,pair⟩,ei,je,ne⟩,?_⟩
    · exact fun nk xu yv s => (rw_same sym).mp (shift nk xu yv ((rw_same sym).mpr s))
    · intro x u xu
      rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,⟨l,n,b⟩,xa,ra⟩⟩
      · exact .inl (rw_hit sym r ut)
      · exact .inr ⟨xe,.inl (rw_line.mp r)⟩
      obtain ⟨w,rw,uw⟩ := rw_hit sym r ut
      exact .inr ⟨xe,.inr ⟨_,_,V,rw,uw,⟨l,n,b⟩,xa,rw_line.mp ra⟩⟩
    intro a r
    rcases grid _ (rw_line.mpr r) with row|⟨H,J,z,⟨h,j,b⟩,rest⟩
    · exact .inl row
    exact .inr ⟨H,J,z,⟨rw_pair_literal.mp h,rw_pair_literal.mp j,b⟩,rest⟩
  rintro ⟨e,o,f,M,P,sym,⟨ml,mr,shift⟩,oe,q,nf,split,
    ⟨T,i,j,⟨p,t,pair⟩,ei,je,ne⟩,grid⟩
  refine ⟨e,o,f,M,P,sym,⟨ml,mr,?_⟩,oe,?_,nf,?_,⟨T,i,j,⟨rw_pair_literal.mpr p,rw_pair_literal.mpr t,pair⟩,ei,je,ne⟩,?_⟩
  · exact fun nk xu yv s => (rw_same sym).mpr (shift nk xu yv ((rw_same sym).mp s))
  · intro w r fw
    obtain ⟨_,s,h⟩ := rw_hit sym r fw
    exact q _ s h
  · intro x u xu
    rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,b,xa,ra⟩⟩
    · exact .inl ⟨t,rw_line.mpr (rw_align r),ut⟩
    · exact .inr ⟨xe,.inl (rw_line.mpr r)⟩
    exact .inr ⟨xe,.inr ⟨t,a,V,rw_line.mpr (rw_align r),ut,
      ⟨b.left,b.right,fun u v => b.edge u v⟩,xa,rw_line.mpr ra⟩⟩
  intro a r
  rcases grid _ (rw_line.mp r) with row|⟨H,J,z,⟨h,j,b⟩,rest⟩
  · exact .inl row
  exact .inr ⟨H,J,z,⟨rw_pair_literal.mpr h,rw_pair_literal.mpr j,b⟩,rest⟩


/-- Every older witness already provides a nonblank transverse direction. -/
theorem ixc_drop (w : un_marked Q e o f M D P) : il_raw Q e o f M P := by
  have step := un_step w
  obtain ⟨sym,m,oe,q,d,fe,split,phase,grid⟩ := w
  refine ⟨sym,m,oe,q,fun h => pmx_live sym step ((d.origin fe).mp h),split,phase,?_⟩
  intro a ra
  rcases grid a ra with ao|⟨H,J,i,_,_,p,ei,ia,_,_,_,path⟩
  · exact .inl ao
  exact .inr ⟨H,J,i,p,ei,ia,path⟩

theorem ixc_weaken (h : Concise.ContactInput.unscaled Q) : Concise.ContactInput.transverse Q := by
  obtain ⟨_,_,_,_,_,_,w⟩ := un_literal.mp h
  exact ixc_literal.mpr ⟨_,_,_,_,_,ixc_drop w⟩

/- 3. The contact period without commuting squares -/

def dc_raw (Q : X → X → Prop) (e o f : X) (M D P : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rw_step Q e f M ∧ dc_grid Q e o P

def dc_at (Q : X → X → Prop) (e : X) :=
  ∃ o f M D P, dc_raw Q e o f M D P

/-- Criterion at the recovered unit. -/
def dc_closed (Q : X → X → Prop) (e o : X) (P : X → X → Prop) :=
  (∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j) ∧
  ∀ a, Aligned Q e a → SameRow Q a o ∨
    ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      (Q a e → Chain H H a e) ∧ op_path P (Chain H H) (Chain J J) e a

def dc_marked (Q : X → X → Prop) (e o f : X) (M D P : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rw_step Q e f M ∧ dc_closed Q e o P

/-- A turn carrying f to the live reference guarantees that f is live.
    The earlier reflection and origin proofs apply verbatim. -/
theorem dc_live (w : dc_raw Q e o f M D P) : il_raw Q e o f M P := by
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩
  exact ⟨sym,m,oe,q,fun z => pmx_live sym step ((d.origin fe).mp z),s,g⟩

theorem dc_reflection (h : dc_at Q e) : ∀ H J, pmv_pair Q H J → sc_pair Q H J := by
  obtain ⟨o,f,M,D,P,w⟩ := h
  exact il_reflection (Q := Q) (e := e) ⟨o,f,M,P,dc_live w⟩

theorem dc_outside (w : dc_raw Q e o f M D P) : ¬ ∀ y, Aligned Q e y :=
  il_outside (dc_live w)

theorem dc_excluded (w : dc_raw Q e o f M D P) (p : sc_pair Q A B)
    (ea : A e a) : ¬ SameRow Q a o :=
  il_excluded (dc_live w) p ea

theorem dc_step (w : dc_raw Q e o f M D P) : pmx_step Q e o M :=
  il_step (dc_live w)

theorem dc_raw_axis (w : dc_raw Q e o f M D P) (ax : Aligned Q e a) :
    SameRow Q a o ∨ ∃ H J, sc_pair Q H J ∧ H e a :=
  il_raw_axis (dc_live w) ax

theorem dc_origin (w : dc_raw Q e o f M D P) : Origin Q o :=
  il_origin (dc_live w)

/-- Agreement at the mark forces agreement on every input row, and on
    every row read backwards through the respective partner. -/
theorem dc_faithful (w : dc_raw Q e o f M D P)
    (p : sc_pair Q A B) (q : sc_pair Q H J)
    (ea : A e a) (eb : H e b) (ab : SameRow Q a b) :
    (∀ x y u v, A x u → H y v → SameRow Q x y → SameRow Q u v) ∧
    (∀ x y z, B x z → J y z → SameRow Q x y) := by
  have g := w.2.2.2.2.2.2.2
  obtain ⟨C,m,sat⟩ := ge_saturate p
  have both := pmv_of (sc_join m (rb_shift_back q))
  have ee : Chain C (fun x y => H y x) e e := ⟨b,sat _ _ _ ea ab,eb⟩
  constructor
  · intro x y u v xu yv xy
    obtain ⟨t,tu⟩ := q.1.2.1 u
    have xt := rw_motion_fixed w.1 (dc_axes g) (dc_outside w) both ee
      (show Chain C (fun x y => H y x) x t from ⟨u,sat _ _ _ xu (fun _ => Iff.rfl),tu⟩)
    exact rw_pair_congr q tu yv (fun k => (xt k).symm.trans (xy k))
  intro x y z xz yz
  exact rw_motion_other w.1 (dc_axes g) (dc_outside w) both ee
    (show Chain B (fun x y => J y x) x y from ⟨z,xz,yz⟩)

/-- One chosen path at each destination forces the cyclic reading
    for every pair, even when distinct names give the same row. -/
theorem dc_cyclic (w : dc_raw Q e o f M D P) : phl_read Q e P := by
  intro A B p
  obtain ⟨a,ea⟩ := p.1.1 e
  have upgrade := dc_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩
  obtain ⟨⟨T,_,_,pt,_⟩,grid⟩ := w.2.2.2.2.2.2.2
  obtain ⟨H,J,i,m,ei,ia,b,c,d,z,be,bc,cz,da,dz⟩ :=
    (grid a (p.1.aligned ea)).resolve_left (dc_excluded w p ea)
  have fwd := upgrade _ _ pt
  have eq := dc_faithful w (upgrade _ _ (pmv_join m m)) p ⟨i,ei,ia⟩ ea (fun _ => Iff.rfl)
  obtain ⟨b',be'⟩ := p.2.1.2.1 e
  obtain ⟨d',da'⟩ := p.2.1.2.1 a
  obtain ⟨c',bc'⟩ := fwd.1.1 b'
  obtain ⟨u,cu⟩ := p.1.1 c'
  obtain ⟨v,dv⟩ := fwd.1.1 d'
  have zu := eq.1 _ _ _ _ cz cu (rw_pair_congr fwd bc bc' (eq.2 _ _ _ be be'))
  have zv := rw_pair_congr fwd dz dv (eq.2 _ _ _ da da')
  exact ⟨u,v,⟨c',⟨b',be',bc'⟩,cu⟩,⟨a,ea,d',da',dv⟩,fun k => (zu k).symm.trans (zv k)⟩

theorem dc_raw_exact (w : dc_raw Q e o f M D P) (p : pmv_pair Q H J) : sc_pair Q H J :=
  dc_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩ _ _ p

theorem dc_raw_phase (w : dc_raw Q e o f M D P) : ∃ T, sc_pair Q P T := by
  obtain ⟨T,_,_,p,_⟩ := w.2.2.2.2.2.2.2.1
  exact ⟨T,dc_raw_exact w p⟩

/-- The cyclic reading at the mark extends to all rows. A path first
    through A, then backwards through B, then through P agrees with
    the path first backwards through B, then through P and A. -/
theorem dc_cross (w : dc_raw Q e o f M D P) (h : sc_pair Q A B)
    (xa : A x a) (ba : B b a) (bu : P b u) (cx : B c x) (cd : P c d) (dv : A d v) :
    SameRow Q u v := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  have r := sc_join (rb_shift_back (sc_swap w.1 h)) p
  obtain ⟨i,j,ei,ej,ij⟩ := dc_cyclic w A B h
  exact (dc_faithful w (sc_join h r) (sc_join r h) ej ei (am_rev ij)).1 x x u v
    ⟨a,xa,b,ba,bu⟩ ⟨d,⟨c,cx,cd⟩,dv⟩ am_refl

/-- Apply the same cyclic reading twice. Only the first motion is
    squared, while the reversed partner is used once. -/
theorem dc_outer (w : dc_raw Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (ba : B b a) (bu : P b u)
    (cx : B c x) (cd : P c d) (dv : Chain A A d v) : SameRow Q u v := by
  obtain ⟨y,xy,ya⟩ := xa
  obtain ⟨z,dz,zv⟩ := dv
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨t,ty⟩ := h.2.1.2.1 y
  obtain ⟨i,ti⟩ := p.1.1 t
  obtain ⟨j,ij⟩ := h.1.1 i
  have iz := dc_cross w h xy ty ti cx cd dz
  exact am_trans (dc_cross w h ya ba bu ty ti ij) (rw_pair_congr h ij zv iz)

/-- Compare with the cyclic reading of the square and cancel P and
    the reversed partner. The square commutes with the reversed partner. -/
theorem dc_middle (w : dc_raw Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (ba : B b a) (cx : B c x) (cd : Chain A A c d) :
    SameRow Q b d := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨i,ib⟩ := h.2.1.2.1 b
  obtain ⟨u,iu⟩ := p.1.1 i
  obtain ⟨j,jc⟩ := h.2.1.2.1 c
  obtain ⟨k,jk⟩ := p.1.1 j
  obtain ⟨v,kv⟩ := (sc_join h h).1.1 k
  obtain ⟨l,ld⟩ := h.2.1.2.1 d
  obtain ⟨r,lr⟩ := p.1.1 l
  have uv := dc_cross w (sc_join h h) xa ⟨b,ib,ba⟩ iu ⟨c,jc,cx⟩ jk kv
  have rv := dc_outer w h cd ld lr jc jk kv
  exact (ge_rows (sc_swap w.1 h) ib ld).mp
    ((ge_rows p iu lr).mpr (am_trans uv (am_rev rv)))

/-- The distinguished phase commutes with every square. -/
theorem dc_square (w : dc_raw Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (au : P a u) (xb : P x b) (bv : Chain A A b v) :
    SameRow Q u v := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨y,xy⟩ := h.2.1.1 x
  obtain ⟨c,yc⟩ := (sc_join h h).1.1 y
  obtain ⟨d,dc⟩ := h.2.1.2.1 c
  obtain ⟨t,dt⟩ := p.1.1 d
  have da := dc_middle w h yc dc xy xa
  exact am_trans (rw_pair_congr p au dt (am_rev da)) (dc_outer w h yc dc dt xy xb bv)

/-- The local square witnesses cover every motion up to agreement
    of all its values as rows. -/
theorem dc_raw_root (w : dc_raw Q e o f M D P) (h : sc_pair Q H J) :
    ∃ A B, sc_pair Q A B ∧
      ∀ x y z, H x y → Chain A A x z → SameRow Q y z := by
  obtain ⟨a,ea⟩ := h.1.1 e
  obtain ⟨A,B,i,p,ei,ia,_⟩ :=
    (w.2.2.2.2.2.2.2.2 a (h.1.aligned ea)).resolve_left (dc_excluded w h ea)
  have q := dc_raw_exact w p
  have r := dc_faithful w h (sc_join q q) ea ⟨i,ei,ia⟩ am_refl
  exact ⟨A,B,q,fun x y z xy xz => r.1 x x y z xy xz am_refl⟩

theorem dc_central (w : dc_raw Q e o f M D P) (h : sc_pair Q H J)
    (xa : H x a) (au : P a u) (xb : P x b) (bv : H b v) : SameRow Q u v := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨A,B,q,r⟩ := dc_raw_root w h
  obtain ⟨i,xi⟩ := (sc_join q q).1.1 x
  obtain ⟨j,ij⟩ := p.1.1 i
  obtain ⟨k,bk⟩ := (sc_join q q).1.1 b
  exact am_trans (rw_pair_congr p au ij (r x a i xa xi))
    (am_trans (dc_square w q xi ij xb bk) (am_rev (r b v k bv bk)))

/-- Every motion commutes up to rows with its reversed partner. -/
theorem dc_normal (w : dc_raw Q e o f M D P) (h : sc_pair Q H J)
    (xa : H x a) (ua : J u a) (bx : J b x) (bv : H b v) : SameRow Q u v := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨i,ui⟩ := p.1.1 u
  obtain ⟨j,bj⟩ := p.1.1 b
  obtain ⟨k,jk⟩ := h.1.1 j
  obtain ⟨l,vl⟩ := p.1.1 v
  have ik := dc_cross w h xa ua ui bx bj jk
  have lk := dc_central w h bv vl bj jk
  exact (ge_rows p ui vl).mpr (am_trans ik (am_rev lk))

/-- Incoming contact and its two-step motion, before choosing a unit. -/
theorem dc_incoming (w : dc_raw Q e o f M D P) :
    ∃ H J i k, sc_pair Q H J ∧ H e i ∧ H i k ∧ Q k e := by
  obtain ⟨k,ko⟩ := w.2.1.2.1 o
  have zero := dc_origin w
  obtain ⟨ke,h⟩ := (w.2.2.2.2.2.2.1 k o ko).resolve_left (fun ⟨t,_,ot⟩ => zero t ot)
  have ak := h.resolve_right (fun ⟨t,_,_,_,ot,_⟩ => zero t ot)
  obtain ⟨H,J,i,p,ei,ik,_⟩ :=
    (w.2.2.2.2.2.2.2.2 k ak).resolve_left (fun r => zero e ((r e).mp ke))
  exact ⟨H,J,i,k,dc_raw_exact w p,ei,ik,ke⟩

theorem dc_other (w : dc_raw Q e o f M D P) (t : sc_pair Q P T) (h : sc_pair Q H J)
    (xa : H x a) (ua : T u a) (bx : T b x) (bv : H b v) : SameRow Q u v := by
  have s := rb_shift_back (sc_swap w.1 h)
  obtain ⟨z,ez⟩ := s.1.1 e
  obtain ⟨r,zr⟩ := t.1.1 z
  obtain ⟨i,ei⟩ := t.1.1 e
  obtain ⟨k,ik⟩ := s.1.1 i
  have eq := dc_central w s ez zr ei ik
  have c := (dc_faithful w (sc_join s t) (sc_join t s) ⟨z,ez,zr⟩ ⟨i,ei,ik⟩ eq).2
  exact am_rev (c v u x ⟨b,bv,bx⟩ ⟨a,ua,xa⟩)
/-- A single enlargement by equal output rows serves every cyclic
    path and every new mark on the same orbit. -/
theorem dc_paths (w : dc_raw Q e o f M D P) (p : sc_pair Q H J) (ei : H e i) :
    ∃ U, (∃ T a b, pmv_pair Q U T ∧ U i a ∧ T b i ∧ ¬ SameRow Q a b) ∧
      ∀ A B a, sc_pair Q A B → A i a → op_path U A B i a := by
  obtain ⟨T,x,y,m,ex,ye,ne⟩ := w.2.2.2.2.2.2.2.1
  have t := dc_raw_exact w m
  obtain ⟨U,q,inc⟩ := ge_saturate t
  obtain ⟨a,ia⟩ := t.1.1 i
  obtain ⟨b,bi⟩ := t.2.1.2.1 i
  obtain ⟨c,xc⟩ := p.1.1 x
  obtain ⟨d,yd⟩ := p.1.1 y
  have ac := dc_central w p ei ia ex xc
  have bd := dc_other w t p ei bi ye yd
  refine ⟨U,⟨T,a,b,pmv_of q,inc _ _ _ ia am_refl,bi,fun row =>
    ne ((ge_rows p xc yd).mpr (am_trans (am_rev ac) (am_trans row bd)))⟩,?_⟩
  intro A B a s ia
  obtain ⟨l,li⟩ := s.2.1.2.1 i
  obtain ⟨r,lr⟩ := t.1.1 l
  obtain ⟨v,rv⟩ := s.1.1 r
  obtain ⟨k,ka⟩ := s.2.1.2.1 a
  obtain ⟨z,kz⟩ := t.1.1 k
  exact ⟨l,r,k,v,li,inc _ _ _ lr am_refl,rv,ka,inc _ _ _ kz (dc_cross w s ia ka kz li lr rv)⟩

/-- A two-step move from e to an axial contact determines its own
    intermediate mark. The companion moves the contact twice back
    to the original row. Commutation with the reversed companion
    then forces the period at the intermediate mark. -/
theorem dc_period (w : dc_raw Q e o f M D P)
    (p : sc_pair Q H J) (ei : H e i) (ik : H i k) (ke : Q k e)
    (t : sc_pair Q A B) (ia : A i a) (ai : Q a i) (ab : A a b) :
    SameRow Q b i := by
  have grid := w.2.2.2.2.2.2.2
  have q := sc_swap w.1 p
  obtain ⟨z,kz⟩ := q.1.1 k
  obtain ⟨u,zu⟩ := q.1.1 z
  have zi := (q.2.2 kz ei).mp ke
  have uk := (q.2.2 zu ik).mp zi
  have ek := w.1 _ _ ke
  have ri := p.1.aligned ei
  have rk := (p.1.2.2 ik e).mp ri
  have rz := (q.1.2.2 kz e).mp rk
  have ru := (q.1.2.2 zu e).mp rz
  have az := dc_touch grid ((t.1.2.2 ia e).mp ri) rz ai zi
  have ue := dc_touch grid ru (rw_align (.inl rfl)) uk ek
  obtain ⟨v,uv⟩ := p.1.1 u
  obtain ⟨r,rv⟩ := q.1.2.1 v
  obtain ⟨s,zs⟩ := p.1.1 z
  obtain ⟨l,sl⟩ := q.1.1 s
  have rs := dc_normal w p uv rv zu zs
  have vl := (ge_rows q rv sl).mp rs
  have vi := (ge_rows p uv ei).mp ue
  obtain ⟨x,xa⟩ := p.1.2.1 a
  obtain ⟨y,yz⟩ := p.1.2.1 z
  have same := (dc_faithful w (sc_join p t) (sc_join p (sc_join p q))
    ⟨i,ei,ia⟩ ⟨i,ei,k,ik,kz⟩ az).1
  have bl := same x y b l ⟨a,xa,ab⟩ ⟨z,yz,s,zs,sl⟩ ((ge_rows p xa yz).mpr az)
  exact fun d => (bl d).trans ((vl d).symm.trans (vi d))

/- 4. A transverse symmetry from local turns -/

theorem il_active (w : il_raw Q e o f M P) (ea : Aligned Q e a)
    (na : ¬ Origin Q a) : ∃ H J, sc_pair Q H J ∧ H e a := by
  apply (il_raw_axis w ea).resolve_left
  intro ao
  exact na fun k ak => il_origin w k ((ao k).mp ak)

theorem il_contact (w : il_raw Q e o f M P) :
    ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
  intro x xe
  obtain ⟨a,V,v,xa,ea⟩ := il_raw_local w x xe
  exact ⟨a,V,v,xa,il_active w ea (fun za => (v.origin xa).mpr za e xe)⟩

/-- A contact at the reference turns its entire live direction onto the
    axis. Pull a paired motion back along that turn to reverse silence. -/
theorem il_reverse (w : il_raw Q e o f M P) (ny : ¬ Origin Q y)
    (ey : sx_quiet Q e y) : sx_quiet Q y e := by
  intro t rt et
  obtain ⟨a,V,v,ta,_,_,p,ea⟩ := il_contact w t (w.1 _ _ et)
  obtain ⟨b,yb⟩ := v.left y
  have ba := (ir_aligned v yb ta).mp (rw_align rt)
  have eb := total_aligned_flip ((p.1.2.2 ea b).mpr ba)
  obtain ⟨_,_,r,eb'⟩ := il_active w eb (fun zb => ny ((v.origin yb).mpr zb))
  have h := ir_pair v.flip (sc_join (rb_shift_back r) p)
  exact oc_quiet w.1 h (x:=y) (y:=t) ⟨b,a,yb,ta,e,eb',ea⟩ ey e (.inl rfl) (w.1 _ _ et)

/-- The shift predecessor of f cannot miss the transverse direction.
    Otherwise the shift sends that silence to the two axes together,
    which characterizes the blank row. -/
theorem il_predecessor (w : il_raw Q e o f M P) (xf : M x f) : ¬ sx_quiet Q f x := by
  have z := il_origin w
  have q := w.2.2.2.1
  have nf := w.2.2.2.2.1
  intro fx
  have same : Same Q f x o := fun t r =>
    ⟨fun h => (fx t r h).elim,fun h => (z t h).elim⟩
  have fe := w.2.1.2.2 nf xf w.2.2.1 same
  have ff : sx_quiet Q f f := fun t r h => il_reverse w nf q t r ((fe t r).mp h)
  have fo := il_joint w f o q ff (fun t _ => z t) (fun t _ => z t)
  exact nf fun t h => z t ((fo t).mp h)

/-- First move the predecessor of f onto the axis. The image of f must
    meet an axial probe, so a second local turn brings f onto the axis. -/
theorem il_rotate (w : il_raw Q e o f M P) :
    ∃ b D, Bridge Q Q D ∧ D f b ∧ Aligned Q e b := by
  obtain ⟨x,xf⟩ := w.2.1.2.1 f
  have xe := ((pmx_contact w.1 (il_step w) w.2.2.2.1).2 _ _ xf).mpr w.2.2.2.1
  obtain ⟨a,V,v,xa,_,_,p,ea⟩ := il_contact w x xe
  obtain ⟨y,fy⟩ := v.left f
  have ny : ¬ Origin Q y := fun zy => w.2.2.2.2.1 ((v.origin fy).mpr zy)
  have hit : ¬ sx_quiet Q e y := by
    intro ey
    have ya := oc_quiet w.1 p ea (il_reverse w ny ey)
    exact il_predecessor w xf (rr_quiet v.flip fy xa ya)
  obtain ⟨t,rt,yt⟩ := (pmx_decide w.1 (il_step w) w.2.2.2.1 y).resolve_right hit
  obtain ⟨_,_,r,et⟩ := il_active w (rw_align rt) (fun zt => zt y (w.1 _ _ yt))
  obtain ⟨b,U,u,yb,eb⟩ := lc_touch w.1 (il_contact w) r et yt
  exact ⟨b,_,rr_compose v u,⟨y,fy,yb⟩,eb⟩

/-- Pull the reference back along the constructed turn. This can change
    the name and scale of the transverse point, preserving its line. -/
theorem il_turn (w : il_raw Q e o f M P) : ∃ j D, dc_raw Q e o j M D P := by
  obtain ⟨b,D,d,fb,eb⟩ := il_rotate w
  obtain ⟨j,je⟩ := d.right e
  obtain ⟨H,J,p,eb'⟩ := il_active w eb (fun zb => w.2.2.2.2.1 ((d.origin fb).mpr zb))
  have r := ir_pair d.flip (rb_shift_back p)
  have fj : ir_push (fun x y => D y x) (fun x y => H y x) f j := ⟨b,e,fb,je,eb'⟩
  obtain ⟨sym,m,oe,q,_,s,g⟩ := w
  refine ⟨j,D,sym,m,oe,oc_quiet sym r fj q,d,je,?_,g⟩
  intro x u xu
  rcases s x u xu with hit|⟨xe,ax|⟨t,a,V,rt,ut,v,xa,ea⟩⟩
  · exact .inl hit
  · exact .inr ⟨xe,.inl ax⟩
  obtain ⟨k,rk,uk⟩ := rw_hit sym (rw_line.mpr (un_along r.1 fj (rw_align rt))) ut
  exact .inr ⟨xe,.inr ⟨k,a,V,rk,uk,v,xa,ea⟩⟩

/- 5. The unit and the transverse axis before coordinates -/

/-- The root of the motion from the new mark to a target row
    gives both steps there. Closing under row agreement makes the
    destination and the return endpoint literal names. -/
theorem dc_grid_at (w : dc_raw Q e o f M D P) (p : sc_pair Q H J)
    (ei : H e i) (ik : H i k) (ke : Q k e) :
    ∃ U, dc_closed Q i o U := by
  obtain ⟨U,phase,path⟩ := dc_paths w p ei
  refine ⟨U,phase,?_⟩
  intro a ai
  have ae := total_aligned_flip ((p.1.2.2 ei a).mpr (total_aligned_flip ai))
  rcases dc_raw_axis w ae with ao|⟨A,B,m,ea⟩
  · exact .inl ao
  obtain ⟨G,T,g,square⟩ := dc_raw_root w (sc_join (rb_shift_back p) m)
  obtain ⟨t,it⟩ := g.1.1 i
  obtain ⟨b,tb⟩ := g.1.1 t
  have ba := am_rev (square i a b ⟨e,ei,ea⟩ ⟨t,it,tb⟩)
  obtain ⟨R,r,inc⟩ := am_full g
  have ri := inc _ _ _ _ it am_refl am_refl
  have ra := inc _ _ _ _ tb am_refl ba
  refine .inr ⟨R,T,t,pmv_of r,ri,ra,?_,path _ _ _ (sc_join r r) ⟨t,ri,ra⟩⟩
  intro contact
  obtain ⟨y,by'⟩ := g.1.1 b
  obtain ⟨z,yz⟩ := g.1.1 y
  have zi := dc_period w p ei ik ke (sc_join g g) ⟨t,it,tb⟩ ((ba i).mpr contact) ⟨y,by',yz⟩
  exact ⟨y,inc _ _ _ _ by' ba am_refl,inc _ _ _ _ yz am_refl zi⟩

/-- An independent motion on the transverse line suffices to transport
    the second contact in the shift test. -/
theorem dc_shift_step (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J)
    (ei : H e i) (m : LineMotion Q A) (fj : A f j) (s : rw_step Q e f M) :
    rw_step Q i j (un_shift H J M) := by
  rintro x u ⟨a,b,ax,ab,bu⟩
  rcases s _ _ ab with ⟨t,r,bt⟩|⟨ae,w⟩
  · exact .inl (un_hit sym p ei bu r bt)
  refine .inr ⟨((sc_swap sym p).2.2 ax ei).mp ae,?_⟩
  rcases w with ea|⟨t,d,V,r,bt,g,ad,ed⟩
  · exact .inl (un_along p.1 ei ((p.2.1.2.2 ax e).mp ea))
  obtain ⟨v,tv⟩ := p.2.1.1 t
  have jv := un_along m fj ((p.2.1.2.2 tv f).mp (rw_align r))
  obtain ⟨l,rl,ul⟩ := rw_hit sym (rw_line.mpr jv) ((p.2.2 bu tv).mp bt)
  obtain ⟨c,xc⟩ := g.left x
  have dc : ir_push V J d c := ⟨a,x,ad,xc,ax⟩
  have ec := ((ir_pair g (sc_swap sym p)).1.2.2 dc e).mp ed
  exact .inr ⟨l,c,V,rl,ul,g,xc,un_along p.1 ei ec⟩

/-- The partner can use every name of the blank row. -/
theorem dc_move_shift (w : dc_raw Q e o f M D P)
    (p : sc_pair Q H J) (ei : H e i) (l : LineMotion Q A) (fj : A f j) :
    ∃ N, pmx_map Q N ∧ N o i ∧ rw_step Q i j N := by
  have q := sc_swap w.1 p
  obtain ⟨T,r,s⟩ := ge_saturate q
  obtain ⟨a,oa⟩ := q.1.1 o
  have z := dc_origin w
  have za := (sc_origin q oa).mp z
  have ao : SameRow Q a o :=
    fun t => ⟨fun h => (za t h).elim,fun h => (z t h).elim⟩
  have m := sc_swap w.1 r
  exact ⟨un_shift H T M,un_shift_map w.1 m w.2.1,
    ⟨o,e,s _ _ _ oa ao,w.2.2.1,ei⟩,dc_shift_step w.1 m ei l fj w.2.2.2.2.2.2.1⟩

/-- Keep the turn. Pull the new unit back through it to obtain the
    transverse mark. The conjugate motion reaches that mark directly. -/
theorem dc_normalize (w : dc_raw Q e o f M D P) :
    ∃ i j N U, dc_marked Q i o j N D U := by
  obtain ⟨H,J,i,k,p,ei,ik,ke⟩ := dc_incoming w
  have d := w.2.2.2.2.1
  obtain ⟨j,ji⟩ := d.right i
  have a := ir_pair d.flip p
  have fj : ir_push (fun x y => D y x) H f j := ⟨e,i,w.2.2.2.2.2.1,ji,ei⟩
  obtain ⟨N,m,oi,step⟩ := dc_move_shift w p ei a.1 fj
  obtain ⟨U,g⟩ := dc_grid_at w p ei ik ke
  refine ⟨i,j,N,U,w.1,m,oi,?_,d,ji,step,g⟩
  have quiet := oc_quiet w.1 a fj w.2.2.2.1
  intro t rt jt
  have te := (p.1.2.2 ei t).mpr (total_aligned_flip (rw_align rt))
  obtain ⟨b,rb,row⟩ := total_aligned_flip te
  exact quiet b rb ((rw_column w.1 row).mpr jt)

/- 6. Deriving the operations before a compatible turn is known -/

/-- The period clause is only used in the contact calculation. -/
theorem dc_erase (g : dc_closed Q e o P) : dc_grid Q e o P := by
  refine ⟨g.1,?_⟩
  intro a al
  rcases g.2 a al with r|⟨H,J,i,p,ei,ia,_,path⟩
  · exact .inl r
  exact .inr ⟨H,J,i,p,ei,ia,path⟩

theorem dc_forget (w : dc_marked Q e o f M D P) : dc_raw Q e o f M D P := by
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
  exact ⟨sym,m,oe,q,d,fe,s,dc_erase g⟩

theorem dc_ra_step (w : dc_marked Q e o f M D P) : pmx_step Q e o M :=
  dc_step (dc_forget w)

theorem dc_ra_axis (w : dc_marked Q e o f M D P) (ax : Aligned Q e a) :
    SameRow Q a o ∨ ∃ H J, sc_pair Q H J ∧ H e a :=
  dc_raw_axis (dc_forget w) ax

theorem dc_ra_origin (w : dc_marked Q e o f M D P) : Origin Q o :=
  dc_origin (dc_forget w)

theorem dc_ra_joint (w : dc_marked Q e o f M D P) :
    ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y :=
  il_joint (dc_live (dc_forget w))

/- Scalar action on the reference line -/
theorem dc_am_exact (w : dc_marked Q e o f M D P) (p : pmv_pair Q H J) : sc_pair Q H J :=
  dc_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,dc_forget w⟩ _ _ p

theorem dc_am_one_live (w : dc_marked Q e o f M D P) : ¬ SameRow Q e o :=
  dc_excluded (dc_forget w) (sc_refl Q) rfl

theorem dc_am_both (w : dc_marked Q e o f M D P)
    (p : sc_pair Q A B) (q : sc_pair Q H J) (ea : A e a) (eb : H e b)
    (ab : SameRow Q a b) :
    (∀ x y u v, A x u → H y v → (SameRow Q x y ↔ SameRow Q u v)) ∧
    (∀ x y u v, B x u → J y v → (SameRow Q x y ↔ SameRow Q u v)) := by
  have r := dc_faithful (dc_forget w) p q ea eb ab
  constructor
  · intro x y u v xu yv
    refine ⟨r.1 _ _ _ _ xu yv,?_⟩
    intro h
    obtain ⟨t,yt⟩ := p.1.1 y
    exact (ge_rows p xu yt).mpr (am_trans h (am_rev (r.1 _ _ _ _ yt yv am_refl)))
  intro x y u v xu yv
  obtain ⟨t,tv⟩ := p.2.1.2.1 v
  have ty := r.2 _ _ _ tv yv
  exact ⟨fun xy => (ge_rows (sc_swap w.1 p) xu tv).mp (am_trans xy (am_rev ty)),
    fun uv => am_trans ((ge_rows (sc_swap w.1 p) xu tv).mpr uv) ty⟩

theorem dc_am_congr (w : dc_marked Q e o f M D P) (m : am_mul Q e o a x u)
    (n : am_mul Q e o b y v) (ab : SameRow Q a b) (xy : SameRow Q x y) :
    SameRow Q u v := by
  rcases m with ⟨ao,uo⟩|⟨A,B,p,ea,xu⟩ <;> rcases n with ⟨bo,vo⟩|⟨H,J,q,eb,yv⟩
  · exact am_trans uo (am_rev vo)
  · exact (dc_excluded (dc_forget w) (dc_am_exact w q) eb (am_trans (am_rev ab) ao)).elim
  · exact (dc_excluded (dc_forget w) (dc_am_exact w p) ea (am_trans ab bo)).elim
  exact (dc_faithful (dc_forget w) (dc_am_exact w p) (dc_am_exact w q) ea eb ab).1 _ _ _ _ xu yv xy

theorem dc_am_move (w : dc_marked Q e o f M D P) (m : am_mul Q e o a x u)
    (ab : SameRow Q a b) (xy : SameRow Q x y) (uv : SameRow Q u v) :
    am_mul Q e o b y v := by
  rcases m with ⟨ao,uo⟩|⟨A,B,p,ea,xu⟩
  · exact .inl ⟨am_trans (am_rev ab) ao,am_trans (am_rev uv) uo⟩
  obtain ⟨H,h,s⟩ := am_full (dc_am_exact w p)
  exact am_of h (s _ _ _ _ ea am_refl ab) (s _ _ _ _ xu xy uv)

theorem dc_am_one_right (w : dc_marked Q e o f M D P) (ax : Aligned Q e a) :
    am_mul Q e o a e a := by
  rcases dc_ra_axis w ax with z|⟨H,J,p,ea⟩
  · exact .inl ⟨z,z⟩
  exact am_of p ea ea

theorem dc_am_total (w : dc_marked Q e o f M D P) (ra : Aligned Q e a) (x : X) :
    ∃ u, am_mul Q e o a x u ∧ ∀ v, am_mul Q e o a x v → SameRow Q v u := by
  suffices ∃ u, am_mul Q e o a x u by
    obtain ⟨u,m⟩ := this
    exact ⟨u,m,fun _ n => dc_am_congr w n m am_refl am_refl⟩
  rcases dc_ra_axis w ra with z|⟨H,J,p,ea⟩
  · exact ⟨o,.inl ⟨z,am_refl⟩⟩
  obtain ⟨u,xu⟩ := p.1.1 x
  exact ⟨u,am_of p ea xu⟩

theorem dc_am_null (w : dc_marked Q e o f M D P) : Aligned Q e o :=
  rw_align (zero_axis (dc_ra_origin w))

theorem dc_am_is_zero (w : dc_marked Q e o f M D P) : Origin Q x ↔ SameRow Q x o :=
  ⟨fun h t => ⟨fun f => (h t f).elim,fun f => (dc_ra_origin w t f).elim⟩,
   fun r t f => dc_ra_origin w t ((r t).mp f)⟩

theorem dc_am_fixed_zero (w : dc_marked Q e o f M D P)
    (p : sc_pair Q H J) (xy : H x y) : SameRow Q x o ↔ SameRow Q y o :=
  (dc_am_is_zero w).symm.trans ((sc_origin p xy).trans (dc_am_is_zero w))

theorem dc_am_closed (w : dc_marked Q e o f M D P) (m : am_mul Q e o a x y)
    (r : Aligned Q e x) : Aligned Q e y := by
  rcases m with ⟨_,yo⟩|⟨_,_,p,_,xy⟩
  · exact am_along (dc_am_null w) (am_rev yo)
  exact (p.1.2.2 xy e).mp r

theorem dc_am_zero (w : dc_marked Q e o f M D P) (m : am_mul Q e o a x y) :
    SameRow Q y o ↔ SameRow Q a o ∨ SameRow Q x o := by
  rcases m with ⟨ao,yo⟩|⟨H,J,p,ea,xy⟩
  · exact ⟨fun _ => .inl ao,fun _ => yo⟩
  have h := dc_am_exact w p
  have z := dc_am_fixed_zero w h xy
  exact ⟨fun k => .inr (z.mpr k),fun k => z.mp (k.resolve_left (dc_excluded (dc_forget w) h ea))⟩

theorem dc_am_zero_right (w : dc_marked Q e o f M D P) (ax : Aligned Q e a) :
    am_mul Q e o a o o := by
  obtain ⟨u,m,_⟩ := dc_am_total w ax o
  exact dc_am_move w m am_refl am_refl ((dc_am_zero w m).mpr (.inr am_refl))

theorem dc_am_compose (w : dc_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y) (ay : am_mul Q e o a y z) :
    am_mul Q e o c x z := by
  rcases ay with ⟨ao,zo⟩|⟨H,J,p,ea,yz⟩
  · exact .inl ⟨(dc_am_zero w ab).mpr (.inl ao),zo⟩
  have h := dc_am_exact w p
  rcases bx with ⟨bo,yo⟩|⟨A,B,q,eb,xy⟩
  · exact .inl ⟨(dc_am_zero w ab).mpr (.inr bo),(dc_am_fixed_zero w h yz).mp yo⟩
  obtain ⟨t,bt⟩ := h.1.1 b
  have tc := dc_am_congr w (am_of h ea bt) ab am_refl am_refl
  have comp : am_mul Q e o t x z :=
    am_of (sc_join (dc_am_exact w q) h) ⟨b,eb,bt⟩ ⟨y,xy,yz⟩
  exact dc_am_move w comp tc am_refl am_refl

theorem dc_am_cancel (w : dc_marked Q e o f M D P) (na : ¬ SameRow Q a o)
    (m : am_mul Q e o a x u) (n : am_mul Q e o a y v) :
    SameRow Q x y ↔ SameRow Q u v := by
  obtain ⟨_,_,p,ea,xu⟩ := m.resolve_left (fun h => na h.1)
  obtain ⟨_,_,q,eb,yv⟩ := n.resolve_left (fun h => na h.1)
  exact (dc_am_both w (dc_am_exact w p) (dc_am_exact w q) ea eb am_refl).1 _ _ _ _ xu yv

theorem dc_am_reverse (w : dc_marked Q e o f M D P) (m : am_mul Q e o a b e) :
    am_mul Q e o b a e := by
  obtain ⟨H,J,p,ea,be⟩ := m.resolve_left (fun h => dc_am_one_live w h.2)
  exact am_of (rb_shift_back (dc_am_exact w p)) be ea

theorem dc_am_inverse_iff (w : dc_marked Q e o f M D P) :
    ls_inverse Q e a b ↔ am_mul Q e o a b e :=
  ⟨Or.inr,fun h => h.resolve_left (fun z => dc_am_one_live w z.2)⟩

theorem dc_am_inverse (w : dc_marked Q e o f M D P)
    (ax : Aligned Q e a) (na : ¬ SameRow Q a o) :
    ∃ b, Aligned Q e b ∧ ¬ SameRow Q b o ∧ ls_inverse Q e a b ∧
      am_mul Q e o a b e ∧ am_mul Q e o b a e ∧
      (∀ z, am_mul Q e o a z e → SameRow Q z b) ∧
      ∀ z, am_mul Q e o z a e → SameRow Q z b := by
  obtain ⟨H,J,p,ea⟩ := (dc_ra_axis w ax).resolve_left na
  obtain ⟨b,be⟩ := p.1.2.1 e
  have r := rb_shift_back p
  have inv : am_mul Q e o a b e := am_of p ea be
  exact ⟨b,r.1.aligned be,dc_excluded (dc_forget w) r be,(dc_am_inverse_iff w).mpr inv,
    inv,dc_am_reverse w inv,fun _ h => (dc_am_cancel w na h inv).mpr am_refl,
    fun _ h => (dc_am_cancel w na (dc_am_reverse w h) inv).mpr am_refl⟩

/- Adjoints of scalar motions -/
theorem dc_am_star_rev (w : dc_marked Q e o f M D P) (s : am_star Q e o a b) :
    am_star Q e o b a := by
  rcases s with ⟨ao,bo⟩|⟨H,J,p,ea,be⟩
  · exact .inl ⟨bo,ao⟩
  exact .inr ⟨_,_,pmv_of (rb_shift_back (sc_swap w.1 (dc_am_exact w p))),be,ea⟩

theorem dc_am_star_axis (w : dc_marked Q e o f M D P) (s : am_star Q e o a b) :
    Aligned Q e a := by
  rcases s with ⟨ao,_⟩|⟨_,_,p,ea,_⟩
  · exact am_along (dc_am_null w) (am_rev ao)
  exact p.1.aligned ea

theorem dc_am_star_congr (w : dc_marked Q e o f M D P) (s : am_star Q e o a x)
    (t : am_star Q e o b y) (ab : SameRow Q a b) : SameRow Q x y := by
  rcases s with ⟨ao,xo⟩|⟨A,B,p,ea,xe⟩ <;> rcases t with ⟨bo,yo⟩|⟨H,J,q,eb,ye⟩
  · exact am_trans xo (am_rev yo)
  · exact (dc_excluded (dc_forget w) (dc_am_exact w q) eb (am_trans (am_rev ab) ao)).elim
  · exact (dc_excluded (dc_forget w) (dc_am_exact w p) ea (am_trans ab bo)).elim
  exact (dc_faithful (dc_forget w) (dc_am_exact w p) (dc_am_exact w q) ea eb ab).2 _ _ _ xe ye

theorem dc_am_star_total (w : dc_marked Q e o f M D P) (ax : Aligned Q e a) :
    ∃ b, Aligned Q e b ∧ am_star Q e o a b ∧ am_star Q e o b a ∧
      ∀ c, am_star Q e o a c → SameRow Q c b := by
  suffices ∃ b, am_star Q e o a b by
    obtain ⟨b,s⟩ := this
    have r := dc_am_star_rev w s
    exact ⟨b,dc_am_star_axis w r,s,r,fun _ h => dc_am_star_congr w h s am_refl⟩
  rcases dc_ra_axis w ax with ao|⟨H,J,p,ea⟩
  · exact ⟨o,.inl ⟨ao,am_refl⟩⟩
  obtain ⟨b,be⟩ := p.2.1.2.1 e
  exact ⟨b,.inr ⟨H,J,pmv_of p,ea,be⟩⟩

theorem dc_am_star_move (w : dc_marked Q e o f M D P) (s : am_star Q e o a b)
    (ax : SameRow Q a x) (by' : SameRow Q b y) : am_star Q e o x y := by
  rcases s with ⟨ao,bo⟩|⟨A,B,p,ea,be⟩
  · exact .inl ⟨am_trans (am_rev ax) ao,am_trans (am_rev by') bo⟩
  obtain ⟨H,h,u⟩ := am_full (dc_am_exact w p)
  obtain ⟨J,j,v⟩ := am_full (sc_swap w.1 h)
  exact .inr ⟨H,J,pmv_of (sc_swap w.1 j),u _ _ _ _ ea am_refl ax,v _ _ _ _ be by' am_refl⟩

theorem dc_am_adjoint (w : dc_marked Q e o f M D P) (s : am_star Q e o a b)
    (ax : am_mul Q e o a x u) (by' : am_mul Q e o b y v) : Q u y ↔ Q x v := by
  rcases s with ⟨ao,bo⟩|⟨A,B,p,ea,be⟩
  · have zu := (dc_am_is_zero w).mpr ((dc_am_zero w ax).mpr (.inl ao))
    have zv := (dc_am_is_zero w).mpr ((dc_am_zero w by').mpr (.inl bo))
    exact ⟨fun h => (zu _ h).elim,fun h => (zv _ (w.1 _ _ h)).elim⟩
  have h := dc_am_exact w p
  obtain ⟨r,xr⟩ := h.1.1 x
  obtain ⟨t,ty⟩ := h.2.1.2.1 y
  have ur := dc_am_congr w ax (am_of h ea xr) am_refl am_refl
  have vt := dc_am_congr w by' (am_of (rb_shift_back (sc_swap w.1 h)) be ty) am_refl am_refl
  exact (ur y).trans ((h.2.2 xr ty).symm.trans (rw_column w.1 vt).symm)

theorem dc_am_character (w : dc_marked Q e o f M D P) (ra : Aligned Q e a) :
    am_star Q e o a b ↔ ∀ x u, am_mul Q e o a x u → (Q u e ↔ Q x b) := by
  constructor
  · exact fun s _ _ m => dc_am_adjoint w s m (dc_am_one_right w (dc_am_star_axis w (dc_am_star_rev w s)))
  intro test
  obtain ⟨c,rc,s,_⟩ := dc_am_star_total w ra
  apply dc_am_star_move w s am_refl
  intro x
  obtain ⟨u,m,_⟩ := dc_am_total w ra x
  have cb := (dc_am_adjoint w s m (dc_am_one_right w rc)).symm.trans (test x u m)
  exact ⟨fun h => w.1 _ _ (cb.mp (w.1 _ _ h)),fun h => w.1 _ _ (cb.mpr (w.1 _ _ h))⟩

theorem dc_am_anti (w : dc_marked Q e o f M D P) (sa : am_star Q e o a u)
    (sb : am_star Q e o b v) (ab : am_mul Q e o a b c) (vu : am_mul Q e o v u t) :
    am_star Q e o c t := by
  have rb := dc_am_star_axis w sb
  apply (dc_am_character w (dc_am_closed w ab rb)).mpr
  intro x z m
  obtain ⟨y,bx,_⟩ := dc_am_total w rb x
  obtain ⟨r,ay,_⟩ := dc_am_total w (dc_am_star_axis w sa) y
  have zr := dc_am_congr w m (dc_am_compose w ab bx ay) am_refl am_refl
  exact (zr e).trans (((dc_am_character w (dc_am_star_axis w sa)).mp sa y r ay).trans
    (dc_am_adjoint w sb bx vu))

/- Parallel transport and the two axes -/
theorem dc_rs_step (w : dc_marked Q e o f M D P) : pmx_step Q e o M := by
  obtain ⟨_,m,oe,_,_,_,s,_⟩ := w
  exact ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩

theorem dc_rs_active (w : dc_marked Q e o f M D P) (z : Origin Q o) (ax : Aligned Q e a)
    (na : ¬ Origin Q a) : ∃ H J, sc_pair Q H J ∧ H e a := by
  rcases dc_axes (dc_erase w.2.2.2.2.2.2.2) ax with r|⟨H,J,p,ea⟩
  · exact (na (fun k hk => z k ((r k).mpr hk))).elim
  exact ⟨H,J,dc_reflection ⟨o,f,M,D,P,dc_forget w⟩ H J p,ea⟩

theorem dc_rs_back (w : dc_marked Q e o f M D P) (z : Origin Q o) : sx_quiet Q f e := by
  have sym := w.1
  have quiet := w.2.2.2.1
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  intro t rt et
  obtain ⟨a,ta,_,ra⟩ := d.ray fe rt
  obtain ⟨b,eb⟩ := d.left e
  obtain ⟨_,_,m,ea⟩ := dc_rs_active w z (rw_align ra)
    (fun za => za b ((d.edge ta eb).mp (sym _ _ et)))
  have u := ir_pair d.flip m
  have ft : ir_push (fun x y => D y x) _ f t := ⟨e,a,fe,ta,ea⟩
  obtain ⟨v,ve⟩ := u.2.1.2.1 e
  obtain ⟨r,rr,row⟩ := total_aligned_flip (u.2.1.aligned ve)
  exact quiet _ rr (sym _ _ ((row f).mpr (((sc_swap sym u).2.2 ve ft).mpr et)))

theorem dc_rs_line (w : dc_marked Q e o f M D P) (z : Origin Q o) (x : X) :
    sx_quiet Q f x ↔ Aligned Q e x := by
  have step := dc_rs_step w
  have back := dc_rs_back w z
  have act {a : X} (al : Aligned Q e a) (na : ¬ Origin Q a) := dc_rs_active w z al na
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
  have nf : ¬ Origin Q f := fun h => pmx_live sym step ((d.origin fe).mp h)
  have contact := (pmx_contact sym step q).2
  have silent {i j} (ij : M i j) (fi : sx_quiet Q f i) : sx_quiet Q f j := by
    have sm := m.2.2 nf ij oe (fun w rw =>
      ⟨fun u => (fi w rw u).elim,fun u => (z w u).elim⟩)
    exact fun w rw h => back w rw ((sm w rw).mp h)
  have pin {i j} (ij : M i j) (ie : Q i e) (fj : sx_quiet Q f j) :=
    ((s _ _ ij).resolve_left (fun ⟨t,rt,jt⟩ => (contact _ _ ij).mp ie t rt jt)).2.resolve_right
      (fun ⟨t,_,_,rt,jt,_⟩ => fj t rt jt)
  constructor
  · intro fx
    rcases pmx_decide sym step q x with ⟨t,rt,xt⟩|ex
    · obtain ⟨_,_,p,et⟩ := act (rw_align rt) (fun h => h x (sym _ _ xt))
      obtain ⟨b,bx⟩ := p.2.1.2.1 x
      have be := sym _ _ ((p.2.2 et bx).mpr (sym _ _ xt))
      have fb := oc_quiet sym (rb_shift_back (sc_swap sym p)) bx fx
      obtain ⟨v,bv⟩ := m.1 b
      exact (p.2.1.2.2 bx e).mp (pin bv be (silent bv fb))
    obtain ⟨i,ix⟩ := m.2.1 x
    obtain ⟨j,jo⟩ := m.2.1 o
    have ie := (contact _ _ ix).mpr ex
    have je := (contact _ _ jo).mpr (fun t _ => z t)
    have ij := dc_touch (dc_erase g) (pin ix ie fx) (pin jo je (fun t _ => z t)) ie je
    exact ⟨o,zero_axis z,fun t => (pmx_row sym m ix jo ij t).symm⟩
  intro ex
  rcases dc_axes (dc_erase g) ex with r|⟨_,_,p,ex'⟩
  · exact fun t _ h => z t ((r t).mpr h)
  exact oc_quiet sym (rw_motion_reflect sym (dc_axes (dc_erase g))
    (ge_off sym nf q) p) ex' back

theorem dc_rs_turns (w : dc_marked Q e o f M D P) (z : Origin Q o) (x : X) :
    ∃ b V, Bridge Q Q V ∧ V x b ∧ Aligned Q e b := by
  have sym := w.1
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  have ident : Bridge Q Q Eq := ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
    by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  have src (y : X) (ye : Q y e) :
      ∃ a V, Bridge Q Q V ∧ V y a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨u,yu⟩ := w.2.1.1 y
    have silent := ((pmx_contact sym (dc_rs_step w) w.2.2.2.1).2 _ _ yu).mp ye
    rcases ((w.2.2.2.2.2.2.1 _ _ yu).resolve_left
      (fun ⟨t,rt,ut⟩ => silent _ rt ut)).2 with al|⟨_,a,V,_,_,v,ya,ea⟩
    · exact ⟨y,_,ident,rfl,dc_rs_active w z al (fun h => h e ye)⟩
    exact ⟨a,V,v,ya,dc_rs_active w z ea (fun h => (v.origin ya).mpr h e ye)⟩
  obtain ⟨y,xy⟩ := d.left x
  rcases pmx_decide sym (dc_rs_step w) w.2.2.2.1 y with ⟨t,rt,yt⟩|ey
  · obtain ⟨_,_,p,et⟩ := dc_rs_active w z (rw_align rt) (fun h => h y (sym _ _ yt))
    obtain ⟨b,V,v,yb,eb⟩ := lc_touch sym src p et yt
    exact ⟨b,_,rr_compose d v,⟨y,xy,yb⟩,eb⟩
  exact ⟨x,_,ident,rfl,(dc_rs_line w z x).mp (rr_quiet d.flip fe xy ey)⟩

theorem dc_rs_pair (w : dc_marked Q e o f M D P) (z : Origin Q o) (p : sc_pair Q H J) :
    pmx_map Q H := by
  have s := sx_graph w.1 z (pmx_live w.1 (dc_rs_step w))
  exact pmx_of (parallel_under s.reverse (sc_link w.1 s p).parallel)

theorem dc_rs_move (w : dc_marked Q e o f M D P) (z : Origin Q o)
    (x : X) : ∃ H, pmx_map Q H ∧ H o x := by
  obtain ⟨a,V,d,xa,ea⟩ := dc_rs_turns w z x
  rcases dc_axes (dc_erase w.2.2.2.2.2.2.2) ea with r|⟨H,J,p,pa⟩
  · have zx := (d.origin xa).mpr (fun k h => z k ((r k).mpr h))
    exact ⟨_,rs_same Q,fun k => ⟨fun h => (z k h).elim,fun h => (zx k h).elim⟩⟩
  have h := dc_rs_pair w z (dc_reflection ⟨o,f,M,D,P,dc_forget w⟩ H J p)
  obtain ⟨u,ou⟩ := d.left o
  have zu := (d.origin ou).mp z
  have uo : SameRow Q u o := fun k => ⟨fun h => (zu k h).elim,fun h => (z k h).elim⟩
  exact ⟨_,pmx_push d.flip (pmx_join (rs_same Q) (pmx_join w.2.1 h)),u,a,ou,xa,
    o,uo,e,w.2.2.1,pa⟩

theorem dc_rs_aligned (w : dc_marked Q e o f M D P) (z : Origin Q o) (m : pmx_map Q N)
    (oo : N o o) (xy : N x y) : Aligned Q x y := by
  have nf : ¬ Origin Q f := fun h => pmx_live w.1 (dc_rs_step w) ((w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp h)
  obtain ⟨a,V,d,xa,ea⟩ := dc_rs_turns w z x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨k,kf⟩ := d.right f
  have nk : ¬ Origin Q k := fun zh => nf ((d.origin kf).mp zh)
  have kx := rr_quiet d.flip kf xa ((dc_rs_line w z _).mpr ea)
  have ky : sx_quiet Q k y := by
    have se := m.2.2 nk xy oo (fun t rt =>
      ⟨fun u => (kx t rt u).elim,fun u => (z t u).elim⟩)
    exact fun t rt yt => z t ((se t rt).mp yt)
  have eb := (dc_rs_line w z _).mp (rr_quiet d kf yb ky)
  apply (ir_aligned d xa yb).mpr
  rcases dc_axes (dc_erase w.2.2.2.2.2.2.2) ea with r|⟨_,_,p,pa⟩
  · exact total_aligned_flip ⟨o,zero_axis z,r⟩
  exact total_aligned_flip ((p.1.2.2 pa b).mp (total_aligned_flip eb))

theorem dc_rs_spread (w : dc_marked Q e o f M D P) (z : Origin Q o) (m : pmx_map Q N) (oo : N o o)
    (xy : N x y) :
    SameRow Q x y ∨ ∀ a b, N a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨u,r,row⟩ := dc_rs_aligned w z m oo xy
  rcases r with eq|miss
  · subst u
    exact .inl row
  right
  intro a b ab fixed
  right
  rintro ⟨t,ha,xt⟩
  have nt : ¬ Origin Q t := fun h => h x (w.1 _ _ xt)
  have sm := m.2.2 nt ab xy (rb_shift_meet w.1 ha xt)
  exact miss ⟨t,xt,(row t).mpr ((sm t (.inl rfl)).mp ((fixed t).mp ha))⟩

theorem dc_rs_rigid (w : dc_marked Q e o f M D P) (z : Origin Q o) (m : pmx_map Q N) (oo : N o o)
    (ee : N e e) (xy : N x y) : SameRow Q x y := by
  rcases dc_rs_spread w z m oo xy with row|off
  · exact row
  have ex : Aligned Q e x := ⟨x,off _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  rcases dc_axes (dc_erase w.2.2.2.2.2.2.2) ex with r|⟨_,_,p,px⟩
  · exact fun k => (r k).symm.trans (pmx_row w.1 m oo xy r k)
  apply False.elim
  apply dc_outside (dc_forget w)
  intro a
  obtain ⟨b,ab⟩ := m.1 a
  rcases dc_rs_spread w z m oo ab with fixed|sep
  · exact total_aligned_flip ((p.1.2.2 px a).mpr
      ⟨x,off _ _ ab fixed,fun _ => Iff.rfl⟩)
  exact ⟨a,sep _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩

theorem dc_rs_normal (w : dc_marked Q e o f M D P) (z : Origin Q o) (p : pmx_map Q N) :
    ∃ H, pmx_map Q H ∧ ∀ x y, Chain H N x y → SameRow Q x y := by
  obtain ⟨a,ao⟩ := p.2.1 o
  obtain ⟨T,t,oa⟩ := dc_rs_move w z a
  have n := pmx_join t p
  have oo : Chain T N o o := ⟨a,oa,ao⟩
  obtain ⟨b,be⟩ := n.2.1 e
  have eb := total_aligned_flip (dc_rs_aligned w z n oo be)
  rcases dc_axes (dc_erase w.2.2.2.2.2.2.2) eb with r|⟨H,J,h,hb⟩
  · have row := pmx_row w.1 n oo be r
    exact False.elim (pmx_live w.1 (dc_rs_step w) fun v ev => z v ((row v).mpr ev))
  have pair := dc_reflection ⟨o,f,M,D,P,dc_forget w⟩ H J h
  obtain ⟨u,ou⟩ := pair.1.1 o
  have zu := (sc_origin pair ou).mp z
  obtain ⟨G,g,sat⟩ := ge_saturate pair
  have l := dc_rs_pair w z g
  have hold : G o o := sat _ _ _ ou (fun k =>
    ⟨fun h => (zu k h).elim,fun h => (z k h).elim⟩)
  have gb : G e b := sat _ _ _ hb (fun _ => Iff.rfl)
  refine ⟨_,pmx_join l t,?_⟩
  rintro x y ⟨c,⟨i,xi,ic⟩,cy⟩
  exact dc_rs_rigid w z (pmx_join l n) ⟨o,hold,oo⟩ ⟨b,gb,be⟩ ⟨i,xi,c,ic,cy⟩

theorem dc_rs_reflect (w : dc_marked Q e o f M D P) (z : Origin Q o) (p : pmx_map Q N) :
    Generation.Parallel Q N := by
  obtain ⟨H,h,fix⟩ := dc_rs_normal w z p
  refine ⟨p.1,p.2.1,?_⟩
  intro k x y u v nk xu yv
  refine ⟨p.2.2 nk xu yv,?_⟩
  intro same
  obtain ⟨a,ax⟩ := h.2.1 x
  obtain ⟨b,by'⟩ := h.2.1 y
  have au := fix a u ⟨x,ax,xu⟩
  have bv := fix b v ⟨y,by',yv⟩
  exact h.2.2 nk ax by' (fun t rt => (au t).trans ((same t rt).trans (bv t).symm))

theorem dc_rsl_nf (w : dc_marked Q e o f M D P) : ¬ Origin Q f :=
  fun h => pmx_live w.1 (dc_ra_step w) ((w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp h)

theorem dc_rsl_orbit (w : dc_marked Q e o f M D P) (nx : ¬ Origin Q x)
    (ny : ¬ Origin Q y) (al : Aligned Q x y) : ∃ U V, sc_pair Q U V ∧ U x y := by
  obtain ⟨a,_,d,xa,ea⟩ := dc_rs_turns w (dc_ra_origin w) x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨_,_,m,u⟩ := dc_rs_active w (dc_ra_origin w) ea (fun z => nx ((d.origin xa).mpr z))
  have ab := (ir_aligned d xa yb).mp al
  have eb := total_aligned_flip ((m.1.2.2 u b).mpr (total_aligned_flip ab))
  obtain ⟨_,_,n,v⟩ := dc_rs_active w (dc_ra_origin w) eb (fun z => ny ((d.origin yb).mpr z))
  exact ⟨_,_,ir_pair d.flip (sc_join (rb_shift_back m) n),a,b,xa,yb,e,u,v⟩

theorem dc_rsl_reverse (w : dc_marked Q e o f M D P) (ny : ¬ Origin Q y) (h : sx_quiet Q x y) :
    sx_quiet Q y x := by
  intro t rt xt
  obtain ⟨_,_,m,yt⟩ := dc_rsl_orbit w ny (fun z => z x (w.1 _ _ xt)) (rw_align rt)
  obtain ⟨b,bx⟩ := m.2.1.2.1 x
  obtain ⟨a,ra,row⟩ := total_aligned_flip (m.2.1.aligned bx)
  exact h a ra (w.1 _ _ ((row y).mpr (((sc_swap w.1 m).2.2 bx yt).mpr xt)))

theorem dc_rsl_perp (w : dc_marked Q e o f M D P) (x : X) :
    ∃ k, ¬ Origin Q k ∧ sx_quiet Q k x := by
  obtain ⟨a,_,d,xa,ea⟩ := dc_rs_turns w (dc_ra_origin w) x
  obtain ⟨k,kf⟩ := d.right f
  exact ⟨k,fun z => dc_rsl_nf w ((d.origin kf).mp z),
    rr_quiet d.flip kf xa ((dc_rs_line w (dc_ra_origin w) a).mpr ea)⟩

theorem dc_rsl_test (w : dc_marked Q e o f M D P) (nk : ¬ Origin Q k) (x : X) :
    (∃ t, Radial Q k t ∧ Q x t) ∨ sx_quiet Q k x := by
  obtain ⟨a,_,d,ka,ea⟩ := dc_rs_turns w (dc_ra_origin w) k
  obtain ⟨y,xy⟩ := d.left x
  obtain ⟨H,J,p,ha⟩ := dc_rs_active w (dc_ra_origin w) ea (fun z => nk ((d.origin ka).mpr z))
  rcases pmx_decide w.1 (dc_ra_step w) w.2.2.2.1 y with ⟨t,rt,yt⟩|ey
  · have at' := total_aligned_flip ((p.1.2.2 ha t).mp (total_aligned_flip (rw_align rt)))
    obtain ⟨v,tv⟩ := d.right t
    exact .inl (rw_hit w.1 (rw_line.mpr ((ir_aligned d ka tv).mpr at')) ((d.edge xy tv).mpr yt))
  right
  apply rr_quiet d.flip ka xy
  intro t rt yt
  obtain ⟨u,ru,r⟩ := total_aligned_flip ((p.1.2.2 ha t).mpr (total_aligned_flip (rw_align rt)))
  exact ey u ru ((rw_column w.1 r).mpr yt)

theorem dc_rsl_move (w : dc_marked Q e o f M D P) (x : X) :
    ∃ T, Generation.Parallel Q T ∧ T o x := by
  obtain ⟨_,m,ox⟩ := dc_rs_move w (dc_ra_origin w) x
  exact ⟨_,dc_rs_reflect w (dc_ra_origin w) m,ox⟩

theorem dc_rsl_join (w : dc_marked Q e o f M D P) (x y : X) :
    ∃ k, ¬ Origin Q k ∧ Same Q k x y := by
  obtain ⟨_,m,ox⟩ := dc_rsl_move w x
  obtain ⟨z,zy⟩ := m.onto y
  obtain ⟨k,nk,kz⟩ := dc_rsl_perp w z
  exact ⟨k,nk,(m.compare nk ox zy).mp
    (fun c rc => ⟨fun h => (dc_ra_origin w c h).elim,fun h => (kz c rc h).elim⟩)⟩

theorem dc_rsl_reverse_line (w : dc_marked Q e o f M D P) (x : X) :
    sx_quiet Q e x ↔ Aligned Q f x := by
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  obtain ⟨a,ea⟩ := d.left e
  have na : ¬ Origin Q a := fun z => pmx_live w.1 (dc_ra_step w) ((d.origin ea).mpr z)
  have read (y : X) : sx_quiet Q e y ↔ Aligned Q a y := by
    obtain ⟨b,by'⟩ := d.right y
    apply Iff.trans _ ((dc_rs_line w (dc_ra_origin w) b).trans (ir_aligned d ea by'))
    exact ⟨rr_quiet d.flip fe by',rr_quiet d fe by'⟩
  obtain ⟨_,_,p,af⟩ := dc_rsl_orbit w na (dc_rsl_nf w) ((read f).mp w.2.2.2.1)
  apply (read x).trans
  exact ⟨fun h => total_aligned_flip ((p.1.2.2 af x).mp (total_aligned_flip h)),
    fun h => total_aligned_flip ((p.1.2.2 af x).mpr (total_aligned_flip h))⟩

theorem dc_rsl_detect (w : dc_marked Q e o f M D P)
    (hit : ∃ t, Radial Q e t ∧ Q k t) : Detects Q f k := by
  intro a off b ab
  have fa : sx_quiet Q f a := fun t r => off t (.inl r)
  have ka : sx_quiet Q k a := fun t r => off t (.inr r)
  obtain ⟨_,_,p,ea⟩ := dc_rs_active w (dc_ra_origin w) ((dc_rs_line w (dc_ra_origin w) a).mp fa)
    (fun z => z b ab)
  obtain ⟨t,rt,kt⟩ := hit
  have ak := dc_rsl_reverse w (fun z => z b ab) ka
  have sk := rsl_read w.1 (rb_shift_back p) ea (show Same Q a o k from
    fun t r => ⟨fun h => (dc_ra_origin w t h).elim,fun h => (ak t r h).elim⟩)
  exact dc_ra_origin w t ((sk t rt).mpr kt)

theorem dc_rsl_meet (w : dc_marked Q e o f M D P)
    (nk : ¬ Origin Q k) (hit : ∃ t, Radial Q e t ∧ Q k t) (uf : Q u f) (x : X) :
    ∃ b, Q b f ∧ Same Q k x b := by
  have ho := dc_ra_origin w
  obtain ⟨T,q,ou⟩ := dc_rsl_move w u
  obtain ⟨y,yx⟩ := q.onto x
  have finish {a : X} (fa : sx_quiet Q f a) (ya : Same Q k y a) :
      ∃ b, Q b f ∧ Same Q k x b := by
    obtain ⟨b,ab⟩ := q.total a
    have ub := (q.compare (dc_rsl_nf w) ou ab).mp
      (fun t r => ⟨fun h => (ho t h).elim,fun h => (fa t r h).elim⟩)
    exact ⟨b,(ub f (.inl rfl)).mp uf,(q.compare nk yx ab).mp ya⟩
  rcases dc_rsl_test w nk y with ⟨b,rb,yb⟩|quiet
  · obtain ⟨t,rt,kt⟩ := hit
    obtain ⟨_,_,m,kb⟩ := dc_rsl_orbit w nk (fun h => h _ (w.1 _ _ yb)) (rw_align rb)
    obtain ⟨v,tv⟩ := m.2.1.1 t
    have ev := (m.2.1.2.2 tv e).mp (rw_align rt)
    have vb := w.1 _ _ ((m.2.2 kb tv).mp kt)
    exact finish ((dc_rs_line w ho v).mpr ev)
      (rsl_read w.1 (rb_shift_back m) kb (rb_shift_meet w.1 yb vb))
  exact finish (fun t _ => ho t)
    (fun t r => ⟨fun h => (quiet t r h).elim,fun h => (ho t h).elim⟩)

theorem dc_rsl_fixed (w : dc_marked Q e o f M D P)
    (p : Generation.Parallel Q N) (oe : N o e) (xf : Q x f) (xy : N x y)
    (same : SameRow Q x y) : False := by
  obtain ⟨k,nk,kx⟩ := dc_rsl_perp w x
  have low : Same Q k o x := fun t r =>
    ⟨fun h => (dc_ra_origin w t h).elim,fun h => (kx t r h).elim⟩
  have high := (p.compare nk oe xy).mp low
  have ke : sx_quiet Q k e :=
    fun t r et => kx t r ((same t).mpr ((high t r).mp et))
  have ek := dc_rsl_reverse w (pmx_live w.1 (dc_ra_step w)) ke
  obtain ⟨_,_,h,fk⟩ := dc_rsl_orbit w (dc_rsl_nf w) nk ((dc_rsl_reverse_line w _).mp ek)
  have sk := rsl_read w.1 (rb_shift_back h) fk low
  exact dc_ra_origin w f ((sk f (.inl rfl)).mpr xf)

theorem dc_rsl_slide (w : dc_marked Q e o f M D P)
    (p : Generation.Parallel Q N) (oe : N o e)
    (uv : N u v) (uf : Q u f) (vf : Q v f) : Slide Q f N := by
  have nf := dc_rsl_nf w
  refine ⟨p,?_⟩
  intro x y xy
  obtain ⟨k,nk,s⟩ := dc_rsl_join w x y
  rcases pmx_decide w.1 (dc_ra_step w) w.2.2.2.1 k with hit|quiet
  · obtain ⟨b,bf,r⟩ := dc_rsl_meet w nk hit uf x
    obtain ⟨z,bz⟩ := p.total b
    have low := (p.compare nk xy bz).mp r
    have bk : Same Q k b z := link (flip r) (link s low)
    have zf := (rb_shift_row w.1 p (fun _ => ⟨u,v,uv,uf,vf⟩) bz).mp bf
    have high := rb_shift_meet w.1 bf zf
    obtain ⟨_,move,mb⟩ := dc_rsl_move w b
    have same := detects_row (dc_rsl_detect w hit)
      w.1 (dc_ra_origin w) nf nk move mb high bk
    exact (dc_rsl_fixed w p oe bf bz same).elim
  obtain ⟨_,_,m,fk⟩ := dc_rsl_orbit w nf nk ((dc_rsl_reverse_line w _).mp quiet)
  exact rsl_read w.1 (rb_shift_back m) fk s

theorem dc_rsl_unit (w : dc_marked Q e o f M D P) :
    ∃ N, Slide Q f N ∧ N o e := by
  have ho := dc_ra_origin w
  have nf := dc_rsl_nf w
  have p := dc_rs_reflect w ho w.2.1
  have oe := w.2.2.1
  obtain ⟨a,ae⟩ := (pmx_contact w.1 (dc_ra_step w) w.2.2.2.1).1
  obtain ⟨x,xa⟩ := w.2.2.2.2.1.right a
  have xf := (w.2.2.2.2.1.edge xa w.2.2.2.2.2.1).mpr ae
  obtain ⟨b,bx⟩ := p.onto x
  have pos : ¬ sx_quiet Q f b := by
    intro q
    have s : Same Q f o b := fun t r => ⟨fun h => (ho t h).elim,fun h => (q t r h).elim⟩
    exact dc_rs_back w ho f (.inl rfl) (((p.compare nf oe bx).mp s f (.inl rfl)).mpr xf)
  obtain ⟨t,r,bt⟩ := (dc_rsl_test w nf b).resolve_right pos
  obtain ⟨V,U,d,ft⟩ := dc_rsl_orbit w nf (fun h => h _ (w.1 _ _ bt)) (rw_align r)
  obtain ⟨z,xz⟩ := d.2.1.1 x
  obtain ⟨y,zy⟩ := p.total z
  have du := sc_swap w.1 d
  have zt := (du.2.2 xz ft).mp xf
  have bz := rsl_read w.1 (rb_shift_back d) ft (rb_shift_meet w.1 bt zt)
  obtain ⟨i,oi⟩ := du.1.1 o
  have hi := (sc_origin du oi).mp ho
  obtain ⟨N,m,sat⟩ := ge_saturate du
  have oo := sat _ _ _ oi (show SameRow Q i o from
    fun k => ⟨fun h => (hi k h).elim,fun h => (ho k h).elim⟩)
  have slide := chain_parallel (dc_rs_reflect w ho (dc_rs_pair w ho m)) p
  have ue : Chain N M o e := ⟨o,oo,oe⟩
  have xy : Chain N M x y := ⟨z,sat _ _ _ xz am_refl,zy⟩
  exact ⟨_,dc_rsl_slide w slide ue xy xf (((p.compare nf bx zy).mp bz f (.inl rfl)).mp xf),ue⟩

theorem dc_rsl_axis (w : dc_marked Q e o f M D P) (nk : ¬ Origin Q k)
    (al : Aligned Q e a) (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  have ho := dc_ra_origin w
  rcases dc_ra_axis w al with r|⟨U,V,d,ea⟩
  · exact ⟨_,⟨dc_rs_reflect w ho (rs_same Q),fun h t _ => h t⟩,am_rev r⟩
  have na := fun h => pmx_live w.1 (dc_ra_step w) ((sc_origin d ea).mpr h)
  have ak := dc_rsl_reverse w na (x:=k) (fun t rt h => ho t ((ka t rt).mpr h))
  have ek : sx_quiet Q e k := by
    intro t rt kt
    obtain ⟨v,rv,row⟩ := total_aligned_flip ((d.1.2.2 ea t).mp
      (total_aligned_flip (rw_align rt)))
    exact ak v rv (w.1 _ _ ((row k).mpr (w.1 _ _ kt)))
  obtain ⟨_,_,p,fk⟩ := dc_rsl_orbit w (dc_rsl_nf w) nk ((dc_rsl_reverse_line w k).mp ek)
  obtain ⟨T,s,oe⟩ := dc_rsl_unit w
  have sk : Slide Q k T :=
    ⟨s.toParallel,fun h => rsl_read w.1 p fk (s.along h)⟩
  obtain ⟨i,oi⟩ := d.1.1 o
  have hi := (sc_origin d oi).mp ho
  obtain ⟨N,m,sat⟩ := ge_saturate d
  have oo := sat _ _ _ oi (show SameRow Q i o from
    fun t => ⟨fun h => (hi t h).elim,fun h => (ho t h).elim⟩)
  have q := dc_rs_reflect w ho (dc_rs_pair w ho m)
  exact ⟨_,via_motion (parallel_reverse q) nk sk,o,e,oo,oe,sat _ _ _ ea am_refl⟩

theorem dc_rsl_begin (w : dc_marked Q e o f M D P) (nk : ¬ Origin Q k)
    (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  have ho := dc_ra_origin w
  obtain ⟨b,V,d,ab,al⟩ := dc_rs_turns w ho a
  obtain ⟨j,kj⟩ := d.left k
  obtain ⟨t,ot⟩ := d.left o
  have h := (d.origin ot).mp ho
  have same : SameRow Q t o := fun i => ⟨fun u => (h i u).elim,fun u => (ho i u).elim⟩
  have jb : Same Q j o b := fun i r => (same i).symm.trans (d.same kj ot ab ka i r)
  obtain ⟨T,s,ob⟩ := dc_rsl_axis w (fun h => nk ((d.origin kj).mpr h)) al jb
  have sl : Slide Q j (Chain (SameRow Q) T) := by
    refine ⟨chain_parallel (dc_rs_reflect w ho (rs_same Q)) s.toParallel,?_⟩
    rintro _ _ ⟨_,r,t⟩ i ri
    exact (r i).trans (s.along t i ri)
  exact ⟨_,via_slide d kj sl,t,b,ot,⟨o,same,ob⟩,ab⟩

theorem dc_ra_slides (w : dc_marked Q e o f M D P) : Generation.Slides Q := by
  intro k nk x y s
  obtain ⟨T,t,ox⟩ := dc_rsl_move w x
  obtain ⟨a,ay⟩ := t.onto y
  obtain ⟨A,sl,oa⟩ := dc_rsl_begin w nk ((t.compare nk ox ay).mpr s)
  exact ⟨_,via_motion (parallel_reverse t) nk sl,o,a,ox,oa,ay⟩

/- Orbits and separation -/
theorem dc_af_orbit (w : dc_marked Q e o f M D P)
    (na : ¬ Origin Q a) (nb : ¬ Origin Q b) (al : Aligned Q a b) :
    ∃ H J, sc_pair Q H J ∧ H a b := by
  have z := dc_ra_origin w
  obtain ⟨u,V,d,au,eu⟩ := dc_rs_turns w z a
  obtain ⟨v,bv⟩ := d.left b
  obtain ⟨_,_,p,x⟩ := dc_rs_active w z eu (fun h => na ((d.origin au).mpr h))
  have ev := total_aligned_flip ((p.1.2.2 x v).mpr
    (total_aligned_flip ((ir_aligned d au bv).mp al)))
  obtain ⟨_,_,q,y⟩ := dc_rs_active w z ev (fun h => nb ((d.origin bv).mpr h))
  exact ⟨_,_,ir_pair d.flip (sc_join (rb_shift_back p) q),u,v,au,bv,e,x,y⟩

theorem dc_af_change (w : dc_marked Q e o f M D P) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (al : Aligned Q a b) (x y : X) : Same Q b x y ↔ Same Q a x y := by
  obtain ⟨_,_,p,ab⟩ := dc_af_orbit w na nb al
  constructor
  · intro s t rt
    obtain ⟨v,rv,tv⟩ := total_aligned_flip
      ((p.1.2.2 ab t).mp (total_aligned_flip (rw_align rt)))
    exact (rw_column w.1 tv).symm.trans ((s v rv).trans (rw_column w.1 tv))
  intro s t rt
  obtain ⟨v,rv,tv⟩ := total_aligned_flip
    ((p.1.2.2 ab t).mpr (total_aligned_flip (rw_align rt)))
  exact (rw_column w.1 tv).symm.trans ((s v rv).trans (rw_column w.1 tv))

theorem dc_af_back (w : dc_marked Q e o f M D P) (nb : ¬ Origin Q b)
    (ab : sx_quiet Q a b) : sx_quiet Q b a := by
  intro t rt at'
  obtain ⟨_,_,p,bt⟩ := dc_af_orbit w nb (fun h => h a (w.1 _ _ at')) (rw_align rt)
  obtain ⟨u,ua⟩ := p.2.1.2.1 a
  obtain ⟨v,rv,row⟩ := total_aligned_flip (p.2.1.aligned ua)
  exact ab v rv (w.1 _ _ ((row b).mpr (((sc_swap w.1 p).2.2 ua bt).mpr at')))

theorem dc_af_shorten (w : dc_marked Q e o f M D P) (na : ¬ Origin Q a)
    (nu : ¬ Origin Q u) (ua : sx_quiet Q u a) (ub : sx_quiet Q u b) :
    Aligned Q a b := by
  have z := dc_ra_origin w
  have ne := pmx_live w.1 (dc_ra_step w)
  obtain ⟨k,V,d,uk,ek⟩ := dc_rs_turns w z u
  have nk : ¬ Origin Q k := fun h => nu ((d.origin uk).mpr h)
  have turn := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  have shift {x y i} (xy : V x y) (iy : D i y) (ux : sx_quiet Q u x) :
      Aligned Q e i := by
    have ky := rr_quiet d uk xy ux
    have s : Same Q k o y :=
      fun t rt => ⟨fun h => (z t h).elim,fun h => (ky t rt h).elim⟩
    have ey : sx_quiet Q e y :=
      fun t rt h => z t (((dc_af_change w ne nk ek o y).mp s t rt).mpr h)
    exact (dc_rs_line w z i).mp (rr_quiet turn.flip fe iy ey)
  obtain ⟨x,ax⟩ := d.left a
  obtain ⟨y,by'⟩ := d.left b
  obtain ⟨i,ix⟩ := turn.right x
  obtain ⟨j,jy⟩ := turn.right y
  obtain ⟨_,_,p,ei⟩ := dc_rs_active w z (shift ax ix ua)
    (fun h => na ((d.origin ax).mpr ((turn.origin ix).mp h)))
  have ij := total_aligned_flip ((p.1.2.2 ei j).mp (total_aligned_flip (shift by' jy ub)))
  exact (ir_aligned d ax by').mpr ((ir_aligned turn ix jy).mp ij)

theorem dc_af_separate (w : dc_marked Q e o f M D P) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (off : ¬ Aligned Q a b) : Generation.Separates Q a b := by
  have z := dc_ra_origin w
  have detect : Detects Q a b := by
    intro u low t ut
    have nu : ¬ Origin Q u := fun h => h t ut
    have au : sx_quiet Q a u := fun v r => low v (.inl r)
    have bu : sx_quiet Q b u := fun v r => low v (.inr r)
    exact off (dc_af_shorten w na nu (dc_af_back w nu au) (dc_af_back w nu bu))
  intro u v h k
  obtain ⟨_,p,ou⟩ := dc_rs_move w z u
  exact detects_row detect w.1 z na nb (dc_rs_reflect w z p) ou h k

theorem dc_af_foot (w : dc_marked Q e o f M D P) (x : X) :
    ∃ v, Same Q f o v ∧ Same Q e x v := by
  have z := dc_ra_origin w
  have step := dc_ra_step w
  have q := w.2.2.2.1
  have ne := pmx_live w.1 step
  have hit := (pmx_decide w.1 step q e).resolve_right (fun quiet =>
    z e (((pmx_contact w.1 step q).2 _ _ step.2.1).mpr quiet))
  rcases pmx_decide w.1 step q x with ⟨b,rb,xb⟩|quiet
  · have nb : ¬ Origin Q b := fun h => h x (w.1 _ _ xb)
    obtain ⟨_,_,p,eb⟩ := dc_rs_active w z (rw_align rb) nb
    obtain ⟨t,rt,et⟩ := hit
    obtain ⟨v,tv⟩ := p.2.1.1 t
    have fv := (dc_rs_line w z v).mpr ((p.2.1.2.2 tv e).mp (rw_align rt))
    have vb := w.1 _ _ ((p.2.2 eb tv).mp et)
    exact ⟨v,fun r rr => ⟨fun h => (z r h).elim,fun h => (fv r rr h).elim⟩,
      (dc_af_change w ne nb (rw_align rb) x v).mp (rb_shift_meet w.1 xb vb)⟩
  exact ⟨o,fun _ _ => Iff.rfl,
    fun r rr => ⟨fun h => (quiet r rr h).elim,fun h => (z r h).elim⟩⟩

theorem dc_af_live (w : dc_marked Q e o f M D P) : ¬ Origin Q f :=
  fun h => pmx_live w.1 (dc_ra_step w) ((w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp h)

theorem dc_af_cross (w : dc_marked Q e o f M D P) : Generation.Crossing Q e f := by
  intro x y
  have z := dc_ra_origin w
  obtain ⟨_,m,oy⟩ := dc_rs_move w z y
  have p := dc_rs_reflect w z m
  obtain ⟨u,ux⟩ := p.onto x
  obtain ⟨a,fa,ua⟩ := dc_af_foot w u
  obtain ⟨v,av⟩ := p.total a
  exact ⟨v,(p.compare (pmx_live w.1 (dc_ra_step w)) ux av).mp ua,
    flip ((p.compare (dc_af_live w) oy av).mp fa)⟩

theorem dc_af_partner (w : dc_marked Q e o f M D P) (nk : ¬ Origin Q k) :
    ∃ l, ¬ Origin Q l ∧ Generation.Crossing Q k l ∧ sx_quiet Q k l := by
  have z := dc_ra_origin w
  have ne := pmx_live w.1 (dc_ra_step w)
  obtain ⟨a,V,d,ka,ea⟩ := dc_rs_turns w z k
  have na : ¬ Origin Q a := fun h => nk ((d.origin ka).mpr h)
  obtain ⟨l,lf⟩ := d.right f
  refine ⟨l,fun h => dc_af_live w ((d.origin lf).mp h),?_,?_⟩
  · intro x y
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨v,yv⟩ := d.left y
    obtain ⟨j,uj,jv⟩ := dc_af_cross w u v
    obtain ⟨i,ij⟩ := d.right j
    exact ⟨i,d.flip.same ka xu ij ((dc_af_change w ne na ea _ _).mpr uj),
      d.flip.same lf ij yv jv⟩
  have ez : Same Q e o f :=
    fun t rt => ⟨fun h => (z t h).elim,fun h => (w.2.2.2.1 t rt h).elim⟩
  have az := (dc_af_change w ne na ea o f).mpr ez
  exact rr_quiet d.flip ka lf (fun t r h => z t ((az t r).mpr h))

theorem dc_ra_four (w : dc_marked Q e o f M D P) : Generation.Four Q := by
  have z := dc_ra_origin w
  have ne := pmx_live w.1 (dc_ra_step w)
  have nf := dc_af_live w
  have ef := w.2.2.2.1
  have turn := w.2.2.2.2.1
  have cross := dc_af_cross w
  obtain ⟨x,xe⟩ := (pmx_contact w.1 (dc_ra_step w) ef).1
  obtain ⟨y,yx⟩ := turn.right x
  have yf := (turn.edge yx w.2.2.2.2.2.1).mpr xe
  obtain ⟨k,xk,ky⟩ := cross x y
  have ke := (xk e (.inl rfl)).mp xe
  have kf := (ky f (.inl rfl)).mpr yf
  have nk : ¬ Origin Q k := fun h => h e ke
  obtain ⟨l,nl,cut,kl⟩ := dc_af_partner w nk
  have first {a b : X} (q : sx_quiet Q a b) (hit : Q k b) : ¬ Aligned Q a k := by
    rintro ⟨t,r,row⟩
    exact q t r (w.1 _ _ ((row b).mpr hit))
  have last {a : X} (na : ¬ Origin Q a) (hit : Q k a) : ¬ Aligned Q a l := by
    intro al
    have lk := dc_af_back w nl kl
    have same : Same Q l o k :=
      fun t r => ⟨fun h => (z t h).elim,fun h => (lk t r h).elim⟩
    exact z a (((dc_af_change w na nl al o k).mp same a (.inl rfl)).mpr hit)
  exact ⟨e,f,k,l,ne,nf,nk,nl,cross,cut,
    dc_af_separate w ne nk (first ef kf),dc_af_separate w ne nl (last ne ke),
    dc_af_separate w nf nk (first (dc_af_back w nf ef) ke),dc_af_separate w nf nl (last nf kf)⟩

/- Addition from compatible shifts -/
theorem dc_ag_rows (w : dc_marked Q e o f M D P)
    (xa : SameRow Q x a) (yb : SameRow Q y b) (zc : SameRow Q z c) :
    IntrinsicSum Q x y z ↔ IntrinsicSum Q a b c :=
  ir_carry_sum (dc_rows w.1) xa yb zc

theorem dc_ag_group (w : dc_marked Q e o f M D P) (sl : Generation.Slides Q)
    (ff : Generation.Four Q) : ag_laws Q o := by
  have zero := dc_ra_origin w
  have ho : ∃ v, Origin Q v := ⟨o,zero⟩
  have rev := Generation.intrinsic_reversible ho sl ff
  have both (x : X) : ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o := by
    obtain ⟨y,v⟩ := rev.onto x o
    obtain ⟨z,t⟩ := rev.total y x
    have row := four_comm ff zero rev.toProbeSum v t
    exact ⟨y,v,(dc_ag_rows w am_refl am_refl row).mpr t⟩
  have read {T : X → X → X → Prop} {x y : X} (t : ProbeSum Q T)
      (v : IntrinsicSum Q x y o) : ∃ z, T x y z ∧ SameRow Q z o := by
    obtain ⟨z,g⟩ := t.total x y
    exact ⟨z,g,Generation.intrinsic_single ho ff ⟨_,t,g⟩ v⟩
  refine ⟨zero,sl,ff,rev,fun s t => Generation.intrinsic_single ho ff s t,
    fun a b u v => four_assoc ff zero rev.toProbeSum a b u v,
    fun s t => four_comm ff zero rev.toProbeSum s t,?_,both,?_,
    fun h g s t => Generation.sum_rows ho ff h g s t,?_⟩
  · intro x y z u v l r eq k
    have back (nk : ¬ Origin Q k) : Q y k ↔ Q z k :=
      rev.back nk l r (fun t _ => eq t) k (Or.inl rfl)
    exact ⟨fun h => (back (fun o => o y (w.1 _ _ h))).mp h,
      fun h => (back (fun o => o z (w.1 _ _ h))).mpr h⟩
  · intro x k nk s
    obtain ⟨_,u,_⟩ := both x
    exact four_slide ff zero u nk s
  intro x
  obtain ⟨y,u,v⟩ := both x
  exact ⟨y,fun t => ⟨read t u,read t v⟩⟩

theorem dc_ag_classify (w : dc_marked Q e o f M D P) (x : X) :
    Origin Q x ∨ ∃ k, Q x k := by
  have decide := pmx_decide w.1 (dc_ra_step w) w.2.2.2.1
  have d := w.2.2.2.2.1
  obtain ⟨a,xa⟩ := d.left x
  rcases decide x with ⟨k,_,h⟩|ex
  · exact .inr ⟨k,h⟩
  rcases decide a with ⟨b,_,h⟩|ea
  · obtain ⟨k,kb⟩ := d.right b
    exact .inr ⟨k,(d.edge xa kb).mpr h⟩
  have fx := sn_move_quiet d.flip w.2.2.2.2.2.1 xa ea
  have z := dc_ra_origin w
  have same := dc_ra_joint w x o ex fx (fun t _ => z t) (fun t _ => z t)
  exact .inl (fun t h => z t ((same t).mp h))

theorem dc_ag_linear (w : dc_marked Q e o f M D P) (p : sc_pair Q H J)
    (xa : H x a) (yb : H y b) (zc : H z c) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q a b c := by
  have graph := sx_graph w.1 (dc_ra_origin w) (pmx_live w.1 (dc_ra_step w))
  have m := parallel_under graph.reverse (sc_link w.1 graph p).parallel
  obtain ⟨U,h,t⟩ := s
  let R := fun a b c => ∃ x y z, H x a ∧ H y b ∧ H z c ∧ U x y z
  refine ⟨R,⟨?_,?_,?_⟩,x,y,z,xa,yb,zc,t⟩
  · intro i j
    obtain ⟨u,ui⟩ := m.onto i
    obtain ⟨v,vj⟩ := m.onto j
    obtain ⟨l,uv⟩ := h.total u v
    obtain ⟨k,lk⟩ := m.total l
    exact ⟨k,u,v,l,ui,vj,lk,uv⟩
  · intro i hi j
    obtain ⟨u,ui⟩ := m.onto i
    obtain ⟨v,vj⟩ := m.onto j
    have pair := h.zero ((sc_origin p ui).mpr hi) v
    exact ⟨⟨u,v,v,ui,vj,vj,pair.1⟩,⟨v,u,v,vj,ui,vj,pair.2⟩⟩
  rintro k _ _ _ _ _ _ nk dx dy ⟨_,_,_,u,v,r,g⟩ ⟨_,_,_,u',v',r',g'⟩
  exact (m.compare nk r r').mp
    (h.compatible nk ((m.compare nk u u').mpr dx) ((m.compare nk v v').mpr dy) g g')

theorem dc_ag_distrib (w : dc_marked Q e o f M D P) (s : IntrinsicSum Q x y z)
    (xu : am_mul Q e o a x u) (yv : am_mul Q e o a y v) (zt : am_mul Q e o a z t) :
    IntrinsicSum Q u v t := by
  rcases xu with ⟨ao,uo⟩|⟨H,J,q,ea,xu⟩
  · have vo := dc_am_congr w yv am_zero_left ao am_refl
    have to' := dc_am_congr w zt am_zero_left ao am_refl
    obtain ⟨U,h,_⟩ := s
    exact (dc_ag_rows w uo vo to').mpr ⟨U,h,(h.zero (dc_ra_origin w) o).1⟩
  have p := dc_am_exact w q
  obtain ⟨b,yb⟩ := p.1.1 y
  obtain ⟨c,zc⟩ := p.1.1 z
  have bv := dc_am_congr w (am_of p ea yb) yv am_refl am_refl
  have ct := dc_am_congr w (am_of p ea zc) zt am_refl am_refl
  exact (dc_ag_rows w am_refl bv ct).mp (dc_ag_linear w p xu yb zc s)

/- Distributivity -/
theorem dc_ad_aligned (w : dc_marked Q e o f M D P) (z : Origin Q o) (m :
    ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v)
    (oo : N o o) (xy : N x y) : Aligned Q x y := by
  have nf := dc_af_live w
  obtain ⟨a,V,d,xa,ea⟩ := dc_rs_turns w z x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨k,kf⟩ := d.right f
  have nk : ¬ Origin Q k := fun zh => nf ((d.origin kf).mp zh)
  have kx := rr_quiet d.flip kf xa ((dc_rs_line w z _).mpr ea)
  have ky : sx_quiet Q k y := by
    have se := m nk xy oo (fun t rt =>
      ⟨fun u => (kx t rt u).elim,fun u => (z t u).elim⟩)
    exact fun t rt yt => z t ((se t rt).mp yt)
  have eb := (dc_rs_line w z _).mp (rr_quiet d kf yb ky)
  apply (ir_aligned d xa yb).mpr
  rcases dc_axes (dc_erase w.2.2.2.2.2.2.2) ea with r|⟨_,_,p,pa⟩
  · exact total_aligned_flip ⟨o,zero_axis z,r⟩
  exact total_aligned_flip ((p.1.2.2 pa b).mp (total_aligned_flip eb))

theorem dc_ad_spread (w : dc_marked Q e o f M D P) (z : Origin Q o) (m :
    ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v) (oo : N o o)
    (xy : N x y) :
    SameRow Q x y ∨ ∀ a b, N a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨u,r,row⟩ := dc_ad_aligned w z m oo xy
  rcases r with eq|miss
  · subst u
    exact .inl row
  right
  intro a b ab fixed
  right
  rintro ⟨t,ha,xt⟩
  have nt : ¬ Origin Q t := fun h => h x (w.1 _ _ xt)
  have sm := m nt ab xy (rb_shift_meet w.1 ha xt)
  exact miss ⟨t,xt,(row t).mpr ((sm t (.inl rfl)).mp ((fixed t).mp ha))⟩

theorem dc_ad_rigid (w : dc_marked Q e o f M D P) (z : Origin Q o)
    (total : ∀ a, ∃ b, N a b) (m :
    ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v) (oo : N o o)
    (ee : N e e) (xy : N x y) : SameRow Q x y := by
  rcases dc_ad_spread w z m oo xy with row|off
  · exact row
  have ex : Aligned Q e x := ⟨x,off _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  rcases dc_axes (dc_erase w.2.2.2.2.2.2.2) ex with r|⟨_,_,p,px⟩
  · intro k
    have test (nk : ¬ Origin Q k) := m nk oo xy (fun t _ => r t) k (.inl rfl)
    exact (r k).symm.trans ⟨fun h => (test (fun u => u o (w.1 _ _ h))).mp h,
      fun h => (test (fun u => u y (w.1 _ _ h))).mpr h⟩
  apply False.elim
  apply dc_outside (dc_forget w)
  intro a
  obtain ⟨b,ab⟩ := total a
  rcases dc_ad_spread w z m oo ab with fixed|sep
  · exact total_aligned_flip ((p.1.2.2 px a).mpr
      ⟨x,off _ _ ab fixed,fun _ => Iff.rfl⟩)
  exact ⟨a,sep _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩

theorem dc_ad_agree (w : dc_marked Q e o f M D P) (g : ag_laws Q o)
    (ta : ∀ x, ∃ y, A x y) (tb : ∀ x, ∃ y, B x y)
    (fa : ∀ {k x y u v}, ¬ Origin Q k → A x u → A y v → Same Q k x y → Same Q k u v)
    (fb : ∀ {k x y u v}, ¬ Origin Q k → B x u → B y v → Same Q k x y → Same Q k u v)
    (ao : A o o) (bo : B o o) (ea : A e a) (eb : B e a)
    (xu : A x u) (xv : B x v) : SameRow Q u v := by
  let R := fun p q => ∃ i j r, A p i ∧ B p j ∧ IntrinsicSum Q i r j ∧ IntrinsicSum Q p r q
  have total (p : X) : ∃ q, R p q := by
    obtain ⟨i,pi⟩ := ta p
    obtain ⟨j,pj⟩ := tb p
    obtain ⟨r,ir⟩ := g.reversible.onto i j
    obtain ⟨q,pr⟩ := g.reversible.total p r
    exact ⟨q,i,j,r,pi,pj,ir,pr⟩
  have pass : ∀ {k x y u v}, ¬ Origin Q k → R x u → R y v → Same Q k x y → Same Q k u v := by
    rintro k p q s t nk ⟨i,j,r,pi,pj,ir,pr⟩ ⟨l,m,h,ql,qm,lh,qh⟩ pq
    exact g.reversible.compatible nk pq (ad_back g nk ir lh (fa nk pi ql pq) (fb nk pj qm pq)) pr qh
  have zz (p : X) := (g.reversible.zero g.origin p).2
  obtain ⟨r,ur⟩ := g.reversible.onto u v
  obtain ⟨t,xr⟩ := g.reversible.total x r
  have xt := dc_ad_rigid w g.origin total pass ⟨o,o,o,ao,bo,zz o,zz o⟩
    ⟨a,a,o,ea,eb,zz a,zz e⟩ (show R x t from ⟨u,v,r,xu,xv,ur,xr⟩)
  have eq := g.cancel (zz x) xr xt
  exact g.single ((dc_ag_rows w am_refl eq am_refl).mp (zz u)) ur

theorem dc_ad_axis (w : dc_marked Q e o f M D P) (m : am_mul Q e o a x u) :
    Aligned Q e a := by
  rcases m with ⟨ao,_⟩|⟨_,_,p,ea,_⟩
  · exact am_along (dc_am_null w) (am_rev ao)
  exact p.1.aligned ea

theorem dc_ad_compare (w : dc_marked Q e o f M D P) (nk : ¬ Origin Q k)
    (m : am_mul Q e o a x u) (n : am_mul Q e o a y v) (xy : Same Q k x y) :
    Same Q k u v := by
  rcases m with ⟨ao,uo⟩|⟨_,_,p,ea,xu⟩
  · have vo := (dc_am_zero w n).mpr (.inl ao)
    exact fun t _ => (uo t).trans (vo t).symm
  have h := dc_am_exact w p
  obtain ⟨z,yz⟩ := h.1.1 y
  have zv := dc_am_congr w (am_of h ea yz) n am_refl am_refl
  have uz := (dc_rs_pair w (dc_ra_origin w) h).2.2 nk xu yz xy
  exact fun t rt => (uz t rt).trans (zv t)

theorem dc_ad_right (w : dc_marked Q e o f M D P) (g : ag_laws Q o)
    (s : IntrinsicSum Q a b c) (ha : am_mul Q e o a x u) (hb : am_mul Q e o b x v)
    (hc : am_mul Q e o c x t) : IntrinsicSum Q u v t := by
  have aa := dc_ad_axis w ha
  have ab := dc_ad_axis w hb
  have ac := dc_ad_axis w hc
  let A := fun p q => ∃ i j, am_mul Q e o a p i ∧ am_mul Q e o b p j ∧ IntrinsicSum Q i j q
  have ta (p : X) : ∃ q, A p q := by
    obtain ⟨i,ai,_⟩ := dc_am_total w aa p
    obtain ⟨j,bj,_⟩ := dc_am_total w ab p
    obtain ⟨q,ij⟩ := g.reversible.total i j
    exact ⟨q,i,j,ai,bj,ij⟩
  have tb (p : X) : ∃ q, am_mul Q e o c p q := by
    obtain ⟨q,m,_⟩ := dc_am_total w ac p
    exact ⟨q,m⟩
  have fa : ∀ {k x y u v}, ¬ Origin Q k → A x u → A y v → Same Q k x y → Same Q k u v := by
    rintro k p q i j nk ⟨d,h,ad,bh,dh⟩ ⟨l,m,al,bm,lm⟩ pq
    exact g.reversible.compatible nk (dc_ad_compare w nk ad al pq) (dc_ad_compare w nk bh bm pq) dh lm
  obtain ⟨z,uv⟩ := g.reversible.total u v
  have zt := dc_ad_agree w g ta tb fa (fun nk => dc_ad_compare w nk)
    ⟨o,o,dc_am_zero_right w aa,dc_am_zero_right w ab,(g.reversible.zero g.origin o).1⟩
    (dc_am_zero_right w ac) ⟨a,b,dc_am_one_right w aa,dc_am_one_right w ab,s⟩
    (dc_am_one_right w ac) (show A x z from ⟨u,v,ha,hb,uv⟩) hc
  exact (dc_ag_rows w am_refl am_refl zt).mp uv

/- The contact at the normalized mark -/
theorem dc_rt_incoming (w : dc_marked Q e o f M D P) (zero : Origin Q o) (ko : M k o) :
    Aligned Q e k ∧ Q k e ∧ ∀ a, Aligned Q e a → Q a e → SameRow Q k a := by
  have s := w.2.2.2.2.2.2.1
  obtain ⟨ke,h⟩ := (s k o ko).resolve_left (fun ⟨t,_,ot⟩ => zero t ot)
  have ak := h.resolve_right (fun ⟨t,_,_,_,ot,_⟩ => zero t ot)
  exact ⟨ak,ke,fun _ aa ae => dc_touch (dc_erase w.2.2.2.2.2.2.2) ak aa ke ae⟩

theorem dc_rt_contact (w : dc_marked Q e o f M D P)
    (p : sc_pair Q A B) (ek : A e k) (ke : Q k e) :
    sc_pair Q A A ∧
    (∀ {x u v}, A x u → B x v → SameRow Q u v) ∧
    ∀ {x y z}, A x y → A y z → SameRow Q x z := by
  have g := w.2.2.2.2.2.2.2
  obtain ⟨H,J,i,h,ei,ik,close,_⟩ :=
    (g.2 k (p.1.aligned ek)).resolve_left (dc_excluded (dc_forget w) p ek)
  have root := dc_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,dc_forget w⟩ _ _ h
  have h2 := sc_double root
  have hit : Chain H H e k := ⟨i,ei,ik⟩
  have back := close ke
  have square {x y z} (xy : A x y) (yz : A y z) : SameRow Q x z := by
    obtain ⟨u,xu⟩ := h2.1.1 x
    obtain ⟨v,uv⟩ := h2.1.1 u
    have same := (dc_faithful (dc_forget w) h2 p hit ek (fun _ => Iff.rfl)).1
    have fixed := rw_motion_fixed w.1 (dc_axes (dc_erase g)) (dc_outside (dc_forget w)) (pmv_of (sc_double h2))
      ⟨k,hit,back⟩ (show Chain (Chain H H) (Chain H H) x v from ⟨u,xu,uv⟩)
    exact fun t => (fixed t).trans (same _ _ _ _ uv yz (same _ _ _ _ xu xy (fun _ => Iff.rfl)) t)
  obtain ⟨v,ev⟩ := p.2.1.1 e
  obtain ⟨u,ku⟩ := p.1.1 k
  have ve := w.1 _ _ ((square ek ku v).mpr ((p.2.2 ku ev).mp ke))
  have kv := dc_touch (dc_erase g) (p.1.aligned ek) (p.2.1.aligned ev) ke ve
  have agree {x y z} (xy : A x y) (xz : B x z) : SameRow Q y z :=
    (dc_faithful (dc_forget w) p (sc_swap w.1 p) ek ev kv).1 _ _ _ _ xy xz (fun _ => Iff.rfl)
  refine ⟨⟨p.1,p.1,?_⟩,@agree,@square⟩
  intro x y a b xa yb
  obtain ⟨c,yc⟩ := p.2.1.1 y
  exact (p.2.2 xa yc).trans (rw_column w.1 (agree yb yc)).symm

theorem dc_rt_return (w : dc_marked Q e o f M D P)
    (h : pmv_pair Q H J) (ei : H e i) (ik : H i k) (ke : Q k e) :
    sc_pair Q (Chain H H) (Chain H H) ∧
    (∀ {x y z}, H x y → H y z → ∀ {a b}, J x a → J a b → SameRow Q z b) ∧
    ∀ {x y u v z}, H x y → H y u → H u v → H v z → SameRow Q x z := by
  have p := dc_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,dc_forget w⟩ _ _ h
  obtain ⟨pair,agree,fixed⟩ := dc_rt_contact w (sc_double p) ⟨i,ei,ik⟩ ke
  exact ⟨pair,fun xy yz => fun xa ab => agree ⟨_,xy,yz⟩ ⟨_,xa,ab⟩,
    fun xy yu uv vz => fixed ⟨_,xy,yu⟩ ⟨_,uv,vz⟩⟩

theorem dc_rt_free (w : dc_marked Q e o f M D P) (p : sc_pair Q A B)
    (ek : A e k) (xy : A x y) (nx : ¬ SameRow Q x o) (fixed : SameRow Q x y) :
    SameRow Q e k := by
  rcases ge_spread w.1 p ek with yes|spread
  · exact yes
  have ax := total_aligned_flip (rw_align (spread _ _ xy fixed))
  obtain ⟨_,_,q,ex⟩ := (dc_ra_axis w ax).resolve_left nx
  exfalso
  apply dc_outside (dc_forget w)
  intro a
  obtain ⟨b,ab⟩ := p.1.1 a
  rcases ge_spread w.1 p ab with same|off
  · exact total_aligned_flip (rw_align (spread _ _ ab same))
  exact total_aligned_flip ((q.1.2.2 ex a).mpr
    (total_aligned_flip (rw_align (off _ _ xy fixed))))

theorem dc_rt_loop (w : dc_marked Q e o f M D P) (p : sc_pair Q A B)
    (ek : A e k) (ke : Q k e) (xy : A x y) (nx : ¬ SameRow Q x o) :
    SameRow Q x y ↔ Q e e := by
  refine ⟨fun fixed => (dc_rt_free w p ek xy nx fixed e).mpr ke,?_⟩
  intro loop
  have row := dc_touch (dc_erase w.2.2.2.2.2.2.2) (p.1.aligned ek) (rw_align (.inl rfl)) ke loop
  exact (dc_faithful (dc_forget w) (sc_refl Q) p (rfl : e=e) ek (fun t => (row t).symm)).1
    x x x y rfl xy (fun _ => Iff.rfl)

theorem dc_rt_cycle (w : dc_marked Q e o f M D P) (ko : M k o) :
    ∃ H J i j, sc_pair Q H J ∧ H e i ∧ H i k ∧ H k j ∧ H j e ∧
      sc_pair Q (Chain H H) (Chain H H) ∧
      (∀ x y z, H x y → H y z → ¬ SameRow Q x o → (SameRow Q x z ↔ Q e e)) ∧
      (∀ x y z a b, H x y → H y z → J x a → J a b → SameRow Q z b) ∧
      ∀ x y u v z, H x y → H y u → H u v → H v z → SameRow Q x z := by
  have zero := dc_ra_origin w
  obtain ⟨ak,ke,_⟩ := dc_rt_incoming w zero ko
  obtain ⟨H,J,i,h,ei,ik,close,_⟩ :=
    (w.2.2.2.2.2.2.2.2 k ak).resolve_left (fun row => zero e ((row e).mp ke))
  have p := dc_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,dc_forget w⟩ _ _ h
  obtain ⟨j,kj,je⟩ := close ke
  obtain ⟨pair,agree,fixed⟩ := dc_rt_return w h ei ik ke
  exact ⟨H,J,i,j,p,ei,ik,kj,je,pair,fun _ y _ xy yz =>
    dc_rt_loop w pair ⟨i,ei,ik⟩ ke ⟨y,xy,yz⟩, fun _ _ _ _ _ xy yz xa ab => agree xy yz xa ab,
    fun _ _ _ _ _ xy yu uv vz => fixed xy yu uv vz⟩

/- Additive inverses and the two possible signs -/
theorem dc_an_group (w : dc_marked Q e o f M D P) : ag_laws Q o :=
  dc_ag_group w (dc_ra_slides w) (dc_ra_four w)

theorem dc_an_swap (w : dc_marked Q e o f M D P) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q y x z := by
  have g := dc_an_group w
  obtain ⟨u,h⟩ := g.reversible.total y x
  exact (dc_ag_rows w am_refl am_refl (g.comm s h)).mpr h

theorem dc_an_unique (w : dc_marked Q e o f M D P)
    (s : IntrinsicSum Q x y o) (t : IntrinsicSum Q x z o) : SameRow Q y z :=
  (dc_an_group w).cancel s t am_refl

theorem dc_an_axis (w : dc_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    Aligned Q e n ∧ ¬ SameRow Q n o := by
  have g := dc_an_group w
  have nf := dc_af_live w
  have same : Same Q f e o := fun t rt =>
    ⟨fun h => (dc_rs_back w g.origin t rt h).elim,fun h => (g.origin t h).elim⟩
  have on := g.reversible.back nf (g.reversible.zero g.origin e).2 en same
  exact ⟨(dc_rs_line w g.origin _).mp (fun t rt h => g.origin t ((on t rt).mpr h)),
    fun r => dc_am_one_live w (g.single (g.reversible.zero ((dc_am_is_zero w).mpr r) e).2 en)⟩

theorem dc_an_left (w : dc_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    am_mul Q e o n x y ↔ IntrinsicSum Q x y o := by
  have fwd {b : X} (m : am_mul Q e o n x b) :=
    dc_ad_right w (dc_an_group w) en am_one_left m am_zero_left
  refine ⟨fwd,?_⟩
  intro xy
  obtain ⟨u,p,_⟩ := dc_am_total w (dc_an_axis w en).1 x
  exact dc_am_move w p am_refl am_refl (dc_an_unique w (fwd p) xy)

theorem dc_an_right (w : dc_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ax : Aligned Q e x) : am_mul Q e o x n y ↔ IntrinsicSum Q x y o := by
  have fwd {b : X} (m : am_mul Q e o x n b) :=
    dc_ag_distrib w en (dc_am_one_right w ax) m (dc_am_zero_right w ax)
  refine ⟨fwd,?_⟩
  intro xy
  obtain ⟨u,p,_⟩ := dc_am_total w ax n
  exact dc_am_move w p am_refl am_refl (dc_an_unique w (fwd p) xy)

theorem dc_an_order_two (w : dc_marked Q e o f M D P) (m : am_mul Q e o a a e) :
    SameRow Q e a ∨ IntrinsicSum Q e a o := by
  have g := dc_an_group w
  obtain ⟨_,_,p,ea,ae⟩ := m.resolve_left (fun h => dc_am_one_live w h.2)
  have h := dc_am_exact w p
  obtain ⟨s,sum⟩ := g.reversible.total e a
  rcases dc_ag_classify w s with zero|⟨k,sk⟩
  · exact .inr ((dc_ag_rows w am_refl am_refl ((dc_am_is_zero w).mp zero)).mp sum)
  obtain ⟨v,sv⟩ := h.1.1 s
  exact .inl (dc_rt_free w h ea sv (fun r => g.origin k ((r k).mp sk))
    (g.comm sum (dc_ag_linear w h ea ae sv sum)))

theorem dc_an_contact (w : dc_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    Q e e ∨ Q n e := by
  obtain ⟨k,ko⟩ := w.2.1.2.1 o
  obtain ⟨_,ke,_⟩ := dc_rt_incoming w (dc_ra_origin w) ko
  obtain ⟨H,J,i,j,h,ei,ik,kj,je,both,_⟩ := dc_rt_cycle w ko
  rcases dc_an_order_two w (am_of both ⟨i,ei,ik⟩ ⟨j,kj,je⟩) with r|t
  · exact .inl ((r e).mpr ke)
  exact .inr ((dc_an_unique w en t e).mpr ke)

theorem dc_an_bridge (w : dc_marked Q e o f M D P) (d : Bridge Q Q G)
    (xy : IntrinsicSum Q x y o) (xa : G x a) (yb : G y b) : IntrinsicSum Q a b o := by
  obtain ⟨c,oc⟩ := d.left o
  have co := (dc_am_is_zero w).mp ((d.origin oc).mp (dc_ra_origin w))
  exact (dc_ag_rows w am_refl am_refl co).mp ((ir_carry_sum d xa yb oc).mp xy)

theorem dc_an_sum_axis (w : dc_marked Q e o f M D P) (ai : Aligned Q e i) (aj : Aligned Q e j)
    (s : IntrinsicSum Q i j a) : Aligned Q e a := by
  have g := dc_an_group w
  have low {b} (ab : Aligned Q e b) : Same Q f b o := fun t rt =>
    ⟨fun h => ((dc_rs_line w g.origin _).mpr ab t rt h).elim,fun h => (g.origin t h).elim⟩
  have ao := g.reversible.compatible (dc_af_live w) (low ai) (low aj) s (g.reversible.zero g.origin o).1
  exact (dc_rs_line w g.origin _).mp (fun t rt h => g.origin t ((ao t rt).mp h))

/- Rotation of a scalar comparison -/
theorem dc_ar_sym (w : dc_marked Q e o f M D P) : Q x y ↔ Q y x :=
  ⟨w.1 _ _,w.1 _ _⟩

theorem dc_ar_roll (w : dc_marked Q e o f M D P)
    (ab : am_mul Q e o a b x) (ba : am_mul Q e o b a y) (xe : Q x e) : Q y e := by
  have ra := dc_ad_axis w ab
  have rb := dc_ad_axis w ba
  have rx := dc_am_closed w ab rb
  have na : ¬ SameRow Q a o := fun z =>
    (dc_am_is_zero w).mpr ((dc_am_zero w ab).mpr (.inl z)) _ xe
  obtain ⟨v,aa,_⟩ := dc_am_total w ra y
  have xa := dc_am_compose w ab ba aa
  have ax : am_mul Q e o a x v := by
    obtain ⟨n,en,_⟩ := (dc_an_group w).inverse e
    rcases dc_an_contact w en with ee|ne
    · have ex := dc_touch (dc_erase w.2.2.2.2.2.2.2) am_unit rx ee xe
      have av := dc_am_congr w am_one_left xa ex am_refl
      exact dc_am_move w (dc_am_one_right w ra) am_refl ex av
    have nx := dc_touch (dc_erase w.2.2.2.2.2.2.2) (dc_an_axis w en).1 rx ne xe
    have nv := dc_am_move w xa (am_rev nx) am_refl am_refl
    exact dc_am_move w ((dc_an_right w en ra).mpr ((dc_an_left w en).mp nv)) am_refl nx am_refl
  exact ((dc_am_cancel w na aa ax).mpr am_refl e).mpr xe

theorem dc_ar_rotate (w : dc_marked Q e o f M D P)
    (ab : am_mul Q e o a b x) (ba : am_mul Q e o b a y) : Q x e ↔ Q y e :=
  ⟨dc_ar_roll w ab ba,dc_ar_roll w ba ab⟩

theorem dc_ar_right (w : dc_marked Q e o f M D P)
    (sa : am_star Q e o a b) (xa : am_mul Q e o x a u) (yb : am_mul Q e o y b v) :
    Q u y ↔ Q x v := by
  have ry := dc_ad_axis w yb
  obtain ⟨h,rh,sh,_⟩ := dc_am_star_total w ry
  obtain ⟨i,hu,_⟩ := dc_am_total w rh u
  obtain ⟨j,hx,_⟩ := dc_am_total w rh x
  obtain ⟨k,aj,_⟩ := dc_am_total w (dc_am_star_axis w sa) j
  obtain ⟨l,ah,_⟩ := dc_am_total w (dc_am_star_axis w sa) h
  have vx := dc_am_anti w sh (dc_am_star_rev w sa) yb ah
  obtain ⟨r,lx,_⟩ := dc_am_total w (dc_am_star_axis w (dc_am_star_rev w vx)) x
  have e1 := dc_am_compose w hx xa hu
  have e2 := dc_am_compose w ah hx aj
  have equal := dc_am_congr w e2 lx am_refl am_refl
  exact ((dc_am_character w rh).mp (dc_am_star_rev w sh) u i hu).symm.trans
    ((dc_ar_rotate w e1 aj).trans ((equal e).trans
      ((dc_am_character w (dc_am_star_axis w (dc_am_star_rev w vx))).mp (dc_am_star_rev w vx) x r lx)))

/- 7. The same sign on both axes -/

/-- Every scalar action preserves the line through the transverse mark. -/
theorem dc_av_aligned (w : dc_marked Q e o f M D P) (af : am_mul Q e o a f x) :
    Aligned Q f x := by
  rcases af with ⟨_,xo⟩|⟨_,_,p,_,fx⟩
  · exact am_along (rw_align (zero_axis (dc_ra_origin w))) (am_rev xo)
  exact p.1.aligned fx

/-- Scalar coordinates on the transverse line are unique. The difference
    of two coordinates acts as zero on f only if it is itself zero. -/
theorem dc_av_unique (w : dc_marked Q e o f M D P)
    (af : am_mul Q e o a f x) (bf : am_mul Q e o b f y) :
    SameRow Q x y ↔ SameRow Q a b := by
  refine ⟨fun xy => ?_,fun ab => dc_am_congr w af bf ab am_refl⟩
  have g := dc_an_group w
  obtain ⟨n,en,_⟩ := g.inverse e
  obtain ⟨d,bd,db⟩ := g.inverse b
  obtain ⟨j,yj,_⟩ := g.inverse y
  have nb := (dc_an_left w en).mpr bd
  have df := dc_am_compose w nb bf ((dc_an_left w en).mpr yj)
  obtain ⟨r,dr⟩ := g.reversible.total d a
  have rr := dc_an_sum_axis w (dc_ad_axis w df) (dc_ad_axis w af) dr
  obtain ⟨s,rs,_⟩ := dc_am_total w rr f
  have jx := dc_ad_right w g dr df af rs
  have jo := (dc_ag_rows w am_refl xy am_refl).mp jx
  have so := g.single jo (dc_an_swap w yj)
  have ro := ((dc_am_zero w rs).mp so).resolve_right
    (fun fo => dc_af_live w ((dc_am_is_zero w).mpr fo))
  exact g.cancel dr db ro

/-- The transverse mark admits a contact at the same sign as the unit.
    A contact symmetry respects negation even when it changes scalars. -/
theorem dc_av_anchor (w : dc_marked Q e o f M D P) :
    ∃ k z, am_mul Q e o k f z ∧ Q k e ∧ Q z f := by
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  obtain ⟨n,en,_⟩ := (dc_an_group w).inverse e
  rcases dc_an_contact w en with ee|ne
  · exact ⟨e,f,am_one_left,ee,(d.edge fe fe).mpr ee⟩
  obtain ⟨z,zn⟩ := d.right n
  exact ⟨n,z,(dc_an_left w en).mpr (dc_an_bridge w d.flip en fe zn),
    ne,(d.edge zn fe).mpr ne⟩

/-- On either line a contact with its mark determines a single row. -/
theorem dc_av_unit (w : dc_marked Q e o f M D P) (af : am_mul Q e o a f x) :
    Q x f ↔ Q a e := by
  obtain ⟨k,z,kf,ke,zf⟩ := dc_av_anchor w
  have same := dc_av_unique w af kf
  rcases af with ⟨ao,xo⟩|⟨_,_,p,ea,fx⟩
  · exact ⟨fun xf => (dc_ra_origin w f ((xo f).mp xf)).elim,
      fun ae => (dc_ra_origin w e ((ao e).mp ae)).elim⟩
  have zx := (p.1.2.2 fx z).mp (total_aligned_flip (dc_av_aligned w kf))
  have ka := (p.1.2.2 ea k).mp (total_aligned_flip (dc_ad_axis w kf))
  exact ⟨fun xf => (same.mp (am_rev (ge_touch zx zf xf)) e).mpr ke,
    fun ae => (same.mpr (am_rev (ge_touch ka ke ae)) f).mpr zf⟩

/-- Move one factor across the contact using its adjoint. The remaining
    factor can be tested at either mark with the preceding unit test. -/
theorem dc_av_contact (w : dc_marked Q e o f M D P)
    (af : am_mul Q e o a f x) (bf : am_mul Q e o b f y) : Q x y ↔ Q a b := by
  have rb := dc_ad_axis w bf
  obtain ⟨t,rt,_,tb,_⟩ := dc_am_star_total w rb
  obtain ⟨r,tr,_⟩ := dc_am_total w rt a
  obtain ⟨s,ts,_⟩ := dc_am_total w rt x
  exact (dc_am_adjoint w tb ts bf).symm.trans
    ((dc_av_unit w (dc_am_compose w tr af ts)).trans
      (dc_am_adjoint w tb tr (dc_am_one_right w rb)))

/-- Coverage follows from the paired orbit on the line through f.
    There is no requirement that D send a coordinate to its scalar. -/
theorem dc_av_cover (w : dc_marked Q e o f M D P) (fx : Aligned Q f x) :
    ∃ b, am_mul Q e o b f x := by
  rcases dc_ag_classify w x with ox|⟨k,xk⟩
  · exact ⟨o,.inl ⟨am_refl,(dc_am_is_zero w).mp ox⟩⟩
  obtain ⟨_,_,h,xf⟩ := dc_af_orbit w (dc_af_live w) (fun h => h k xk) fx
  obtain ⟨b,eb⟩ := h.1.1 e
  exact ⟨b,am_of h eb xf⟩

theorem dc_av_read (w : dc_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) : Same Q e z a ∧ Same Q f z x := by
  have g := dc_ag_group w (dc_ra_slides w) (dc_ra_four w)
  have ex := (dc_rsl_reverse_line w x).mpr (dc_av_aligned w af)
  have fa := (dc_rs_line w g.origin a).mpr ra
  have exo : Same Q e x o := fun t rt =>
    ⟨fun h => (ex t rt h).elim,fun h => (g.origin t h).elim⟩
  have fao : Same Q f a o := fun t rt =>
    ⟨fun h => (fa t rt h).elim,fun h => (g.origin t h).elim⟩
  exact ⟨g.reversible.compatible (pmx_live w.1 (dc_ra_step w)) (fun _ _ => Iff.rfl)
    exo s (g.reversible.zero g.origin a).2,
    g.reversible.compatible (dc_af_live w) fao (fun _ _ => Iff.rfl) s
      (g.reversible.zero g.origin x).1⟩

theorem dc_av_test (w : dc_marked Q e o f M D P) (s : Same Q k x y)
    (r : Aligned Q k t) : Q x t ↔ Q y t := by
  obtain ⟨a,ra,row⟩ := r
  exact (rw_column w.1 row).symm.trans ((s a ra).trans (rw_column w.1 row))

theorem dc_av_project (w : dc_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) (rt : Aligned Q e t) :
    Q z t ↔ Q a t :=
  dc_av_test w (dc_av_read w s af ra).1 rt

theorem dc_av_second (w : dc_marked Q e o f M D P) (s : IntrinsicSum Q a x z)
    (af : am_mul Q e o b f x) (ra : Aligned Q e a) (tf : am_mul Q e o t f y) :
    Q z y ↔ Q b t :=
  (dc_av_test w (dc_av_read w s af ra).2 (dc_av_aligned w tf)).trans (dc_av_contact w af tf)

/-- Every row decomposes as a horizontal scalar plus a vertical scalar
    acting on the transverse mark. -/
theorem dc_av_coordinates (w : dc_marked Q e o f M D P) (z : X) :
    ∃ a b x, Aligned Q e a ∧ Aligned Q e b ∧ am_mul Q e o b f x ∧ IntrinsicSum Q a x z := by
  have g := dc_ag_group w (dc_ra_slides w) (dc_ra_four w)
  obtain ⟨a,fa,ea⟩ := dc_af_foot w z
  have ra := (dc_rs_line w g.origin a).mp (fun t rt h => g.origin t ((fa t rt).mpr h))
  obtain ⟨x,s⟩ := g.reversible.onto a z
  have exo := g.reversible.back (pmx_live w.1 (dc_ra_step w)) s (g.reversible.zero g.origin a).2 ea
  have fx := (dc_rsl_reverse_line w x).mp (fun t rt h => g.origin t ((exo t rt).mp h))
  obtain ⟨b,bf⟩ := dc_av_cover w fx
  exact ⟨a,b,x,ra,dc_ad_axis w bf,bf,s⟩

theorem dc_av_separate (w : dc_marked Q e o f M D P) : Generation.Separates Q e f := by
  apply dc_af_separate w (pmx_live w.1 (dc_ra_step w)) (dc_af_live w)
  intro ef
  have ff := (dc_rs_line w (dc_ra_origin w) f).mpr ef
  have fe := w.2.2.2.2.2.1
  have ee := rr_quiet w.2.2.2.2.1 fe fe ff
  exact dc_ra_origin w e (((pmx_contact w.1 (dc_ra_step w) w.2.2.2.1).2 _ _ w.2.2.1).mpr ee)

/-- The two scalar readings classify rows, allowing arbitrary repeated
    names in the original state and in either coordinate. -/
theorem dc_av_same (w : dc_marked Q e o f M D P)
    (s : IntrinsicSum Q a x z) (bf : am_mul Q e o b f x) (ra : Aligned Q e a)
    (r : IntrinsicSum Q c y u) (df : am_mul Q e o d f y) (rc : Aligned Q e c) :
    SameRow Q z u ↔ SameRow Q a c ∧ SameRow Q b d := by
  have g := dc_ag_group w (dc_ra_slides w) (dc_ra_four w)
  constructor
  · intro zu
    have ea := (dc_av_read w s bf ra).1
    have ec := (dc_av_read w r df rc).1
    have fa := (dc_rs_line w g.origin a).mpr ra
    have fc := (dc_rs_line w g.origin c).mpr rc
    have ac := dc_av_separate w
      (show Same Q e a c from fun t rt =>
        (ea t rt).symm.trans ((zu t).trans (ec t rt)))
      (fun t rt => ⟨fun h => (fa t rt h).elim,fun h => (fc t rt h).elim⟩)
    have cy := (dc_ag_rows w ac am_refl am_refl).mpr r
    exact ⟨ac,(dc_av_unique w bf df).mp (g.cancel s cy zu)⟩
  rintro ⟨ac,bd⟩
  exact g.single s ((dc_ag_rows w ac ((dc_av_unique w bf df).mpr bd) am_refl).mpr r)

/- 8. The comparison before commutativity -/

theorem dc_ap_sep (w : dc_marked Q e o f M D P) (ra : Aligned Q e a)
    (rb : Aligned Q e b) (s : Same Q e a b) : SameRow Q a b := by
  have qa := (dc_rs_line w (dc_ra_origin w) _).mpr ra
  have qb := (dc_rs_line w (dc_ra_origin w) _).mpr rb
  exact dc_av_separate w s (fun t r => ⟨fun h => (qa t r h).elim,fun h => (qb t r h).elim⟩)

theorem dc_ap_unique (w : dc_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (k : ap_value Q e o x y b) : SameRow Q a b := by
  apply dc_ap_sep w h.1 k.1
  intro t rt
  obtain ⟨_,p,_⟩ := dc_am_total w (rw_align rt) y
  exact (h.2 p).symm.trans (k.2 p)

theorem dc_ap_compat (w : dc_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (xu : SameRow Q x u) (yv : SameRow Q y v) (ab : SameRow Q a b) :
    ap_value Q e o u v b := by
  refine ⟨am_along h.1 ab,?_⟩
  intro t s ts
  exact (xu s).symm.trans ((h.2 (dc_am_move w ts am_refl (am_rev yv) am_refl)).trans (ab t))

theorem dc_ap_zero (w : dc_marked Q e o f M D P) (x : X) : ap_value Q e o o x o :=
  ⟨dc_am_null w,fun {_ _} _ => ⟨fun h => (dc_ra_origin w _ h).elim,fun h => (dc_ra_origin w _ h).elim⟩⟩

theorem dc_ap_null (w : dc_marked Q e o f M D P) (oy : Origin Q y) (x : X) :
    ap_value Q e o x y o := by
  refine ⟨dc_am_null w,?_⟩
  intro t u m
  have z := (dc_am_is_zero w).mpr ((dc_am_zero w m).mpr (.inr ((dc_am_is_zero w).mp oy)))
  exact ⟨fun h => (z x (w.1 _ _ h)).elim,fun h => (dc_ra_origin w _ h).elim⟩

theorem dc_ap_equal (w : dc_marked Q e o f M D P) (ny : ¬ Origin Q y)
    (h : ap_value Q e o x y a) (k : ap_value Q e o z y a) : Same Q y x z := by
  intro t rt
  rcases dc_ag_classify w t with zo|⟨u,tu⟩
  · exact ⟨fun v => (zo _ (w.1 _ _ v)).elim,fun v => (zo _ (w.1 _ _ v)).elim⟩
  obtain ⟨H,J,p,yt⟩ := dc_af_orbit w ny (fun o => o _ tu) (rw_align rt)
  obtain ⟨b,eb⟩ := p.1.1 e
  have m : am_mul Q e o b y t := am_of p eb yt
  exact (h.2 m).trans (k.2 m).symm

theorem dc_ap_change (w : dc_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (s : Same Q y z x) : ap_value Q e o z y a := by
  refine ⟨h.1,?_⟩
  intro t u m
  have ru : Aligned Q y u := by
    rcases m with ⟨_,uo⟩|⟨_,_,p,_,yu⟩
    · exact am_along (rw_align (zero_axis (dc_ra_origin w))) (am_rev uo)
    exact p.1.aligned yu
  exact (dc_av_test w s ru).trans (h.2 m)

theorem dc_ap_linear (w : dc_marked Q e o f M D P) (h : ap_value Q e o x y a)
    (bx : am_mul Q e o b x z) (ba : am_mul Q e o b a c) : ap_value Q e o z y c := by
  refine ⟨dc_am_closed w ba h.1,?_⟩
  intro t u ty
  obtain ⟨d,rd,bd,_⟩ := dc_am_star_total w (dc_ad_axis w ba)
  obtain ⟨r,du,_⟩ := dc_am_total w rd u
  obtain ⟨s,dt,_⟩ := dc_am_total w rd t
  exact (dc_am_adjoint w bd bx du).trans
    ((h.2 (dc_am_compose w dt ty du)).trans (dc_am_adjoint w bd ba dt).symm)

theorem dc_ap_divide (w : dc_marked Q e o f M D P) (ra : Aligned Q e a)
    (rb : Aligned Q e b) (na : ¬ SameRow Q a o) : ∃ t, am_mul Q e o t a b := by
  obtain ⟨i,_,_,_,_,ia,_⟩ := dc_am_inverse w ra na
  obtain ⟨t,bi,_⟩ := dc_am_total w rb i
  exact ⟨t,dc_am_compose w bi ia (dc_am_one_right w rb)⟩

theorem dc_ap_add (w : dc_marked Q e o f M D P) (h : ap_value Q e o x t a)
    (k : ap_value Q e o y t b) (xy : IntrinsicSum Q x y z) (ab : IntrinsicSum Q a b c) :
    ap_value Q e o z t c := by
  have g := dc_an_group w
  have zero := g.reversible.zero g.origin
  rcases dc_ag_classify w t with ot|⟨r,tr⟩
  · have ao := dc_ap_unique w h (dc_ap_null w ot x)
    have bo := dc_ap_unique w k (dc_ap_null w ot y)
    have oc := g.single (zero o).1 ((dc_ag_rows w ao bo am_refl).mp ab)
    exact dc_ap_compat w (dc_ap_null w ot z) am_refl am_refl oc
  have nt : ¬ Origin Q t := fun q => q _ tr
  have same {u v} (p : IntrinsicSum Q x u v) (tu : Same Q t y u) : Same Q t z v :=
    g.reversible.compatible nt (fun _ _ => Iff.rfl) tu xy p
  rcases dc_ag_classify w a with oa|⟨r,ar⟩
  · have ao := (dc_am_is_zero w).mp oa
    have xo := dc_ap_equal w nt (dc_ap_compat w h am_refl am_refl ao) (dc_ap_zero w t)
    have zy := g.reversible.compatible nt xo (fun _ _ => Iff.rfl) xy (zero y).1
    have bc := g.single (zero b).1 ((dc_ag_rows w ao am_refl am_refl).mp ab)
    exact dc_ap_compat w (dc_ap_change w k zy) am_refl am_refl bc
  obtain ⟨i,ia⟩ := dc_ap_divide w h.1 k.1 (fun ao => (dc_am_is_zero w).mpr ao _ ar)
  have ri := dc_ad_axis w ia
  obtain ⟨u,ix,_⟩ := dc_am_total w ri x
  have yu := dc_ap_equal w nt k (dc_ap_linear w h ix ia)
  obtain ⟨j,ej⟩ := g.reversible.total e i
  have rj := dc_an_sum_axis w am_unit ri ej
  obtain ⟨v,jx,_⟩ := dc_am_total w rj x
  obtain ⟨d,ja,_⟩ := dc_am_total w rj a
  have xv := dc_ad_right w g ej am_one_left ix jx
  have ad := dc_ad_right w g ej am_one_left ia ja
  exact dc_ap_compat w (dc_ap_change w (dc_ap_linear w h jx ja) (same xv yu))
    am_refl am_refl (g.single ad ab)

theorem dc_ap_swap (w : dc_marked Q e o f M D P)
    (h : ap_value Q e o x y a) (s : am_star Q e o a b) : ap_value Q e o y x b := by
  have rb := dc_am_star_axis w (dc_am_star_rev w s)
  refine ⟨rb,?_⟩
  intro t u tx
  obtain ⟨i,ri,ti,_⟩ := dc_am_star_total w (dc_ad_axis w tx)
  obtain ⟨v,iy,_⟩ := dc_am_total w ri y
  obtain ⟨k,at',_⟩ := dc_am_total w h.1 t
  have eq : Q k e ↔ Q a i := dc_ar_right w ti at' (am_one_left (e := e))
  exact (dc_ar_sym w).trans ((dc_am_adjoint w ti tx iy).trans
    ((h.2 iy).trans (eq.symm.trans (((dc_am_character w h.1).mp s t k at').trans (dc_ar_sym w)))))

theorem dc_ap_coordinates (w : dc_marked Q e o f M D P)
    (s : IntrinsicSum Q a x z) (bf : am_mul Q e o b f x) (ra : Aligned Q e a) :
    ap_value Q e o z e a ∧ ap_value Q e o z f b := by
  refine ⟨⟨ra,?_⟩,⟨dc_ad_axis w bf,fun m => dc_av_second w s bf ra m⟩⟩
  intro t u te
  have rt := dc_ad_axis w te
  have ut := dc_am_congr w te (dc_am_one_right w rt) am_refl am_refl
  exact (rw_column w.1 ut).trans (dc_av_project w s bf ra rt)

theorem dc_ap_formula (w : dc_marked Q e o f M D P)
    (g : IntrinsicSum Q a x z) (bf : am_mul Q e o b f x)
    (h : IntrinsicSum Q c y t) (df : am_mul Q e o d f y)
    (ci : am_star Q e o c i) (dj : am_star Q e o d j)
    (ai : am_mul Q e o a i u) (bj : am_mul Q e o b j v)
    (uv : IntrinsicSum Q u v k) : ap_value Q e o z t k := by
  have co := dc_ap_coordinates w h df (dc_am_star_axis w ci)
  exact dc_ap_add w
    (dc_ap_linear w (dc_ap_swap w co.1 ci) (dc_am_one_right w (dc_ad_axis w ai)) ai)
    (dc_ap_linear w (dc_ap_swap w co.2 dj) bf bj) g uv

/- 9. Interchanging the two coordinates -/

/-- Interchange the coefficients of e and f. No choice of names for
    the coordinates or their images is required. -/
def ixc_swap (Q : X → X → Prop) (e o f x y : X) :=
  ∃ a b u v, am_mul Q e o a f u ∧ am_mul Q e o b f v ∧
    IntrinsicSum Q a v x ∧ IntrinsicSum Q b u y

theorem ixc_rev (s : ixc_swap Q e o f x y) : ixc_swap Q e o f y x := by
  obtain ⟨a,b,u,v,af,bf,h,k⟩ := s
  exact ⟨b,a,v,u,bf,af,k,h⟩

theorem ixc_total (w : dc_marked Q e o f M D P) (x : X) :
    ∃ y, ixc_swap Q e o f x y := by
  obtain ⟨a,b,v,ra,_,bf,s⟩ := dc_av_coordinates w x
  obtain ⟨u,af,_⟩ := dc_am_total w ra f
  obtain ⟨y,t⟩ := (dc_an_group w).reversible.total b u
  exact ⟨y,a,b,u,v,af,bf,s,t⟩

/-- Swapping both arguments reverses the order of the two summands
    in the comparison. No commutativity of multiplication is used. -/
theorem ixc_compare (w : dc_marked Q e o f M D P)
    (s : ixc_swap Q e o f x y) (t : ixc_swap Q e o f z r) :
    ∃ k, ap_value Q e o x z k ∧ ap_value Q e o y r k := by
  obtain ⟨a,b,u,v,af,bf,ax,by'⟩ := s
  obtain ⟨c,d,g,h,cf,df,cz,dr⟩ := t
  obtain ⟨i,_,ci,_⟩ := dc_am_star_total w (dc_ad_axis w cf)
  obtain ⟨j,_,dj,_⟩ := dc_am_star_total w (dc_ad_axis w df)
  obtain ⟨p,ai,_⟩ := dc_am_total w (dc_ad_axis w af) i
  obtain ⟨q,bj,_⟩ := dc_am_total w (dc_ad_axis w bf) j
  obtain ⟨k,pq⟩ := (dc_an_group w).reversible.total p q
  exact ⟨k,dc_ap_formula w ax bf cz df ci dj ai bj pq,
    dc_ap_formula w by' af dr cf dj ci bj ai (dc_an_swap w pq)⟩

theorem ixc_bridge (w : dc_marked Q e o f M D P) : Bridge Q Q (ixc_swap Q e o f) := by
  refine ⟨ixc_total w,fun x => ?_,?_⟩
  · obtain ⟨y,h⟩ := ixc_total w x
    exact ⟨y,ixc_rev h⟩
  intro x y u v xu yv
  obtain ⟨_,p,q⟩ := ixc_compare w xu yv
  exact (ap_contact p).trans (ap_contact q).symm

theorem ixc_twice (w : dc_marked Q e o f M D P)
    (xy : ixc_swap Q e o f x y) (yz : ixc_swap Q e o f y z) :
    SameRow Q x z :=
  (ir_push_row (ixc_bridge w) xy (ixc_rev yz)).mpr am_refl

theorem ixc_axis (w : dc_marked Q e o f M D P) (af : am_mul Q e o a f x) :
    ixc_swap Q e o f a x := by
  have g := dc_an_group w
  exact ⟨a,o,x,o,af,am_zero_left,(g.reversible.zero g.origin a).2,
    (g.reversible.zero g.origin x).1⟩

/-- Each paired motion acts on the two recovered coordinates in the
    same way. In particular the square commutes on all rows. -/
theorem ixc_commute (w : dc_marked Q e o f M D P)
    (p : sc_pair Q H J) (xy : ixc_swap Q e o f x y) (xz : H x z) (yt : H y t) :
    ixc_swap Q e o f z t := by
  obtain ⟨a,b,u,v,af,bf,s,r⟩ := xy
  obtain ⟨i,ei⟩ := p.1.1 e
  obtain ⟨c,ac⟩ := p.1.1 a
  obtain ⟨d,bd⟩ := p.1.1 b
  obtain ⟨g,ug⟩ := p.1.1 u
  obtain ⟨h,vh⟩ := p.1.1 v
  exact ⟨c,d,g,h,dc_am_compose w (am_of p ei ac) af (am_of p ei ug),
    dc_am_compose w (am_of p ei bd) bf (am_of p ei vh),
    dc_ag_linear w p ac vh xz s,dc_ag_linear w p bd ug yt r⟩

/-- One interchange supplies all required squares at once. -/
theorem ixc_restore (w : dc_marked Q e o f M D P) :
    rw_marked Q e o f M (ixc_swap Q e o f) P := by
  have ef := ixc_axis w (am_one_left (x := f))
  refine ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,ixc_bridge w,ixc_rev ef,w.2.2.2.2.2.2.1,
    w.2.2.2.2.2.2.2.1,?_⟩
  intro a ra
  rcases w.2.2.2.2.2.2.2.2 a ra with ao|⟨H,J,i,p,ei,ia,close,path⟩
  · exact .inl ao
  have q := dc_am_exact w p
  obtain ⟨v,fv⟩ := q.1.1 f
  exact .inr ⟨H,J,i,f,v,p,ei,ia,ef,ixc_commute w q ef ei fv,fv,close,path⟩

/- 10. Equivalence on the same contact relation -/

open Concise.ContactInput

/-- The two recovery steps precede any introduction of coordinates. -/
theorem ixc_frame (h : transverse Q) :
    ∃ e o f M D P, dc_marked Q e o f M D P := by
  obtain ⟨_,_,_,_,_,w⟩ := ixc_literal.mp h
  obtain ⟨_,_,s⟩ := il_turn w
  obtain ⟨_,_,_,_,r⟩ := dc_normalize s
  exact ⟨_,_,_,_,_,_,r⟩

/-- Recover the old witnesses along with an involution commuting
    with every paired motion. The same turn works in every square. -/
theorem ixc_select (h : transverse Q) :
    ∃ e o f M D P, rw_marked Q e o f M D P ∧ D e f ∧
      (∀ x y, D x y → D y x) ∧
      (∀ x y z, D x y → D y z → SameRow Q x z) ∧
      (∀ A B, sc_pair Q A B → ∀ x y z t, D x y → A x z → A y t → D z t) ∧
      (∀ x y z t, D x y → D z t →
        ∃ a, ap_value Q e o x z a ∧ ap_value Q e o y t a) := by
  obtain ⟨_,_,_,_,_,_,w⟩ := ixc_frame h
  exact ⟨_,_,_,_,_,_,ixc_restore w,ixc_axis w am_one_left,
    fun _ _ => ixc_rev,fun _ _ _ => ixc_twice w,fun _ _ p _ _ _ _ => ixc_commute w p,
    fun _ _ _ _ => ixc_compare w⟩

theorem ixc_rows (h : transverse Q) : rows Q := by
  obtain ⟨_,_,_,_,_,_,w⟩ := ixc_frame h
  exact rw_literal.mpr ⟨_,_,_,_,_,_,ixc_restore w⟩

theorem ixc_iff : transverse Q ↔ rows Q :=
  ⟨ixc_rows, fun h => ixc_weaken (un_weaken h)⟩

theorem ixc_previous : transverse Q ↔ unscaled Q :=
  ⟨fun h => un_weaken (ixc_rows h),ixc_weaken⟩

/- 11. Preservation of both readings -/

open Concise.ContactInput

theorem ixc_free (w : rw_marked Q e o f M D P) : il_at Q x ↔ ∃ y, Q x y := by
  constructor
  · rintro ⟨_,_,_,_,r⟩
    exact (pmx_contact r.1 (il_step r) r.2.2.2.1).1.imp fun _ h => r.1 _ _ h
  intro h
  obtain ⟨_,_,_,_,_,r⟩ := (un_free w).mpr h
  exact ⟨_,_,_,_,ixc_drop r⟩

/-- Retain an arbitrarily specified starting reference. -/
theorem ixc_pointed : il_at Q x ↔ un_at Q x := by
  constructor
  · intro s
    obtain ⟨_,_,_,_,_,_,w⟩ := ixc_frame (ixc_literal.mpr ⟨x,s⟩)
    exact (un_free (ixc_restore w)).mpr ((ixc_free (ixc_restore w)).mp s)
  rintro ⟨_,_,_,_,_,w⟩
  exact ⟨_,_,_,_,ixc_drop w⟩

theorem ixc_solution : rax_solution Q x K L ↔ transverse Q ∧
    (Q x x ∨ ∃ n u, (∀ t, ¬ Q u t) ∧ shiftBy Q x n u ∧ Q n x) ∧
    Concise.ContactInput.readings Q x K L := by
  apply un_solution.trans
  exact ⟨fun h => ⟨ixc_weaken h.1,h.2⟩,fun h => ⟨ixc_previous.mp h.1,h.2⟩⟩

/-- A contact-preserving interchange is self-adjoint on the recovered
    comparison. Here both arguments are points of the original table. -/
theorem ixc_preserve (w : dc_marked Q e o f M D P)
    (xu : ixc_swap Q e o f x u) (yv : ixc_swap Q e o f y v) :
    ap_value Q e o x y a ↔ ap_value Q e o u v a := by
  obtain ⟨_,h,k⟩ := ixc_compare w xu yv
  exact ⟨fun p => dc_ap_compat w k am_refl am_refl (dc_ap_unique w h p),
    fun p => dc_ap_compat w h am_refl am_refl (dc_ap_unique w k p)⟩

theorem ixc_adjoint (w : dc_marked Q e o f M D P)
    (xu : ixc_swap Q e o f x u) (yv : ixc_swap Q e o f y v) :
    ap_value Q e o u y a ↔ ap_value Q e o x v a :=
  ixc_preserve w (ixc_rev xu) yv

/-- The interchange acts on both inputs. Each output stays at its
    original scalar label, even for the reciprocal at its pole. -/
theorem ixc_invariant (w : dc_marked Q e o f M D P)
    (r : Concise.ContactInput.readings Q e K L)
    (xu : ixc_swap Q e o f x u) (yv : ixc_swap Q e o f y v) :
    (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z) := by
  obtain ⟨k,l⟩ := (tl_formula (ixc_restore w)).mp r
  constructor
  · apply (k x y z).trans
    refine Iff.trans ?_ (k u v z).symm
    exact ⟨fun ⟨a,h,g⟩ => ⟨a,(ixc_preserve w xu yv).mp h,g⟩,
      fun ⟨a,h,g⟩ => ⟨a,(ixc_preserve w xu yv).mpr h,g⟩⟩
  apply (l x y z).trans
  refine Iff.trans ?_ (l u v z).symm
  exact ⟨fun ⟨a,b,c,h,g⟩ => ⟨a,b,c,(ixc_preserve w xu yv).mp h,g⟩,
    fun ⟨a,b,c,h,g⟩ => ⟨a,b,c,(ixc_preserve w xu yv).mpr h,g⟩⟩

/- 12. Self-adjoint interchange and skew-adjoint quarter turn -/

open Concise.ContactInput

/-- Any scalar motion closes the two cyclic paths once the reference
    arithmetic has been derived. The output of the first path is the
    literal endpoint of the second one, even on repeated rows. -/
theorem ixc_path (w : rw_marked Q e o f M D P) (ri : Aligned Q e i)
    (p : sc_pair Q A B) (ea : A e a) :
    op_path (am_mul Q e o i) A B e a := by
  obtain ⟨b,be⟩ := p.2.1.2.1 e
  obtain ⟨c,bc,_⟩ := am_total w ri b
  obtain ⟨z,cz⟩ := p.1.1 c
  obtain ⟨d,da⟩ := p.2.1.2.1 a
  obtain ⟨r,br⟩ := p.1.1 b
  obtain ⟨s,is⟩ := p.1.1 i
  have dr := az_normal w p ea da be br
  have si := ah_reverse w ri (am_of (o := o) p ea is)
  have sb := am_compose w (am_of p ea is) bc (am_of p ea cz)
  have iz := am_total w ri r
  obtain ⟨u,iru,_⟩ := iz
  have su := am_compose w si (am_of p ea br) iru
  exact ⟨b,c,d,z,be,bc,cz,da,am_move w iru am_refl (am_rev dr)
    (am_congr w su sb am_refl am_refl)⟩

/-- The two mixed comparisons are opposites. This is skew-adjointness
    on the whole plane, with the sign given by intrinsic addition. -/
theorem ixc_skew (w : rw_marked Q e o f M D P) (ij : am_star Q e o i j)
    (neg : IntrinsicSum Q i j o) (xu : am_mul Q e o i x u) (yv : am_mul Q e o i y v)
    (p : ap_value Q e o u y a) (q : ap_value Q e o x v b) :
    IntrinsicSum Q a b o := by
  obtain ⟨k,h,_⟩ := ap_total w x y
  obtain ⟨r,ik,_⟩ := am_total w (am_star_axis w ij) k
  obtain ⟨s,jk,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) k
  have ar := ap_unique w p (ap_linear w h xu ik)
  have bs := ap_unique w q (ah_right w h ij yv (ah_reverse w h.1 jk))
  exact (ag_rows w ar bs am_refl).mpr (ad_right w (an_group w) neg ik jk am_zero_left)


/-- Multiplication by i preserves the full Hermitian comparison.
    The reversed scalar j is both its adjoint and its inverse. -/
theorem ixc_unitary (w : rw_marked Q e o f M D P) (ij : am_star Q e o i j)
    (ji : am_mul Q e o j i e) (xu : am_mul Q e o i x u) (yv : am_mul Q e o i y v) :
    ap_value Q e o x y a ↔ ap_value Q e o u v a := by
  obtain ⟨k,h,_⟩ := ap_total w x y
  obtain ⟨r,ik,_⟩ := am_total w (am_star_axis w ij) k
  have uy := ap_linear w h xu ik
  obtain ⟨t,jr,_⟩ := am_total w (ad_axis w ji) r
  have jk := am_move w jr am_refl am_refl (am_rev (am_assoc w ji ik am_one_left jr))
  have uv := ah_right w uy ij yv (ah_reverse w uy.1 jk)
  exact ⟨fun t => ap_compat w uv am_refl am_refl (ap_unique w h t),
    fun t => ap_compat w h am_refl am_refl (ap_unique w uv t)⟩

theorem ixc_values (w : rw_marked Q e o f M D P)
    (r : Concise.ContactInput.readings Q e K L)
    (eq : ∀ a, ap_value Q e o x y a ↔ ap_value Q e o u v a) :
    (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z) := by
  obtain ⟨k,l⟩ := (tl_formula w).mp r
  constructor
  · apply (k x y z).trans
    refine Iff.trans ?_ (k u v z).symm
    exact ⟨fun ⟨a,h,g⟩ => ⟨a,(eq _).mp h,g⟩,
      fun ⟨a,h,g⟩ => ⟨a,(eq _).mpr h,g⟩⟩
  apply (l x y z).trans
  refine Iff.trans ?_ (l u v z).symm
  exact ⟨fun ⟨a,b,c,h,g⟩ => ⟨a,b,c,(eq _).mp h,g⟩,
    fun ⟨a,b,c,h,g⟩ => ⟨a,b,c,(eq _).mpr h,g⟩⟩

/-- The same reconstructed datum admits the interchange as its turn
    and a skew-adjoint square root of negation as its fixed motion. -/
theorem ixc_operators (h : transverse Q) :
    ∃ e o f M D i n, let P := am_mul Q e o i
      rw_marked Q e o f M D P ∧ IntrinsicSum Q e n o ∧ P i n ∧
      D e f ∧ sc_pair Q P P ∧
      (∀ x y z, D x y → D y z → SameRow Q x z) ∧
      (∀ x y z, P x y → P y z → IntrinsicSum Q x z o) ∧
      (∀ A B, sc_pair Q A B → ∀ x y z t, D x y → A x z → A y t → D z t) ∧
      (∀ x y u v, D x u → D y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o u v a) ∧
      (∀ x y u v, P x u → P y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o u v a) ∧
      (∀ x y u v a, D x u → D y v →
        (ap_value Q e o u y a ↔ ap_value Q e o x v a)) ∧
      ∀ x y u v a b, P x u → P y v →
        ap_value Q e o u y a → ap_value Q e o x v b → IntrinsicSum Q a b o := by
  obtain ⟨e,o,f,M,D,P,m⟩ := ixc_frame h
  have w := ixc_restore m
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,p,ei,ii,nj,je,_,ne,ij,neg,_,_,ji,twice,_⟩ := an_quarter w en
  refine ⟨e,o,f,M,ixc_swap Q e o f,i,n,?_,en,ii,ixc_axis m am_one_left,
    p,fun _ _ _ => ixc_twice m,twice,fun _ _ h _ _ _ _ => ixc_commute m h,
    fun _ _ _ _ a b _ => ixc_preserve m a b,fun _ _ _ _ a b _ => ixc_unitary w ij ji a b,
    fun _ _ _ _ _ => ixc_adjoint m,fun _ _ _ _ _ _ => ixc_skew w ij neg⟩
  refine ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2.1,w.2.2.2.2.2.2.1,
    ⟨_,_,_,pmv_of p,ei,je,ne⟩,?_⟩
  intro a ra
  rcases w.2.2.2.2.2.2.2.2 a ra with ao|⟨H,J,t,u,v,g,et,ta,eu,tv,uv,close,_⟩
  · exact .inl ao
  exact .inr ⟨H,J,t,u,v,g,et,ta,eu,tv,uv,close,
    ixc_path w (p.1.aligned ei) (sc_double (am_exact w g)) ⟨t,et,ta⟩⟩

/- 13. Recording the recovery and its rules -/

open Concise.ContactInput

/-- One return carries the weaker datum, its reconstruction, the
    common symmetry of both readings, and the reading rule itself. -/
theorem ixc_return (h : transverse Q) :
    let R := tl_missing (translateAll Q)
    ∃ e o i n K L, rax_solution Q e K L ∧ Concise.ContactInput.readings Q e K L ∧
      Concise.ContactInput.readings R e K L ∧
      IntrinsicSum Q e n o ∧ am_mul Q e o i i n ∧
      pz_description Q e o i K L ∧ pz_description R e o i K L ∧
      ∀ T, pure_chain K L
        (transverse Q ∧ rows Q ∧ Equivalent Q R ∧ transverse R ∧
          (∀ x, (il_at Q x ↔ ∃ y, Q x y) ∧
            (rw_at Q x ↔ ap_value Q e o x x e) ∧
            (ro_positive Q e o x → (rw_at Q x ↔ SameRow Q x e))) ∧
          (∃ f M D, let P := am_mul Q e o i
            rw_marked Q e o f M D P ∧ D e f ∧ sc_pair Q P P ∧
            (∀ x y z, P x y → P y z → IntrinsicSum Q x z o) ∧
            (∀ x y u v a b, P x u → P y v →
              ap_value Q e o u y a → ap_value Q e o x v b → IntrinsicSum Q a b o) ∧
            (∀ x y u v a, P x u → P y v →
              (K x y a ↔ K u v a) ∧ (L x y a ↔ L u v a)) ∧
            (∀ x y z, D x y → D y z → SameRow Q x z) ∧
            (∀ A B, sc_pair Q A B → ∀ x y z t, D x y → A x z → A y t → D z t) ∧
            ∀ x y u v a, D x u → D y v →
              (ap_value Q e o u y a ↔ ap_value Q e o x v a) ∧
              (K x y a ↔ K u v a) ∧ (L x y a ↔ L u v a)) ∧
          (∀ a U V, rax_solution Q a U V →
            ∃ H, Bridge Q Q H ∧ H e a ∧
              ∀ x y z b c d, H x b → H y c → H z d →
                (K x y z ↔ U b c d) ∧ (L x y z ↔ V b c d)) ∧
          ∀ Z W, pure_chain K L Z W → (W ↔ Z)) T → T := by
  obtain ⟨e,o,f,M,D,i,n,w,en,ii,ef,p,d2,p2,comm,dd,pp,self,skew⟩ := ixc_operators h
  have raw := ixc_rows h
  obtain ⟨d,again,_⟩ := tl_repeat raw
  have r := tl_pair w
  have b := tl_again w d r
  have s := au_build w
  have t := rax_solution_iff.mpr s
  exact ⟨_,_,i,n,_,_,t,r,b,en,ii,pz_build w en ii r,
    pz_build (au_marked d w) ((d.sum _ _ _).mp en) (au_mul d ii) b,
    au_register _ ⟨h,raw,d,ixc_iff.mpr again,fun _ => ⟨ixc_free w,un_mark_norm w,un_positive w⟩,
      ⟨f,M,D,w,ef,p,p2,skew,fun _ _ _ _ _ xu yv => ixc_values w r (pp _ _ _ _ xu yv),
        d2,comm,fun _ _ _ _ _ xu yv =>
          ⟨self _ _ _ _ _ xu yv,ixc_values w r (dd _ _ _ _ xu yv)⟩⟩,
      fun _ _ _ => un_unique t,fun _ _ => au_chain_iff s⟩ X Q e _ _ s⟩

/-- Specialize the rule to the contact relation on which the solution
    is recorded. This equivalence retains the truth obligation for Z. -/
theorem ixc_record {Z : Prop} :
    (∃ e K L, rax_solution Q e K L ∧ pure_record K (pure_record L Z)) ↔
      transverse Q ∧ Z := by
  constructor
  · rintro ⟨e,K,L,s,h⟩
    exact ⟨(ixc_solution.mp s).1,(au_both (rax_solution_iff.mp s)).mp h⟩
  rintro ⟨h,z⟩
  obtain ⟨_,_,_,_,_,_,s,_⟩ := ixc_return h
  exact ⟨_,_,_,s,(au_both (rax_solution_iff.mp s)).mpr z⟩

/- 14. What fails with a blank transverse mark -/

/-- Remove just the requirement that the transverse row be nonblank. -/
def il_thin (Q : X → X → Prop) (e o f : X) (M P : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ rw_step Q e f M ∧ dc_grid Q e o P

/-- Three isolated loops and one blank row. -/
inductive ILPoint where
  | blank | first | second | third

def il_loops : ILPoint → ILPoint → Prop :=
  ILPoint.rec (motive := fun _ => ILPoint → Prop)
    (fun _ => False)
    (ILPoint.rec (motive := fun _ => Prop) False True False False)
    (ILPoint.rec (motive := fun _ => Prop) False False True False)
    (ILPoint.rec (motive := fun _ => Prop) False False False True)

def il_cycle : ILPoint → ILPoint
  | .blank => .blank
  | .first => .second
  | .second => .third
  | .third => .first

def il_swap : ILPoint → ILPoint
  | .blank => .first
  | .first => .blank
  | .second => .second
  | .third => .third

def il_graph (r : ILPoint → ILPoint) (x y : ILPoint) := r x = y

theorem il_loop_eq {x y : ILPoint} (xy : il_loops x y) : x = y := by
  cases x <;> cases y <;> first | rfl | exact False.elim xy

theorem il_label {x y : ILPoint} (r : SameRow il_loops x y) : x = y := by
  have split (u : ILPoint) : u = .blank ∨ il_loops u u := by
    cases u <;> first | exact .inl rfl | exact .inr True.intro
  rcases split x with bx | xx
  · rcases split y with by' | yy
    · exact bx.trans by'.symm
    exact il_loop_eq ((r y).mpr yy)
  exact (il_loop_eq ((r x).mp xx)).symm

/-- Every pair lies on a common axis. Distinct labels have no shared contact. -/
theorem il_radial (x y : ILPoint) : Radial il_loops x y := by
  have split : x = y ∨ ¬ il_loops x y := by
    cases x <;> cases y <;> first | exact .inl rfl | exact .inr (fun h => h)
  rcases split with eq|miss
  · exact .inl eq
  right
  rintro ⟨t,xt,yt⟩
  exact miss ((il_loop_eq yt).symm ▸ xt)

theorem il_shift4 : pmx_map il_loops (il_graph il_swap) := by
  refine ⟨fun x => ⟨_,rfl⟩,fun y => ⟨il_swap y,?_⟩,?_⟩
  · cases y <;> rfl
  rintro k x y _ _ _ rfl rfl s
  obtain rfl := il_label (x := x) (y := y) (fun t => s t (il_radial k t))
  exact fun _ _ => Iff.rfl

theorem il_split4 : rw_step il_loops .first .blank (il_graph il_swap) := by
  rintro x _ rfl
  cases x
  · exact .inl ⟨.first,il_radial _ _,True.intro⟩
  · exact .inr ⟨True.intro,.inl (rw_align (il_radial _ _))⟩
  · exact .inl ⟨.second,il_radial _ _,True.intro⟩
  · exact .inl ⟨.third,il_radial _ _,True.intro⟩

theorem il_pair4 : pmv_pair il_loops (il_graph il_cycle) (il_graph il_cycle) := by
  have motion : LineMotion il_loops (il_graph il_cycle) := by
    refine ⟨fun x => ⟨_,rfl⟩,fun y => ⟨il_cycle (il_cycle y),?_⟩,
      fun _ _ => ⟨fun _ => rw_align (il_radial _ _),fun _ => rw_align (il_radial _ _)⟩⟩
    cases y <;> rfl
  refine ⟨motion,motion,?_⟩
  rintro x y _ _ rfl rfl xy
  obtain rfl := il_loop_eq xy
  cases x <;> exact xy

/-- The two-step paths use the identity, the inverse cycle and the
    forward cycle respectively. Both paths in each test end at second. -/
theorem il_grid4 : dc_grid il_loops .first .blank (il_graph il_cycle) := by
  refine ⟨⟨_,.second,.third,il_pair4,rfl,rfl,fun row => (row .second).mp True.intro⟩,?_⟩
  intro a _
  cases a
  · exact .inl am_refl
  · exact .inr ⟨_,_,.first,pmv_of (sc_refl il_loops),rfl,rfl,
      .first,.second,.first,.second,⟨.first,rfl,rfl⟩,rfl,
      ⟨.second,rfl,rfl⟩,⟨.first,rfl,rfl⟩,rfl⟩
  · have inv := pmv_join il_pair4 il_pair4
    exact .inr ⟨_,_,.third,inv,⟨.second,rfl,rfl⟩,⟨.first,rfl,rfl⟩,
      .third,.first,.first,.second,
      ⟨.second,⟨.first,rfl,rfl⟩,⟨.third,rfl,rfl⟩⟩,rfl,
      ⟨.third,⟨.second,rfl,rfl⟩,⟨.first,rfl,rfl⟩⟩,
      ⟨.third,⟨.second,rfl,rfl⟩,⟨.first,rfl,rfl⟩⟩,rfl⟩
  · exact .inr ⟨_,_,.second,il_pair4,rfl,rfl,
      .second,.third,.first,.second,⟨.third,rfl,rfl⟩,rfl,
      ⟨.first,rfl,rfl⟩,⟨.second,rfl,rfl⟩,rfl⟩

/-- A blank transverse point permits collapse to a single direction.
    No choice of marks on the same table repairs the lost condition. -/
theorem il_counter : ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (M P : X → X → Prop),
    il_thin Q e o f M P ∧ ¬ ∃ a, il_at Q a := by
  refine ⟨ILPoint,il_loops,.first,.blank,.blank,il_graph il_swap,il_graph il_cycle,
    ⟨?_,il_shift4,rfl,fun _ _ h => h,il_split4,il_grid4⟩,?_⟩
  · intro x y h
    obtain rfl := il_loop_eq h
    exact h
  rintro ⟨_,_,_,_,_,w⟩
  exact il_outside w (fun y => rw_align (il_radial _ y))

/- 15. Two realizations and the failure of the unrestricted test -/

open Concise.ContactInput

/-- A concrete failure of the whole reconstruction after deleting
    the nonblank condition. Even changing all five witnesses fails. -/
theorem ixc_failure :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (M P : X → X → Prop),
      il_thin Q e o f M P ∧ ¬ transverse Q ∧ ¬ ∃ a K L, rax_solution Q a K L := by
  obtain ⟨X,Q,e,o,f,M,P,h,bad⟩ := il_counter
  have no := fun w => bad (ixc_literal.mp w)
  exact ⟨X,Q,e,o,f,M,P,h,no,fun ⟨_,_,_,s⟩ => no (ixc_solution.mp s).1⟩

/-- The datum, its recovery, and the equivalence between the old and
    new tests are recorded together in two concrete solutions. -/
theorem ixc_examples :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e : X) (i : Y) (K L : X → X → X → Prop) (U V : Y → Y → Y → Prop),
      transverse Q ∧ transverse R ∧ rax_solution Q e K L ∧ rax_solution R i U V ∧
      ¬ ty_twice Q e K ∧ ty_twice R i U ∧
      pure_record K (pure_record L (transverse Q ∧ rows Q ∧ (transverse Q ↔ rows Q))) ∧
      pure_record U (pure_record V (transverse R ∧ rows R ∧ (transverse R ↔ rows R))) := by
  obtain ⟨X,Y,Q,R,e,_,i,_,K,L,U,V,q,r,s,t,_,_,miss,hit,_⟩ := un_examples
  have a := ixc_weaken q
  have b := ixc_weaken r
  exact ⟨X,Y,Q,R,e,i,K,L,U,V,a,b,s,t,miss,hit,
    (au_both (rax_solution_iff.mp s)).mpr ⟨a,ixc_rows a,ixc_iff⟩,
    (au_both (rax_solution_iff.mp t)).mpr ⟨b,ixc_rows b,ixc_iff⟩⟩

#print axioms dc_erase
#print axioms dc_forget
#print axioms dc_ra_step
#print axioms dc_ra_axis
#print axioms dc_ra_origin
#print axioms dc_ra_joint
#print axioms dc_am_exact
#print axioms dc_am_one_live
#print axioms dc_am_both
#print axioms dc_am_congr
#print axioms dc_am_move
#print axioms dc_am_one_right
#print axioms dc_am_total
#print axioms dc_am_null
#print axioms dc_am_is_zero
#print axioms dc_am_fixed_zero
#print axioms dc_am_closed
#print axioms dc_am_zero
#print axioms dc_am_zero_right
#print axioms dc_am_compose
#print axioms dc_am_cancel
#print axioms dc_am_reverse
#print axioms dc_am_inverse_iff
#print axioms dc_am_inverse
#print axioms dc_am_star_rev
#print axioms dc_am_star_axis
#print axioms dc_am_star_congr
#print axioms dc_am_star_total
#print axioms dc_am_star_move
#print axioms dc_am_adjoint
#print axioms dc_am_character
#print axioms dc_am_anti
#print axioms dc_rs_step
#print axioms dc_rs_active
#print axioms dc_rs_back
#print axioms dc_rs_line
#print axioms dc_rs_turns
#print axioms dc_rs_pair
#print axioms dc_rs_move
#print axioms dc_rs_aligned
#print axioms dc_rs_spread
#print axioms dc_rs_rigid
#print axioms dc_rs_normal
#print axioms dc_rs_reflect
#print axioms dc_rsl_nf
#print axioms dc_rsl_orbit
#print axioms dc_rsl_reverse
#print axioms dc_rsl_perp
#print axioms dc_rsl_test
#print axioms dc_rsl_move
#print axioms dc_rsl_join
#print axioms dc_rsl_reverse_line
#print axioms dc_rsl_detect
#print axioms dc_rsl_meet
#print axioms dc_rsl_fixed
#print axioms dc_rsl_slide
#print axioms dc_rsl_unit
#print axioms dc_rsl_axis
#print axioms dc_rsl_begin
#print axioms dc_ra_slides
#print axioms dc_af_orbit
#print axioms dc_af_change
#print axioms dc_af_back
#print axioms dc_af_shorten
#print axioms dc_af_separate
#print axioms dc_af_foot
#print axioms dc_af_live
#print axioms dc_af_cross
#print axioms dc_af_partner
#print axioms dc_ra_four
#print axioms dc_ag_rows
#print axioms dc_ag_group
#print axioms dc_ag_classify
#print axioms dc_ag_linear
#print axioms dc_ag_distrib
#print axioms dc_ad_aligned
#print axioms dc_ad_spread
#print axioms dc_ad_rigid
#print axioms dc_ad_agree
#print axioms dc_ad_axis
#print axioms dc_ad_compare
#print axioms dc_ad_right
#print axioms dc_rt_incoming
#print axioms dc_rt_contact
#print axioms dc_rt_return
#print axioms dc_rt_free
#print axioms dc_rt_loop
#print axioms dc_rt_cycle
#print axioms dc_an_group
#print axioms dc_an_swap
#print axioms dc_an_unique
#print axioms dc_an_axis
#print axioms dc_an_left
#print axioms dc_an_right
#print axioms dc_an_order_two
#print axioms dc_an_contact
#print axioms dc_an_bridge
#print axioms dc_an_sum_axis
#print axioms dc_ar_sym
#print axioms dc_ar_roll
#print axioms dc_ar_rotate
#print axioms dc_ar_right
#print axioms dc_raw
#print axioms dc_at
#print axioms dc_closed
#print axioms dc_marked
#print axioms dc_live
#print axioms dc_reflection
#print axioms dc_outside
#print axioms dc_excluded
#print axioms dc_step
#print axioms dc_raw_axis
#print axioms dc_origin
#print axioms dc_faithful
#print axioms dc_cyclic
#print axioms dc_raw_exact
#print axioms dc_raw_phase
#print axioms dc_cross
#print axioms dc_outer
#print axioms dc_middle
#print axioms dc_square
#print axioms dc_raw_root
#print axioms dc_central
#print axioms dc_normal
#print axioms dc_incoming
#print axioms dc_other
#print axioms dc_paths
#print axioms dc_period
#print axioms il_thin
#print axioms ILPoint
#print axioms il_loops
#print axioms il_cycle
#print axioms il_swap
#print axioms il_graph
#print axioms il_loop_eq
#print axioms il_label
#print axioms il_radial
#print axioms il_shift4
#print axioms il_split4
#print axioms il_pair4
#print axioms il_grid4
#print axioms il_counter
#print axioms dc_ap_sep
#print axioms dc_ap_unique
#print axioms dc_ap_compat
#print axioms dc_ap_zero
#print axioms dc_ap_null
#print axioms dc_ap_equal
#print axioms dc_ap_change
#print axioms dc_ap_linear
#print axioms dc_ap_divide
#print axioms dc_ap_add
#print axioms dc_ap_swap
#print axioms dc_ap_coordinates
#print axioms dc_ap_formula
#print axioms ixc_literal
#print axioms ixc_drop
#print axioms ixc_weaken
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
#print axioms ixc_failure
#print axioms ixc_examples
#print axioms dc_grid_at
#print axioms dc_shift_step
#print axioms dc_move_shift
#print axioms dc_normalize
#print axioms ixc_path
#print axioms ixc_skew
#print axioms ixc_unitary
#print axioms ixc_values
#print axioms ixc_operators
#print axioms ixc_return
#print axioms ixc_record
#print axioms ixc_frame
#print axioms ixc_select
#print axioms ixc_rows
#print axioms ixc_iff
#print axioms ixc_previous
#print axioms ixc_swap
#print axioms ixc_rev
#print axioms ixc_total
#print axioms ixc_compare
#print axioms ixc_bridge
#print axioms ixc_twice
#print axioms ixc_axis
#print axioms ixc_commute
#print axioms ixc_restore
#print axioms ixc_free
#print axioms ixc_pointed
#print axioms ixc_solution
#print axioms ixc_preserve
#print axioms ixc_adjoint
#print axioms ixc_invariant
#print axioms il_active
#print axioms il_contact
#print axioms il_reverse
#print axioms il_predecessor
#print axioms il_rotate
#print axioms il_turn
#print axioms dc_av_aligned
#print axioms dc_av_unique
#print axioms dc_av_anchor
#print axioms dc_av_unit
#print axioms dc_av_contact
#print axioms dc_av_cover
#print axioms dc_av_read
#print axioms dc_av_test
#print axioms dc_av_project
#print axioms dc_av_second
#print axioms dc_av_coordinates
#print axioms dc_av_separate
#print axioms dc_av_same

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

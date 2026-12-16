import ReturnRowRead
import ReturnRowLiteral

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

theorem ra_step (w : rw_marked Q e o f M D P) : pmx_step Q e o M := by
  obtain ⟨_,m,oe,_,_,_,s,_⟩ := w
  exact ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩

theorem ra_axis (w : rw_marked Q e o f M D P) (ax : Aligned Q e a) :
    SameRow Q a o ∨ ∃ H J, sc_pair Q H J ∧ H e a := by
  rcases rw_axes w.2.2.2.2.2.2.2 ax with ox|⟨H,J,p,ea⟩
  · exact .inl (fun t => (ox t).symm)
  exact .inr ⟨H,J,rw_reflection ⟨o,f,M,D,P,w⟩ _ _ p,ea⟩

theorem ra_part (w : rw_marked Q e o f M D P) (xu : M x u) (xe : Q x e) :
    Aligned Q e x ∨ ∃ t a V, Radial Q f t ∧ Q u t ∧ Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  have off := ((pmx_contact w.1 (ra_step w) w.2.2.2.1).2 _ _ xu).mp xe
  exact ((w.2.2.2.2.2.2.1 _ _ xu).resolve_left (fun ⟨t,rt,ut⟩ => off t rt ut)).2

theorem ra_local (w : rw_marked Q e o f M D P) :
    ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  intro x xe
  obtain ⟨u,xu⟩ := w.2.1.1 x
  rcases ra_part w xu xe with rx|⟨_,a,V,_,_,v,xa,ra⟩
  · exact ⟨x,Eq,⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
      by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,rx⟩
  exact ⟨a,V,v,xa,ra⟩

theorem ra_pin (w : rw_marked Q e o f M D P) (xu : M x u) (eu : sx_quiet Q e u)
    (fu : sx_quiet Q f u) : Aligned Q e x :=
  (ra_part w xu (((pmx_contact w.1 (ra_step w) w.2.2.2.1).2 _ _ xu).mpr eu)).resolve_right
    (fun ⟨t,_,_,rt,ut,_⟩ => fu t rt ut)

theorem ra_joint (w : rw_marked Q e o f M D P) :
    ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
  intro x y ex fx ey fy
  obtain ⟨i,ix⟩ := w.2.1.2.1 x
  obtain ⟨j,jy⟩ := w.2.1.2.1 y
  have contact := (pmx_contact w.1 (ra_step w) w.2.2.2.1).2
  exact pmx_row w.1 w.2.1 ix jy (rw_touch w.2.2.2.2.2.2.2
    (ra_pin w ix ex fx) (ra_pin w jy ey fy)
    ((contact _ _ ix).mpr ex) ((contact _ _ jy).mpr ey))

theorem ra_miss (w : rw_marked Q e o f M D P) : ¬ ∃ k, Q e k ∧ Q o k := by
  rintro ⟨k,ek,ok⟩
  apply pmx_fixed w.1 (ra_step w) (ra_local w) w.2.2.2.1 (ra_joint w) _ (rw_moving w)
  intro a ra
  apply (ra_axis w (rw_align ra)).resolve_left
  intro ao
  obtain rfl := ra.resolve_right fun h => h ⟨k,ek,(ao k).mpr ok⟩
  exact rw_excluded w (sc_refl Q) rfl ao

theorem ra_fixed (w : rw_marked Q e o f M D P) : rb_still Q o := by
  intro A B p z oz
  have al := (p.1.2.2 oz e).mp (rw_align (.inr (ra_miss w)))
  rcases ra_axis w al with zo|⟨_,_,h,ez⟩
  · exact fun k => (zo k).symm
  exact (rw_excluded w (sc_join h (rb_shift_back p)) ⟨z,ez,oz⟩ (fun _ => Iff.rfl)).elim

theorem ra_alone (w : rw_marked Q e o f M D P) (ox : Q o x) : SameRow Q x o := by
  have stop := rb_still_next w.1 (ra_fixed w) ox
  have rx : Radial Q e x := by
    right
    rintro ⟨k,ek,xk⟩
    exact rw_moving w (rb_still_next w.1 (rb_still_next w.1 stop xk) (w.1 _ _ ek))
  rcases ra_axis w (rw_align rx) with row|⟨_,_,p,ex⟩
  · exact row
  have row := stop _ _ (rb_shift_back p) e ex
  obtain ⟨b,be⟩ := (pmx_contact w.1 (ra_step w) w.2.2.2.1).1
  obtain rfl := rx.resolve_right fun h => h ⟨b,w.1 _ _ be,(row b).mpr (w.1 _ _ be)⟩
  exact (rw_moving w stop).elim

/-- A loop at the exception would force the forward shift to send
    neighbors of one contact into its row. This forces the transverse
    mark onto the reference axis, contradicting its quiet readings. -/
theorem ra_origin (w : rw_marked Q e o f M D P) : Origin Q o := by
  have step := ra_step w
  have q := w.2.2.2.1
  have sym := w.1
  intro r h
  have oo : Q o o := (ra_alone w h o).mp (sym _ _ h)
  have fo : ¬ SameRow Q f o := fun row => q o (.inr (ra_miss w)) ((row o).mpr oo)
  have oe : ¬ Q o e := fun hit => rw_excluded w (sc_refl Q) rfl (ra_alone w hit)
  obtain ⟨t,rt,et⟩ := (step.2.2 _ _ step.2.1).resolve_left oe
  obtain ⟨_,_,p,pt⟩ := (ra_axis w (rw_align rt)).resolve_left
    (fun row => oe ((row e).mp (sym _ _ et)))
  have out : ¬ Aligned Q e f := by
    intro ef
    obtain ⟨_,_,m,ef'⟩ := (ra_axis w ef).resolve_left fo
    exact oc_quiet sym (rb_shift_back m) ef' q t rt et
  obtain ⟨v,tv⟩ := step.1.1 t
  have vo : ¬ SameRow Q v o := fun row => ((pmx_contact sym step q).2 _ _ tv).mp (sym _ _ et)
    o (.inr (ra_miss w)) ((row o).mpr oo)
  have live {i u} (iu : M i u) (uo : SameRow Q u o) (io : SameRow Q i o) : False :=
    oe (sym _ _ ((pmx_row sym step.1 iu step.2.1 io o).mp ((uo o).mpr oo)))
  have spread {i j u v k} (iv : M i v) (vo : SameRow Q v o)
      (ju : M j u) (ik : Q i k) (jk : Q j k) : SameRow Q u o := by
    have ko : Radial Q k o := by
      right
      rintro ⟨s,ks,os⟩
      have kEq := ra_alone w ((ra_alone w os k).mp (sym _ _ ks))
      exact live iv vo (ra_alone w ((kEq i).mp (sym _ _ ik)))
    have same := step.1.2.2 (fun z => z i (sym _ _ ik)) iv ju (rb_shift_meet sym ik jk)
    exact ra_alone w (sym _ _ ((same _ ko).mp ((vo o).mpr oo)))
  obtain ⟨x,xo⟩ := step.1.2.1 o
  have idO : SameRow Q o o := fun _ => Iff.rfl
  have tx : Aligned Q t x :=
    rw_align (.inr fun ⟨k,tk,xk⟩ => vo (spread xo idO tv xk tk))
  have ex := total_aligned_flip ((p.1.2.2 pt x).mpr (total_aligned_flip tx))
  obtain ⟨_,_,l,px⟩ := (ra_axis w ex).resolve_left (live xo idO)
  obtain ⟨u,fu⟩ := step.1.1 f
  have uo : ¬ SameRow Q u o := fun row => out (total_aligned_flip ((p.1.2.2 pt f).mpr
    (rw_align (.inr fun ⟨k,fk,tk⟩ => vo (spread fu row tv fk tk)))))
  exact out (total_aligned_flip ((l.1.2.2 px f).mpr
    (rw_align (.inr fun ⟨k,fk,xk⟩ => uo (spread xo idO fu xk fk)))))

#print axioms ra_step
#print axioms ra_axis
#print axioms ra_part
#print axioms ra_local
#print axioms ra_pin
#print axioms ra_joint
#print axioms ra_miss
#print axioms ra_fixed
#print axioms ra_alone
#print axioms ra_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

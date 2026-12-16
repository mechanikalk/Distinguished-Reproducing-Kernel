import ReturnBasisMotion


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

/-- If every radial point were reachable from the reference by a
    paired motion, the addressed turn would eliminate every transverse point. -/
theorem rb_exception (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x) :
    Radial Q e o ∧ e≠o ∧ ¬ ∃ M N, sc_pair Q M N ∧ M e o := by
  have turn := rb_selected h
  have sym := h.1
  have sh := h.2.1
  have loc := h.2.2.1
  have ne := rb_shift_live sym sh
  have active : ¬ sx_quiet Q e e := by
    intro off
    obtain ⟨M,a,m,ao,ae,oe,one⟩ := sh
    exact off e (.inl rfl) ((rb_shift_row sym m (one e off) oe).mp
      ((rb_shift_row sym m (one e off) ao).mp ae))
  have lost : ¬ ∀ a, Radial Q e a → ∃ M N, sc_pair Q M N ∧ M e a := by
    intro all
    apply moves
    apply rb_transverse h
    intro f quiet
    obtain ⟨y,D,d,fy,ey,u,a,ue,ra,same⟩ := turn f
    obtain ⟨r,rr,ry⟩ := ey
    obtain ⟨M,N,m,mer⟩ := all r rr
    obtain ⟨v,uv⟩ := m.1.1 u
    have qu : sx_quiet Q e u := by
      intro t rt ut
      obtain ⟨s,rs,vs⟩ := (rb_contact_move (e:=e) sym m uv).mp ⟨t,rt,ut⟩
      obtain ⟨w,sw⟩ := d.1 s
      obtain ⟨k,ek,wk⟩ := (d.2.2 sw ue M N m).mp ⟨v,uv,sym _ _ vs⟩
      have wy := sym _ _ ((ry w).mp ((sc_row m ek mer w).mp (sym _ _ wk)))
      obtain ⟨j,fj,sj⟩ := (d.2.2 sw fy Eq Eq (sc_refl Q)).mpr ⟨y,rfl,wy⟩
      exact quiet s rs (sym _ _ (fj.symm ▸ sj))
    obtain ⟨H,J,p,ea⟩ := all a ra
    apply active
    intro t rt et
    obtain ⟨b,rb,ab⟩ := (rb_contact_move (e:=e) sym p ea).mp ⟨t,rt,et⟩
    exact qu b rb ((same b rb).mpr ab)
  have miss : ¬ ∃ M N, sc_pair Q M N ∧ M e o := by
    intro po
    apply lost
    intro x rx
    exact (rb_shift_partner ne loc rx).elim (fun eq => eq.symm ▸ po) id
  have neq : e≠o := fun eq => miss ⟨_,_,sc_refl Q,eq⟩
  refine ⟨.inr ?_,neq,miss⟩
  intro shared
  apply lost
  intro x rx
  exact (rb_shift_partner ne loc rx).resolve_left fun eq =>
    (rx.resolve_left (fun h => neq (h.trans eq))) (eq.symm ▸ shared)

theorem rb_unique_still (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x) :
    ∀ x, rb_still Q x ↔ x=o := by
  have ne := rb_shift_live h.1 h.2.1
  have loc := h.2.2.1
  obtain ⟨ro,neq,lost⟩ := rb_exception h moves
  intro x
  constructor
  · intro fixed
    have rx : Radial Q e x := by
      right
      rintro ⟨t,et,xt⟩
      exact moves (rb_uniform h (rb_still_next h.1 (rb_still_next h.1 fixed xt) (h.1 _ _ et)))
    rcases rb_shift_partner ne loc rx with eq|⟨_,_,p,ex⟩
    · exact eq
    have row := fixed _ _ (rb_shift_back p) e ex
    have eq := rx.resolve_right (fun miss => ne fun t et => miss ⟨t,et,(row _).mpr et⟩)
    exact (moves (rb_uniform h (eq.symm ▸ fixed))).elim
  rintro rfl
  exact rb_still_mark ne neq loc ro lost

#print axioms rb_exception
#print axioms rb_unique_still
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

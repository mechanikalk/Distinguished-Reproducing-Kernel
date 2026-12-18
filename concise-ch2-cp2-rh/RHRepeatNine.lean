import RHRepeatNext
import RHNineClosure
import RHExchange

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


open Nine

/-- In the example, opposite readings of a cell in either table
    always name the same point on the reference line. -/
theorem repeat_nine_opposite {u v : Pt}
    (pair : Contact.Opposite (table false) (table true) u v) :
    ∃ a, u=axis a ∧ v=axis a := by
  have diag (s : Bool) (x y : Pt) (h : table s x y u) (j : table s y x v) :
      ∃ a, u=axis a ∧ v=axis a := by
    have eq : entry s y x = entry s x y :=
      congrArg (fun d => axis (plus F.p (signed s d))) (dot_comm y x)
    exact ⟨_,h,j.trans eq⟩
  obtain ⟨x,y,⟨h,j⟩|⟨h,j⟩⟩ := pair
  · exact diag false x y h j
  exact diag true x y h j

/-- The earlier return rule fails even with free choice of the face
    and independent output orders. The first face alone detects it. -/
theorem repeat_nine_reject : ¬ Contact.Return (table false) (table true) := by
  intro run
  obtain ⟨u,v,pair,⟨z,h,k⟩,_⟩ := run I (axis .m) ⟨O,I,.inl rfl⟩ ⟨I,I,.inl rfl⟩
  obtain ⟨a,rfl,rfl⟩ := repeat_nine_opposite pair
  have hz : z=O := h
  subst z
  have bad := (entry_contact false (axis a) (axis a)).mp (k.elim id id)
  revert bad
  cases a <;> decide

theorem repeat_nine_raw : ¬ Contact.Reproduce (Links (table true)) I := by
  have pin : DistinctAxis (Links (table true)) I :=
    fun _ row => nine_row.mp (calibration_row.mpr row)
  exact fun run => nine_no_axis true (repeat_axis (fun _ _ => nine_swap)
    (nine_link.mpr rfl) (nine_origin true) pin run)


/-- Starting with the constant row adds exactly one new label,
    after which the stage is fixed. -/
theorem repeat_nine_stop (n : Nat) (u : Pt) :
    Contact.Stage (table false) (table true) (Nat.succ n) u ↔
      u=I ∨ u=axis .m := by
  have reach (m : Nat) (hi : Contact.Stage (table false) (table true) m I) :
      Contact.Stage (table false) (table true) (Nat.succ m) I ∧
      Contact.Stage (table false) (table true) (Nat.succ m) (axis .m) :=
    ⟨⟨I,I,I,hi,hi,⟨O,O,.inl ⟨rfl,rfl⟩⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩,
      ⟨I,I,axis .m,hi,hi,⟨I,I,.inl ⟨rfl,rfl⟩⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩⟩
  have start : Contact.Stage (table false) (table true) 0 I := ⟨O,fun _ => rfl⟩
  have all (m : Nat) : Contact.Stage (table false) (table true) m I := by
    induction m with
    | zero => exact start
    | succ m h => exact (reach m h).1
  constructor
  · induction n generalizing u with
    | zero =>
      rintro ⟨x,y,v,hx,hy,p,⟨r,xy,uv⟩,_⟩
      obtain rfl := nine_unit.mp hx
      obtain rfl := nine_unit.mp hy
      obtain ⟨a,rfl,rfl⟩ := repeat_nine_opposite p
      have eq : entry false I I = entry false (axis a) (axis a) := xy.symm.trans uv
      revert eq
      cases a <;> decide
    | succ n step =>
      rintro ⟨x,y,v,hx,hy,p,⟨r,xy,uv⟩,_⟩
      obtain ⟨a,rfl,rfl⟩ := repeat_nine_opposite p
      have eq : entry false x y = entry false (axis a) (axis a) := xy.symm.trans uv
      rcases step x hx with rfl|rfl <;> rcases step y hy with rfl|rfl <;>
        revert eq <;> cases a <;> decide
  rintro (rfl|rfl)
  · exact (reach n (all n)).1
  exact (reach n (all n)).2

theorem repeat_nine_ready (s : Bool) : pure_record_ready (table s) I :=
  ⟨O,nine_origin s,constant_iff.mpr ⟨rfl,rfl⟩,entry s I I,rfl⟩

/-- Even recording the entire proved characterization does not
    force the stronger rule about relationships among labels. -/
theorem repeat_nine_record :
    hs_member (table false) (table true)
      ((∀ s x y z, RecoverFirst (table s) x y z ↔ table false x y z) ∧
       (∀ s x y z, RecoverSecond (table s) x y z ↔ table true x y z) ∧
       (∀ s e, FrameUnit (Links (table s)) e) ∧
       ¬ Contact.Reproduce (Links (table true)) I ∧
       ¬ Contact.Return (table false) (table true) ∧
       ∀ n u, Contact.Stage (table false) (table true) (Nat.succ n) u ↔ u=I ∨ u=axis .m) :=
  exchange_record (repeat_nine_ready false) (repeat_nine_ready true) _
    ⟨fun s => (nine_exact s).1,fun s => (nine_exact s).2,nine_frame_unit,
      repeat_nine_raw,repeat_nine_reject,repeat_nine_stop⟩

#print axioms repeat_nine_opposite
#print axioms repeat_nine_reject
#print axioms repeat_nine_raw
#print axioms repeat_nine_stop
#print axioms repeat_nine_ready
#print axioms repeat_nine_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

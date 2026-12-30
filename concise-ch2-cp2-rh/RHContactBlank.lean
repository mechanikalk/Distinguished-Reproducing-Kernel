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

/-- A full directional reading functions as a neutral point for every
    compatible total comparison. Either position in a cell can carry it. -/
theorem contact_neutral {T : X → X → X → Prop}
    (full : CalFull (Contact.Agree Q) o)
    (probe : CalProbe (CalAxis (Contact.Agree Q)) (Contact.Agree Q) T) (i t : X) :
    CalPartner (CalAxis (Contact.Agree Q)) (Contact.Agree Q) i o o t i ∧
    CalPartner (CalAxis (Contact.Agree Q)) (Contact.Agree Q) i o t o i := by
  have blank : CalBlank (CalAxis (Contact.Agree Q)) o :=
    fun k => .inr (fun u v h => full u v h k)
  have move (k x : X) : CalMove (Contact.Agree Q) o k x x :=
    fun _ _ _ => Iff.rfl
  have free (x y : X) : CalMove (Contact.Agree Q) o o x y :=
    fun ne => (ne (fun _ _ _ => Iff.rfl)).elim
  have mul : CalMul (CalAxis (Contact.Agree Q)) (Contact.Agree Q) i o i i i := by
    refine ⟨Eq,fun p => ⟨p,rfl⟩,?_,rfl,rfl,rfl⟩
    rintro k p q r s _ rfl rfl h
    exact h
  have shift : CalShift (CalAxis (Contact.Agree Q)) (Contact.Agree Q) i o o i :=
    ⟨i,i,⟨T,probe,(probe.2.1 blank i).2⟩,mul,mul⟩
  have add : CalAdd (CalAxis (Contact.Agree Q)) (Contact.Agree Q) o o o :=
    ⟨T,probe,(probe.2.1 blank o).1⟩
  exact ⟨⟨o,o,i,⟨.inl full,o,o,o,move i o,free i o,move o o,free o t,move t o⟩,
    add,shift,.inr mul⟩,⟨o,o,i,⟨.inl full,o,o,o,move i o,free i o,move o o,move o o,free o t⟩,
    add,shift,.inr mul⟩⟩

/-- The final comparison in re-evaluation permits every name of the
    first input row. No symmetry of table entries is required. -/
theorem contact_replace (eq : ∀ x y z, RecoverSecond L x y z ↔ L x y z)
    (row : SameRow (Links L) x u) (h : L x y z) : L u y z := by
  obtain ⟨i,unit,o,full,a,b,c,⟨axis,q,t,p,aq,it,qp,ty,px⟩,add,shift,inv⟩ :=
    (eq _ _ _).mpr h
  apply (eq _ _ _).mp
  exact ⟨i,unit,o,full,a,b,c,⟨axis,q,t,p,aq,it,qp,ty,
    fun ne k hk => (px ne k hk).trans (row k)⟩,add,shift,inv⟩

/-- A contact at the neutral point would make a constant row also
    constant at its own value. This violates perpendicularity. -/
theorem contact_clear (eq : ∀ x y z, RecoverSecond L x y z ↔ L x y z)
    (single : ∀ {x y u v}, L x y u → L x y v → SameRow (Links L) u v)
    (rot : hs_perp_motion (Links L) R)
    (neutral : ∀ t, L o t i ∧ L t o i) : Origin (Links L) o := by
  have reject {x y : X} (h : L x y i) : ¬ KernelEdges L x y := by
    rintro ⟨a,b,xy,ab⟩
    have ai := single xy h
    have ib := single (neutral a).2 (ab o)
    have bb : ConstantRow L b b := fun t =>
      contact_replace eq (fun k => (ai k).trans (ib k)) (ab t)
    obtain ⟨v,bv⟩ := rot.1.left b
    exact rot.2 b v bv b (rw_align (.inl rfl))
      (.inl ⟨b,b,bb v,bb⟩)
  exact fun t hit => hit.elim (reject (neutral t).1) (reject (neutral t).2)

/-- A single self-contact supplies the full reading and compatible
    comparison inside its own evaluation. The resulting blank is derived. -/
theorem contact_blank (eq : ∀ x y z, RecoverSecond L x y z ↔ L x y z)
    (single : ∀ {x y u v}, L x y u → L x y v → SameRow (Links L) u v)
    (rot : hs_perp_motion (Links L) R) (loop : Links L e e) :
    ∃ o, Origin (Links L) o := by
  obtain ⟨z,_,cell,_⟩ := loop.elim id id
  obtain ⟨i,unit,o,full,_,_,_,_,⟨T,probe,_⟩,_⟩ := (eq _ _ _).mpr cell
  refine ⟨o,contact_clear (i:=i) eq single rot ?_⟩
  intro t
  have both := contact_neutral full probe i t
  exact ⟨(eq _ _ _).mp ⟨i,unit,o,full,both.1⟩,(eq _ _ _).mp ⟨i,unit,o,full,both.2⟩⟩

#print axioms contact_neutral
#print axioms contact_replace
#print axioms contact_clear
#print axioms contact_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

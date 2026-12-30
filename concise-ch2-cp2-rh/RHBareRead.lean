import RHBareFormula

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- A constant cell is recognized by its actions on the blank
    and the unit. Vanishing then holds on the whole type. -/
theorem bare_constant (w : rw_marked Q e o f M D P) (xr : ap_value Q e o x y r)
    (rc : ac_shift Q e o r c) :
    (∀ p q z, ContactArea (ContactLevel Q) x y p z ↔ ContactArea (ContactLevel Q) x y q z) ↔ SameRow Q c o := by
  have mul := (bare_formula w).2.2.2 x y r c xr rc
  have axis : Aligned Q e c := by
    obtain ⟨d,t,_,dd,dt⟩ := rc
    exact am_closed w dt (am_closed w dd (ad_axis w dd))
  constructor
  · intro h
    have m := (mul o c).mp ((h e o c).mp ((mul e c).mpr (am_one_right w axis)))
    exact (am_zero w m).mpr (.inr am_refl)
  intro co p q z
  have test (p : X) : ContactArea (ContactLevel Q) x y p z ↔ SameRow Q z o :=
    (mul p z).trans ⟨fun h => (am_zero w h).mpr (.inl co),fun zo => .inl ⟨co,zo⟩⟩
  exact (test p).trans (test q).symm

/-- On the presentation with a diagonal contact, the constant
    cells give the opposite relation. Otherwise they give Q. -/
theorem bare_read (w : rw_marked Q e o f M D P) :
    let A (x y : X) := ∀ p q z, ContactArea (ContactLevel Q) x y p z ↔ ContactArea (ContactLevel Q) x y q z
    (Q e e → Equivalent (po_flip Q o) A) ∧ (¬ Q e e → Equivalent Q A) := by
  intro A
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have read (x y : X) : (Q e e → (po_flip Q o x y ↔ A x y)) ∧
      (¬ Q e e → (Q x y ↔ A x y)) := by
    obtain ⟨r,c,xr,rc⟩ := (bare_formula w).2.2.1 x y
    have test : A x y ↔ SameRow Q r n :=
      (bare_constant w xr rc).trans ((ac_shift_zero w rc).trans
        ⟨fun a => an_unique w a en,fun a => (ag_rows w am_refl a am_refl).mpr en⟩)
    have hit := ac_contacts w xr en
    have rn := (an_axis w en).1
    exact ⟨fun loop => (test.trans ((ac_level w xr.1 rn
      (((an_map w).1.2.2 en en).mp loop)).trans hit.2.symm)).symm,
      fun off => (test.trans ((ac_level w xr.1 rn
        ((an_contact w en).resolve_left off)).trans hit.1.symm)).symm⟩
  exact ⟨fun loop x y => (read x y).1 loop,fun off x y => (read x y).2 off⟩

/-- The opposite column is read using the blank and addition of
    the decoded relation itself. It uses no extra operation on Q. -/
theorem bare_opposite (w : rw_marked Q e o f M D P) (d : Equivalent Q A) :
    Equivalent (po_flip Q o)
      (fun x y => ∃ b n, Origin A b ∧ IntrinsicSum A y n b ∧ A x n) := by
  intro x y
  constructor
  · rintro ⟨n,yn,xn⟩
    exact ⟨o,n,(d.origin o).mp (ra_origin w),(d.sum y n o).mp yn,(d x n).mp xn⟩
  rintro ⟨b,n,blank,yn,xn⟩
  have bo := (am_is_zero w).mp ((d.origin b).mpr blank)
  exact ⟨n,(ag_rows w am_refl am_refl bo).mp ((d.sum y n b).mpr yn),(d x n).mpr xn⟩

/-- Reconstruct both distinct contact relations from the contact
    area operation alone, using neither kernel nor a chosen mark. -/
theorem bare_readback (w : rw_marked Q e o f M D P) :
    let A (x y : X) := ∀ p q z, ContactArea (ContactLevel Q) x y p z ↔ ContactArea (ContactLevel Q) x y q z
    let B (x y : X) := ∃ b n, Origin A b ∧ IntrinsicSum A y n b ∧ A x n
    ((Equivalent Q A ∧ Equivalent (po_flip Q o) B) ∨
     (Equivalent Q B ∧ Equivalent (po_flip Q o) A)) ∧
    ¬ A e e ∧ B e e := by
  intro A B
  obtain ⟨onLevel,offLevel⟩ := bare_read w
  rcases rt_decide w with loop|off
  · have a := onLevel loop
    have b : Equivalent Q B := fun x y => ((an_flip w).2.1 x y).symm.trans
      (bare_opposite (hs_flip_marked w) a x y)
    exact ⟨.inr ⟨b,a⟩,fun h => (an_flip w).1.mp ((a e e).mpr h) loop,(b e e).mp loop⟩
  have a := offLevel off
  have b := bare_opposite w a
  exact ⟨.inl ⟨a,b⟩,fun h => off ((a e e).mpr h),(b e e).mp ((an_flip w).1.mpr off)⟩

#print axioms bare_constant
#print axioms bare_read
#print axioms bare_opposite
#print axioms bare_readback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

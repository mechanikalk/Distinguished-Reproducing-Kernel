import RHNormalizeTurn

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A blank and four live names in two opposite pairs. All local
    outputs exist and point return is exact. Agreement fails even
    on the unit compared with itself. No mark selects a solution. -/
theorem normalize_five :
    ∃ (Q : (Unit ⊕ Bool × Bool) → (Unit ⊕ Bool × Bool) → Prop) (e f o : Unit ⊕ Bool × Bool),
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧ Q f f ∧ Origin Q o ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    LocalStep Q e f e e ∧ LocalStep Q e f e o ∧ ¬ Contact.Agree Q e e o ∧
    (¬ ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (¬ ∃ i K L, rax_solution Q i K L) ∧ ¬ Concise.ContactInput.datum Q := by
  let X := Unit ⊕ Bool × Bool
  let o : X := .inl ()
  let n (a b : Bool) : X := .inr (a,b)
  let e := n false false
  let f := n false true
  let p := n true false
  let q := n true true
  let J (x : X) : X := Sum.casesOn (motive:=fun _ => X) x (fun _ => o) (fun i => n i.1 (!i.2))
  let Q (x y : X) : Prop := Sum.casesOn (motive:=fun _ => Prop) x (fun _ => False) (fun i =>
    Sum.casesOn (motive:=fun _ => Prop) y (fun _ => False) (fun j => i.1 = j.1 → i.2 = j.2))
  have sym (x y : X) : Q x y → Q y x := by
    rcases x with _|i <;> rcases y with _|j
    · exact False.elim
    · exact False.elim
    · exact False.elim
    exact fun h g => (h g.symm).symm
  have meet (x y i j : X) (xi : Q x i) (yj : Q y j) : ∃ t, Q x t ∧ Q y t := by
    rcases x with _|⟨a,b⟩
    · exact False.elim xi
    rcases y with _|⟨c,d⟩
    · exact False.elim yj
    cases a <;> cases c
    · exact ⟨p,fun h => Bool.noConfusion h,fun h => Bool.noConfusion h⟩
    · exact ⟨n false b,fun _ => rfl,fun h => Bool.noConfusion h⟩
    · exact ⟨n true b,fun _ => rfl,fun h => Bool.noConfusion h⟩
    exact ⟨e,fun h => Bool.noConfusion h,fun h => Bool.noConfusion h⟩
  have z : Origin Q o := fun _ => False.elim
  have split (x : X) : Origin Q x ∨ Q x x := by
    rcases x with _|i
    · exact .inl (fun _ => False.elim)
    exact .inr (fun _ => rfl)
  have silent (x : X) : ¬ Q (J x) x := by
    rcases x with _|⟨a,b⟩
    · exact False.elim
    cases b <;> exact fun h => Bool.noConfusion (h rfl)
  have zero (x : X) (h : Origin Q x) : Origin Q (J x) := by
    rcases x with _|i
    · exact z
    exact (h (.inr i) (fun _ => rfl)).elim
  have opp (x y : X) (xx : Q x x) (yy : Q y y) (miss : ¬ Q y x) : y = J x := by
    rcases x with _|⟨a,b⟩
    · exact False.elim xx
    rcases y with _|⟨c,d⟩
    · exact False.elim yy
    have eq : c = a := by
      cases c <;> cases a
      · rfl
      · exact (miss (fun h => Bool.noConfusion h)).elim
      · exact (miss (fun h => Bool.noConfusion h)).elim
      rfl
    subst c
    cases b <;> cases d
    · exact (miss (fun _ => rfl)).elim
    · rfl
    · rfl
    exact (miss (fun _ => rfl)).elim
  have edge (x y : X) : Q (J x) (J y) ↔ Q y x := by
    rcases x with _|⟨a,b⟩
    · cases y <;> exact Iff.rfl
    rcases y with _|⟨c,d⟩
    · exact Iff.rfl
    constructor
    · intro h g
      have s : (!b) = (!d) := h g.symm
      cases b <;> cases d
      · rfl
      · exact Bool.noConfusion s
      · exact Bool.noConfusion s
      rfl
    intro h g
    exact congrArg Bool.not (h g.symm).symm
  have ee : Q e e := fun _ => rfl
  have ff : Q f f := fun _ => rfl
  have pp : Q p p := fun _ => rfl
  have pe : Q p e := fun h => Bool.noConfusion h
  have pf : Q p f := fun h => Bool.noConfusion h
  have qe : Q q e := fun h => Bool.noConfusion h
  have qf : Q q f := fun h => Bool.noConfusion h
  have ef : ¬ Q e f := fun h => Bool.noConfusion (h rfl)
  have qp : ¬ Q q p := fun h => Bool.noConfusion (h rfl)
  obtain ⟨eo,stay⟩ := normalize_conflict (Q:=Q) (e:=e) (f:=f) (p:=p) (q:=q) (o:=o) sym meet ff pp pe pf qe qf ef qp z
  have eq (x : X) : Contact.A Q x x := .inl (fun _ => Iff.rfl)
  have ref (x k : X) : Contact.Agree Q k x x := fun _ _ => Iff.rfl
  have ofe : Contact.Agree Q f o e := normalize_read (Q:=Q) (k:=f) sym meet ff
    ⟨fun h => False.elim h,fun h => (ef h).elim⟩
  have cross : Contact.Agree Q p e f := normalize_read (Q:=Q) (k:=p) sym meet pp
    ⟨fun _ => sym p f pf,fun _ => sym p e pe⟩
  have each (x : X) : ∃ u, LocalStep Q e f x u := by
    rcases x with _|⟨a,b⟩
    · exact ⟨e,p,pe,pf,ofe,o,o,e,e,.inr (fun ⟨_,_,h⟩ => False.elim h),ref _ _,
        .inr (fun ⟨_,_,h⟩ => False.elim h),ref _ _,ee,ofe,eq _,ref _ _,ref _ _⟩
    have fp : Contact.Agree Q f f p :=
      normalize_read (Q:=Q) (k:=f) sym meet ff ⟨fun _ => pf,fun _ => ff⟩
    have ep : Contact.Agree Q e e p :=
      normalize_read (Q:=Q) (k:=e) sym meet ee ⟨fun _ => pe,fun _ => ee⟩
    have dp : Contact.Agree Q p e p :=
      normalize_read (Q:=Q) (k:=p) sym meet pp ⟨fun _ => pp,fun _ => sym p e pe⟩
    cases a <;> cases b
    · exact ⟨e,stay⟩
    · have fo : Contact.Agree Q e f o := normalize_read (Q:=Q) (k:=e) sym meet ee
        ⟨fun h => (ef (sym f e h)).elim,fun h => False.elim h⟩
      exact ⟨p,p,pe,pf,fp,o,o,e,e,.inr (fun ⟨_,_,h⟩ => False.elim h),fo,
        .inr (fun ⟨_,_,h⟩ => False.elim h),ref _ _,ee,ofe,eq _,ref _ _,fun t h => (ep t h).symm⟩
    · exact ⟨p,p,pe,pf,ref _ _,e,f,p,e,eq _,fun t h => (ep t h).symm,eq _,cross,pe,fp,
        eq _,dp,fun t h => (ep t h).symm⟩
    exact ⟨q,p,pe,pf,ref _ _,e,f,p,e,eq _,normalize_read (Q:=Q) (k:=e) sym meet ee
      ⟨fun _ => ee,fun _ => qe⟩,eq _,cross,pe,fp,eq _,dp,normalize_read (Q:=Q) (k:=e) sym meet ee
      ⟨fun _ => ee,fun _ => qe⟩⟩
  have rule := normalize_dense sym meet split
  have bad : ¬ Contact.Agree Q e e o := fun h => z e ((h e (eq e)).mp ee)
  have no := normalize_exclude meet
  refine ⟨Q,e,f,o,sym,ee,rule,ff,z,normalize_fixed sym rule,?_,stay,eo,bad,
    fun h => bad (h e e e e o ee (eq e) (ref e e) stay eo),no,?_⟩
  · intro x
    obtain ⟨u,xu⟩ := each x
    exact ⟨u,J x,xu,normalize_turn J sym meet split silent zero opp edge x⟩
  intro datum
  obtain ⟨i,K,L,s,_⟩ := hs_exact_criterion.mp datum
  exact no ⟨i,K,L,s⟩

#print axioms normalize_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

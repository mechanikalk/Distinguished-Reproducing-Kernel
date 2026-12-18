import RHZetaArithmetic

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {j' k' n' m' : Nat}

/-- Evaluate the *original compact table* at a count row. Its
    unscaled value has index (1+n²)³. This includes every name of
    the output, and uses the same unit at all stages. -/
theorem zeta_diagonal (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (hx : CountAt Q e o n' x) (read : K x x y) :
    CountAt Q e o ((n'*n').succ * ((n'*n').succ * (n'*n').succ)) y := by
  obtain ⟨j,pair,a,b,ej,aa,ab⟩ := (kval x x y).mp read
  obtain ⟨v,hv⟩ := zeta_total w (n'*n')
  obtain ⟨_,star,prod⟩ := (zeta_square w hx).mpr hv
  have same := ap_unique w (hs_pair_product w (am_star_rev w star) prod) pair
  have ha : CountAt Q e o (n'*n').succ a := ⟨j,zeta_move w hv same,an_swap w ej⟩
  exact zeta_mul w ha (zeta_mul w ha ha aa) ab

/-- Fold evaluations of the compact diagonal along the unit steps.
    This definition only uses the internal successor and the table.
    The value of an observation is supplied by the graph W. -/
def AxisSection (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    {Y : Type} (start : Y) (op : Y → Y → Y) (W : X → Y → Prop) (x : X) (value : Y) : Prop :=
  ∀ R : X → Y → Prop, (∀ a, SameRow Q a o → R a start) →
    (∀ a b c u t, R a u → IntrinsicSum Q a e b → K b b c → W c t → R b (op u t)) →
    R x value

/-- Read labels by counting the table output in the recovered unit.
    The external test and operation are arbitrary. -/
theorem zeta_section (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    {Y : Type} (start : Y) (op : Y → Y → Y) (F : Nat → Y)
    (n : Nat) (hx : CountAt Q e o n x) (value : Y) :
    AxisSection Q e o K start op (fun c t => ∃ j, CountAt Q e o j c ∧ F j = t) x value ↔
      value = Nat.rec (motive := fun _ => Y) start
        (fun k v => let h := (k.succ*k.succ).succ
                    op v (F (h*(h*h)))) n := by
  let terms := fun k : Nat => let h := (k.succ*k.succ).succ
                              F (h*(h*h))
  let values := Nat.rec (motive := fun _ => Y) start (fun k v => op v (terms k))
  change _ ↔ value = values n
  constructor
  · intro sec
    have run : ∃ m, CountAt Q e o m x ∧ value = values m := by
      refine sec (fun a u => ∃ m, CountAt Q e o m a ∧ u = values m)
        (fun _ ao => ⟨0,ao,rfl⟩) ?_
      rintro a b c u t ⟨k,hk,ih⟩ ab read ⟨j,hj,lab⟩
      have hbk : CountAt Q e o k.succ b := ⟨a,hk,ab⟩
      have jc := (zeta_index w hj (zeta_diagonal w kval hbk read)).mp am_refl
      have lab' : terms k = t := (congrArg F jc).symm.trans lab
      exact ⟨k.succ,hbk,(congrArg (fun x => op x t) ih).trans (congrArg (op (values k)) lab'.symm)⟩
    obtain ⟨m,hm,actual⟩ := run
    exact ((zeta_index w hm hx).mp am_refl) ▸ actual
  intro actual
  subst value
  intro R init step
  induction n generalizing x with
  | zero => exact init x hx
  | succ n ih =>
    obtain ⟨a,ha,ax⟩ := hx
    obtain ⟨c,cc,_⟩ := (ac_total w x x).1
    have read := (kval x x c).mpr cc
    have count := zeta_diagonal w kval (show CountAt Q e o n.succ x from ⟨a,ha,ax⟩) read
    exact step a x c _ (terms n) (ih ha) ax read ⟨_,count,rfl⟩

#print axioms zeta_diagonal
#print axioms AxisSection
#print axioms zeta_section
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

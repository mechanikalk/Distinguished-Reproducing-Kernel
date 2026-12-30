import RHSingleShared


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- Evaluating the exchange test on identity paths already forces
    contact at the mark. This works even if the mark was blank. -/
theorem single_unit (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (check : ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) : Q e e := by
  have p : ContactPath Q e e e e := by
    refine ⟨fun _ => Iff.rfl,?_⟩
    rcases reach_cases point resolve e with z|⟨t,et⟩
    · exact .inl ⟨z,z⟩
    have id : SharedContact Q e e e e := ⟨.inl am_refl,t,t,et,et,.inl am_refl,et,et⟩
    exact .inr ⟨e,e,id,id⟩
  exact check e e e e e e p p p p p p

/-- A common reading of two disjoint live rows can only be blank. -/
theorem single_blank (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) :
    ∃ o, Origin Q o := by
  obtain ⟨x,y,_,_,_,_,off⟩ := split
  obtain ⟨k,_,_,same⟩ := eq x y
  rcases resolve k x with ⟨s,ks,xs⟩|⟨o,z,_⟩
  · exact (off ⟨s,xs,(same s ks).mp xs⟩).elim
  exact ⟨o,z⟩

/-- A single pair of disjoint live rows excludes a singleton
    direction anywhere in the table, by contact transfer. -/
theorem single_rich (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (thin : ∀ b j, Contact.A Q a b → Q b j → Contact.Row Q b a) : False := by
  obtain ⟨x,v,j,l,xj,vl,off⟩ := split
  have nope (only : ∀ b n, Contact.A Q x b → Q b n → Contact.Row Q b x) : False :=
    off ⟨j,xj,(only v l (.inr off) vl j).mpr xj⟩
  have ax : Contact.A Q a x := by
    right
    rintro ⟨t,at',xt⟩
    exact nope (reach_thin sym reg (reach_thin sym reg thin at') (sym _ _ xt))
  have xa := thin _ _ ax xj
  exact nope (fun b l xb bl => am_trans (thin b l
    (local_incidence (frame_direction.mpr (am_along (frame_direction.mp (local_incidence xb)) xa))) bl)
    (am_rev xa))

/-- A strict row extension of the unit would give a singleton direction. -/
theorem single_pin (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (ee : Q e e)
    (xe : Q x e) (keep : ∀ k, Q k e → Q k x) : Contact.Row Q x e := by
  apply reach_stable sym resolve
  intro no
  apply single_rich (a:=x) sym reg split
  intro b j xb bj
  rcases xb with same|off
  · exact same
  have eb : Contact.A Q e b := .inr (fun ⟨t,et,bt⟩ =>
    off ⟨t,sym _ _ (keep t (sym _ _ et)),bt⟩)
  have ex := (flat _ _ _ _ ee bj eb x).mpr (local_incidence (.inr off))
  exact (no (am_rev (ge_touch (frame_direction.mp ex) ee xe))).elim

/-- A silent reading at f and a contact with e force the entire
    row of e. Use both orders only at the blank input. -/
theorem single_fix (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xe : Q x e)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) : Contact.Row Q x e := by
  apply single_pin sym flat reg split resolve ee xe
  intro k ke
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  have blank (i : X) : Contact.A Q i o := .inr (fun ⟨j,_,oj⟩ => zero j oj)
  obtain ⟨v,ev,xv⟩ := reach_project sym flat reg resolve ke x
  have read : CrossReading Q e f k e o v :=
    ⟨.inl am_refl,blank e,ev,o,x,blank f,fun _ _ => Iff.rfl,
      reach_read sym flat ee (.inl am_refl) xe ee,
      fun i fi => ⟨fun xi => (silent i fi xi).elim,fun oi => (zero i oi).elim⟩,xv⟩
  have ve : Contact.Row Q v e := by
    apply reach_stable sym resolve
    intro no
    apply reach_off sym flat reg target ee fe (.inl am_refl) (.inl am_refl) ee fs
    right
    rintro ⟨d,ed,fd⟩
    have rule := law f d quiet (sym _ _ ed) (sym _ _ fd)
    have empty : CrossReading Q e f k o o o :=
      ⟨blank e,blank e,blank e,o,o,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
        fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    have one : CrossReading Q e f d e o e := corner_one zero fe
    exact no (reach_unique sym flat reg target zero ee fe rule o v e
      ((rule k o o o e v ke empty one).mp read) one)
  exact sym _ _ ((xv k (.inl am_refl)).mpr ((ve k).mpr (sym _ _ ke)))

/-- Equalize d with the blank. Its silent reference must see the
    unit, otherwise d is the unit but also meets a silent point.
    The resulting witness is the only inverse needed here. -/
theorem single_inverse (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (de : Q d e) (df : Q d f) :
    ∃ n, CrossReading Q e f d e n o := by
  obtain ⟨k,t,kt,same⟩ := eq d o
  have silent (b : X) (kb : Contact.A Q k b) (db : Q d b) := zero b ((same b kb).mp db)
  rcases resolve e k with ⟨i,ei,ki⟩|⟨a,z,ka⟩
  · obtain ⟨x,kx,ex⟩ := reg _ _ _ _ (sym _ _ ki) ee (local_incidence ei)
    have xo : Contact.Agree Q d x o := fun b db =>
      ⟨fun xb => (reach_quiet sym flat reg de silent db kx (sym _ _ xb)).elim,fun ob => (zero b ob).elim⟩
    obtain ⟨u,fu,xu⟩ := reach_self sym flat reg resolve target (sym _ _ df) x
    obtain ⟨n,en,un⟩ := reach_project sym flat reg resolve de u
    exact ⟨n,.inl am_refl,en,.inr (fun ⟨j,_,oj⟩ => zero j oj),u,x,fu,un,
        reach_read sym flat ee (.inl am_refl) (sym _ _ ex) ee,xu,xo⟩
  have row := single_fix sym flat reg target split resolve zero ee law
    (fun b eb kb => z b ((ka b eb).mp kb)) kt de silent
  exact (quiet e (.inl am_refl) (sym _ _ ((row f).mp df))).elim

#print axioms single_unit
#print axioms single_blank
#print axioms single_rich
#print axioms single_pin
#print axioms single_fix
#print axioms single_inverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

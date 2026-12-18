import RHWeaveRoutes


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



/-- Only the alignment of the two parameters needs to be stated. -/
theorem weave_exchange (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) :
    ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e :=
  fun a b x u w z ha hb => check a b x u w z ((ha.1 e).mp (.inl am_refl))
    ((hb.1 e).mp (.inl am_refl))

theorem weave_active (xs : Q x s) (path : ContactPath Q e a x u) : ∃ t, Q a t := by
  rcases path.2 with ⟨blank,_⟩|⟨_,_,⟨_,_,t,_,_,_,hit,_⟩,_⟩
  · exact (blank s xs).elim
  exact ⟨t,hit⟩

theorem weave_shorten (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t)
    (ee : Q e e) (check : ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) :
    ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e := by
  intro a b x u w z ea eb xu ue xw wz
  rcases cases u with blank|⟨j,uj⟩
  · exact (inward_blank ue blank e ee).elim
  obtain ⟨k,bk⟩ := weave_active uj ue
  rcases cases x with blank|⟨i,xi⟩
  · exact (inward_blank xu blank j uj).elim
  obtain ⟨l,al⟩ := weave_active xi xu
  exact check a b x u w z (weave_mark flat reg ee al ea) (weave_mark flat reg ee bk eb)
    xu ue xw wz

/-- For any live x along e there is a parameter returning x to e.
    Read the path with parameters x,e backwards. -/
theorem weave_to_unit (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (ex : Contact.A Q e x) (xt : Q x t) :
    ∃ b i, Contact.A Q e b ∧ Q b i ∧ ContactPath Q e b x e := by
  obtain ⟨b,h⟩ := cover _ _ _ _ xt ee (local_incidence ex) e
  obtain ⟨i,bi⟩ := single_live h ee
  exact ⟨b,i,(h.1 e).mp (.inl am_refl),bi,weave_reverse flat xt ee (local_incidence ex) ee h⟩

/-- Compare two routes to u. Follow their common output by a
    return to e. In the exchanged order the two results share
    column e. Reading this comparison backwards pins the parameters. -/
theorem weave_parameter (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e)
    (ea : Contact.A Q e a) (ai : Q a i) (eb : Contact.A Q e b) (bj : Q b j)
    (ex : Contact.A Q e x) (xt : Q x t)
    (p : ContactPath Q e a x u) (q : ContactPath Q e b x u) : Contact.Row Q a b := by
  obtain ⟨s,us⟩ := single_live p xt
  obtain ⟨c,k,ec,ck,ue⟩ := weave_to_unit flat cover ee ((p.1 e).mp ex) us
  obtain ⟨w,xw⟩ := cover _ _ _ _ ee ck ec x
  obtain ⟨h,wh⟩ := single_live xw xt
  obtain ⟨l,wl⟩ := cover _ _ _ _ ee ai ea w
  obtain ⟨m,d,md,wm,lm⟩ := weave_route sym flat reg eb bj wh wl
  have le := check _ _ _ _ _ _ ea ec p ue xw wl
  have me := check _ _ _ _ _ _ eb ec q ue xw wm
  have same := ge_touch (frame_direction.mp ((lm.1 l).mp (.inl am_refl))) le me
  have ab := (flat _ _ _ _ ee ai ea b).mp eb
  have back := weave_reverse flat ai bj ab le lm
  exact incidence_unique sym (repeat_paired.mpr (sc_refl Q)) rfl rfl (echo_name (am_rev same) back)

/-- Exchange forces output uniqueness on the unit direction.
    No middle point or square root has been assumed. -/
theorem weave_axis (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) :
    ∀ a i x t u v, Contact.A Q e a → Q a i → Contact.A Q e x → Q x t →
      ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v := by
  intro a i x t u v ea ai ex xt xu xv
  obtain ⟨j,vj⟩ := single_live xv xt
  obtain ⟨b,k,eb,bk,xv',uv⟩ :=
    weave_lift sym flat reg ee ai ea xt vj ((xv.1 x).mp (.inl am_refl)) xu
  have same := weave_parameter sym flat reg cover ee check ea ai eb bk ex xt xv xv'
  exact incidence_unique sym (repeat_paired.mpr (sc_refl Q)) rfl rfl (echo_name (am_rev same) uv)

#print axioms weave_exchange
#print axioms weave_active
#print axioms weave_shorten
#print axioms weave_to_unit
#print axioms weave_parameter
#print axioms weave_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

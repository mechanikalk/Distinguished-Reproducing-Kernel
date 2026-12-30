import RHPencilValues

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- On the unit axis, an admissible table naming the factor acts on
    any point by the very multiplication used in the cubic graphs. -/
theorem pencil_product (ee : Q e e) (r : SameViews Q R)
    (ea : ∀ t, R e t ↔ Q a t) :
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    ∀ x y, mul a x y ↔ ∀ t, R x t ↔ Q y t := by
  intro mul x y
  refine ⟨?_,fun name => .inr ⟨R,r,ea,name⟩⟩
  rintro (⟨zero,_⟩|⟨S,s,h,m⟩)
  · obtain ⟨t,_,rt⟩ := overlap_hit (bare_symmetric bare) ee r
    exact (zero t ((ea t).mp rt)).elim
  exact fun t => (pencil_pin bare ret ee r s (fun b => (ea b).trans (h b).symm) x t).trans (m t)

/-- A factor with one contact has an action on all points. It is
    invertible even on rows whose support has not been decided. -/
theorem pencil_inverse (ee : Q e e) (ea : Contact.A Q e a) (at' : Q a t) :
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    (∀ x, ∃ y, mul a x y ∧ ∀ z, mul a x z → Contact.Row Q y z) ∧
    ∃ b, Contact.A Q e b ∧ (∃ i, Q b i) ∧ mul a b e ∧ mul b a e ∧
      ∀ x y, mul a x y ↔ mul b y x := by
  intro mul
  obtain ⟨R,r,name,_⟩ := pencil_transport bare ret ee ea ⟨t,at'⟩
  have product := pencil_product bare ret ee r name
  constructor
  · intro x
    obtain ⟨y,xy⟩ := views_row (views_reverse r) x
    exact ⟨y,(product x y).mpr xy,fun z xz u => (xy u).symm.trans ((product x z).mp xz u)⟩
  have sym := bare_symmetric bare
  obtain ⟨S,s,rs,sr⟩ := views_inverse sym r
  obtain ⟨b,eb⟩ := views_row (views_reverse s) e
  have inv := pencil_product bare ret ee s eb
  have swap (x y : X) : mul a x y ↔ mul b y x :=
    ⟨fun xy => (inv y x).mpr (fun u =>
      (views_through s ((product x y).mp xy)).symm.trans (rs x u)),
     fun yx => (product x y).mpr (fun u =>
      (views_through r ((inv y x).mp yx)).symm.trans (sr y u))⟩
  obtain ⟨i,_,si⟩ := overlap_hit sym ee s
  exact ⟨b,((views_paired sym s).1.2.2 eb e).mp (.inl am_refl),⟨i,(eb i).mp si⟩,
    (swap b e).mpr ((inv e b).mpr eb),(swap e a).mp ((product e a).mpr name),swap⟩

/-- Positive factors commute. Composition of their actions is
    exactly the action associated with their product. -/
theorem pencil_compose (ee : Q e e) (ea : Contact.A Q e a) (ai : Q a i)
    (eb : Contact.A Q e b) (bj : Q b j) :
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    ∀ c, mul a b c →
    Contact.A Q e c ∧ (∃ t, Q c t) ∧ mul b a c ∧
    ∀ x y z, mul b x y → (mul a y z ↔ mul c x z) := by
  intro mul c h
  obtain ⟨R,r,ra,_⟩ := pencil_transport bare ret ee ea ⟨i,ai⟩
  obtain ⟨S,s,sb,_⟩ := pencil_transport bare ret ee eb ⟨j,bj⟩
  have sym := bare_symmetric bare
  have pa := pencil_product bare ret ee r ra
  have pb := pencil_product bare ret ee s sb
  have sq := views_product sym s r
  have ec : ∀ t, ReadThrough Q S R e t ↔ Q c t :=
    fun t => (views_through r sb).trans ((pa b c).mp h t)
  obtain ⟨t,_,ht⟩ := overlap_hit sym ee sq
  refine ⟨((views_paired sym sq).1.2.2 ec e).mp (.inl am_refl),⟨t,(ec t).mp ht⟩,
    (pb a c).mpr ?_,?_⟩
  · exact fun u => (views_through s ra).symm.trans
      ((overlap_commute (overlap_uniform_of_entry sym ret) bare r s e u).trans (ec u))
  intro x y z xy
  have pc := pencil_product bare ret ee sq ec
  have same (u : X) : ReadThrough Q S R x u ↔ R y u := views_through r ((pb x y).mp xy)
  exact (pa y z).trans ((Iff.intro
    (fun q u => (same u).trans (q u)) (fun q u => (same u).symm.trans (q u))).trans (pc x z).symm)

/-- Square roots on the populated axis are supplied by the
    positive entry equation before any general incidence decision. -/
theorem pencil_root (ee : Q e e) (ea : Contact.A Q e a) (at' : Q a t) :
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    ∃ b, Contact.A Q e b ∧ (∃ i, Q b i) ∧ mul b b a := by
  intro mul
  obtain ⟨R,r,ra,_⟩ := pencil_transport bare ret ee ea ⟨t,at'⟩
  obtain ⟨S,s,sq⟩ := pencil_square bare ret ee r
  obtain ⟨b,eb⟩ := views_row (views_reverse s) e
  have sym := bare_symmetric bare
  obtain ⟨i,_,ei⟩ := overlap_hit sym ee s
  exact ⟨b,((views_paired sym s).1.2.2 eb e).mp (.inl am_refl),⟨i,(eb i).mp ei⟩,
    .inr ⟨S,s,eb,fun u => (views_through s eb).symm.trans ((sq e u).symm.trans (ra u))⟩⟩

#print axioms pencil_product
#print axioms pencil_inverse
#print axioms pencil_compose
#print axioms pencil_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

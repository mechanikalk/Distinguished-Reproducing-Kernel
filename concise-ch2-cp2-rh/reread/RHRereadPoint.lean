import RHRereadReading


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



/-- In the blank case the reported name supplies exactly the blank
    needed to read the point fixed-point equation. -/
theorem reread_cases (sym : ∀ x y, Q x y → Q y x)
    (total : ∀ x y, ∃ a, RawRead Q e x y a) (blank : ∀ k t x a, Q k t → RawRead Q e k x a →
      (Origin Q a ↔ ∀ i, Contact.A Q k i → ¬ Q x i))
    (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) :
    ∀ x, Origin Q x ∨ ∃ i, Q x i := by
  intro x
  obtain ⟨a,r⟩ := total x x
  rcases r.2.2 with z|⟨_,_,i,p,h,ix⟩
  · exact .inl (fun t xt => report_silent ((step_fixed z).mp fixed) z
      ((blank x t x a xt r).mp z) t xt)
  exact .inr ⟨i,sym _ _ ix⟩

theorem reread_resolve (sym : ∀ x y, Q x y → Q y x)
    (total : ∀ x y, ∃ a, RawRead Q e x y a) (blank : ∀ k t x a, Q k t → RawRead Q e k x a →
      (Origin Q a ↔ ∀ i, Contact.A Q k i → ¬ Q x i))
    (cases : ∀ x, Origin Q x ∨ ∃ i, Q x i) :
    ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o := by
  intro k x
  rcases cases k with zk|⟨t,kt⟩
  · rcases cases x with zx|⟨s,xs⟩
    · exact .inr ⟨x,zx,fun _ _ => Iff.rfl⟩
    exact .inl ⟨s,.inr (fun ⟨j,kj,_⟩ => zk j kj),xs⟩
  obtain ⟨a,r⟩ := total k x
  rcases r.2.2 with z|⟨_,_,i,p,h,ix⟩
  · have no := (blank k t x a kt r).mp z
    exact .inr ⟨a,z,fun i ki => ⟨fun xi => (no i ki xi).elim,fun ai => (z i ai).elim⟩⟩
  exact .inl ⟨i,(p.1.2.2 h k).mp (.inl am_refl),sym _ _ ix⟩

theorem reread_definite (sym : ∀ x y, Q x y → Q y x)
    (blank : ∀ k t x a, Q k t → RawRead Q e k x a →
      (Origin Q a ↔ ∀ i, Contact.A Q k i → ¬ Q x i))
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :
    ∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x) := by
  intro x a r
  refine ⟨fun z t xt => report_silent point z ((blank x t x a xt r).mp z) t xt,?_⟩
  intro zx
  rcases r.2.2 with z|⟨_,_,i,_,_,ix⟩
  · exact z
  exact (zx i (sym _ _ ix)).elim

/-- The reverse implication needs only total readings and symmetry. -/
theorem reread_recognize (sym : ∀ x y, Q x y → Q y x)
    (total : ∀ x y, ∃ a, RawRead Q e x y a) (diag : ∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x)) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  intro k x
  refine ⟨fun r => ⟨.inl r,fun i _ => r i⟩,?_⟩
  rintro ⟨kx,eq⟩
  obtain ⟨a,h⟩ := total k k
  rcases h.2.2 with za|⟨_,_,i,p,ki,ik⟩
  · have zk := (diag k a h).mp za
    exact fun i => eq i (.inr (fun ⟨t,kt,_⟩ => zk t kt))
  have ai := (p.1.2.2 ki k).mp (.inl am_refl)
  have hit := sym _ _ ik
  exact am_rev (ge_touch (frame_direction.mp kx) hit ((eq i ai).mpr hit))

/-- Point return, point recognition and anisotropy are equivalent
    under cell return and local reciprocity. -/
theorem reread_point (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) :
    ((∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ↔ (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    ((∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ↔ (∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x))) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have orbit := reread_orbit cells quiet
  have total := ((raw_whole sym ee).mp whole).2
  have blank := reread_blank (e:=e) sym orbit
  refine ⟨⟨?_,cancel_fixed⟩,⟨reread_definite sym blank,reread_recognize sym total⟩⟩
  intro fixed
  have r := reread_resolve sym total blank (reread_cases sym total blank fixed)
  exact (report_fixed r).mp fixed

/-- Square roots at every live reference. No assumption on
    commutativity or on how two directional readings compose. -/
theorem reread_axis (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)
    (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) :
    ∀ k t x, Q k t → (Contact.A Q k x ↔ Origin Q x ∨
      ∃ H G u, Contact.Paired Q H G ∧ H k u ∧ H u x) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have orbit := reread_orbit cells quiet
  have total := ((raw_whole sym ee).mp whole).2
  intro k t x kt
  constructor
  · intro kx
    rcases reread_cases sym total (reread_blank sym orbit) fixed x with zx|⟨s,xs⟩
    · exact .inl zx
    obtain ⟨_,_,p,h⟩ := orbit k x t s kt xs kx
    obtain ⟨A,B,q,first,_⟩ := reread_square cells _ _ p
    obtain ⟨u,ku,ux⟩ := first k x h
    exact .inr ⟨A,B,u,q,ku,ux⟩
  rintro (z|⟨_,_,_,q,ku,ux⟩)
  · exact .inr (fun ⟨j,_,xj⟩ => z j xj)
  exact (q.1.2.2 ux k).mp ((q.1.2.2 ku k).mp (.inl am_refl))

#print axioms reread_cases
#print axioms reread_resolve
#print axioms reread_definite
#print axioms reread_recognize
#print axioms reread_point
#print axioms reread_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

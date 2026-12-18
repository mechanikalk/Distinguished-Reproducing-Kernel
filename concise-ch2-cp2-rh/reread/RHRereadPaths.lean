import RHRereadInvariant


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



/-- Separate the consequences of return from the hypotheses on
    incidence, comparison invariance and composition of readings. -/
theorem reread_recover (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x)) ∧
    (∀ k t x y, Q k t → (Contact.Agree Q k x y ↔
      ∀ a, RawRead Q e k x a ↔ RawRead Q e k y a)) ∧
    ∀ k t x, Q k t → (Contact.A Q k x ↔ Origin Q x ∨
      ∃ H G u, Contact.Paired Q H G ∧ H k u ∧ H u x) := by
  obtain ⟨cells,fixed,quiet⟩ := h
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have orbit := reread_orbit cells quiet
  have total := ((raw_whole sym ee).mp whole).2
  have blank := reread_blank (e:=e) sym orbit
  have point := (reread_point cells quiet).1.mp fixed
  exact ⟨sym,ee,point,reread_resolve sym total blank (reread_cases sym total blank fixed),
    reread_columns orbit,reread_definite sym blank point,(reread_directions cells).1.mp quiet,
    reread_axis cells quiet fixed⟩

theorem reread_path_pair (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (orbit : ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x) :
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b) := by
  intro k a t i kt ai ka
  obtain ⟨_,_,p,h⟩ := orbit k a t i kt ai ka
  obtain ⟨b,kb⟩ := p.2.1.1 k
  exact ⟨b,incidence_pair sym (weave_id cover kt) p h kb⟩

theorem reread_product (id : ∀ x, ContactPath Q e e x x)
    (axis : ∀ k t x, Q k t → (Contact.A Q k x ↔ Origin Q x ∨
      ∃ H G u, Contact.Paired Q H G ∧ H k u ∧ H u x)) (ee : Q e e) :
    ∀ y, Contact.A Q e y → ∃ a, PathMul Q e a a y := by
  intro y ey
  rcases (axis e e y ee).mp ey with zy|⟨_,_,a,p,ea,ay⟩
  · exact ⟨y,.inl ⟨zy,zy⟩⟩
  exact ⟨a,.inr ⟨incidence_lift p ea ea (id e),incidence_lift p ea ay (id a)⟩⟩

/-- This step puts the global square on the existing point paths.
    It does not use commutation or preservation of comparison values
    under paired changes. -/
theorem reread_paths (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) ∧
    (∀ y, Contact.A Q e y → ∃ a, PathMul Q e a a y) ∧
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b) := by
  obtain ⟨cells,fixed,quiet,split,eq,law⟩ := h
  obtain ⟨sym,ee,point,resolve,carry,_,_,axis⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  obtain ⟨o,zero⟩ := single_blank split resolve eq
  have target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v :=
    fun _ _ => report_internal fixed resolve
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have bad := single_missing sym flat reg target split resolve zero ee law eq
  have span := reach_bridge sym flat reg target bad resolve zero ee law eq
  have cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u :=
    fun _ _ _ _ ai bj ab => reach_total sym flat reg (reach_cases point resolve) span ab ai bj
  exact ⟨cover,reread_product (weave_id cover ee) axis ee,
    reread_path_pair sym cover (reread_orbit cells quiet)⟩

theorem reread_exchange (ee : Q e e) (comm : hs_pair_order Q)
    (pairs : ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b)) :
    ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e := by
  intro a b x u w z ea eb xu ue xw wz
  obtain ⟨_,p⟩ := weave_partner ee pairs ea
  obtain ⟨_,q⟩ := weave_partner ee pairs eb
  exact (comm (repeat_paired.mp p) (repeat_paired.mp q) xu ue xw wz e).mp ee

#print axioms reread_recover
#print axioms reread_path_pair
#print axioms reread_product
#print axioms reread_paths
#print axioms reread_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

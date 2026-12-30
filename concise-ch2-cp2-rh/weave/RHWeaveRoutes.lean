import RHPivotJoint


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



/-- Run a live path from its other end. -/
theorem weave_reverse (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (ei : Q e i) (aj : Q a j) (ea : Contact.A Q e a)
    (xt : Q x t) (path : ContactPath Q e a x u) : ContactPath Q x u e a := by
  rcases path.2 with ⟨blank,_⟩|⟨p,q,l,r⟩
  · exact (blank t xt).elim
  exact ⟨single_path_dir flat ei aj ea,.inr ⟨p,q,normalize_flip r l.1,normalize_flip l ea⟩⟩

/-- Carry a third row through the same pair of occupied columns. -/
theorem weave_edge (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (eb : Contact.A Q e b) (bi : Q b i) (h : SharedContact Q e a x u) :
    ∃ v j, Q v j ∧ SharedContact Q e b x v ∧ SharedContact Q a b u v := by
  obtain ⟨xu,t,s,et,xt,ts,as',us⟩ := h
  obtain ⟨j,tj,bj⟩ := reg _ _ _ _ et bi eb
  obtain ⟨v,xv,jv⟩ := reg _ _ _ _ (sym _ _ xt) (sym _ _ bj) tj
  have sj := (flat _ _ _ _ (sym _ _ et) (sym _ _ as') ts j).mp tj
  have uv := (flat _ _ _ _ xt us xu v).mp xv
  have vj := sym _ _ jv
  exact ⟨v,j,vj,⟨xv,t,j,et,xt,tj,bj,vj⟩,⟨uv,s,j,as',us,sj,bj,vj⟩⟩

/-- A prescribed starting image can be carried on the given
    route. This does not require two different routes to agree. -/
theorem weave_route (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (eb : Contact.A Q e b) (bi : Q b i) (xt : Q x t) (path : ContactPath Q e a x u) :
    ∃ v j, Q v j ∧ ContactPath Q e b x v ∧ ContactPath Q a b u v := by
  obtain ⟨s,us⟩ := single_live path xt
  rcases path.2 with ⟨blank,_⟩|⟨p,q,l,r⟩
  · exact (blank t xt).elim
  obtain ⟨w,k,wk,xw,yw⟩ := weave_edge sym flat reg eb bi l
  obtain ⟨v,j,vj,xv,uv⟩ := weave_edge sym flat reg xw.1 wk r
  exact ⟨v,j,vj,⟨single_path_dir flat xt vj xv.1,.inr ⟨p,w,xw,xv⟩⟩,
    ⟨single_path_dir flat us vj uv.1,.inr ⟨q,w,yw,uv⟩⟩⟩

/-- Conversely prescribe the image at the other end. -/
theorem weave_lift (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (ei : Q e i) (aj : Q a j) (ea : Contact.A Q e a)
    (xt : Q x t) (vs : Q v s) (xv : Contact.A Q x v) (path : ContactPath Q e a x u) :
    ∃ b l, Contact.A Q e b ∧ Q b l ∧ ContactPath Q e b x v ∧ ContactPath Q a b u v := by
  obtain ⟨k,uk⟩ := single_live path xt
  have uv := (flat _ _ _ _ xt uk ((path.1 x).mp (.inl am_refl)) v).mp xv
  have rev := weave_reverse flat ei aj ea xt path
  obtain ⟨b,l,bl,eb,ab⟩ := weave_route sym flat reg xv vs ei rev
  exact ⟨b,l,(eb.1 e).mp (.inl am_refl),bl,
    weave_reverse flat xt vs xv ei eb,weave_reverse flat uk vs uv aj ab⟩

/-- The route matching a point to itself is available at any live
    reference. Its image under a changed reference is also forced. -/
theorem weave_id (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ei : Q e i) (x : X) : ContactPath Q e e x x := by
  obtain ⟨_,path⟩ := cover _ _ _ _ ei ei (.inl am_refl) x
  exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl path

theorem weave_mark (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (ei : Q e i) (aj : Q a j) (ea : Contact.A Q e a) : ContactPath Q e a e a := by
  obtain ⟨r,ir,ar'⟩ := reg _ _ _ _ ei aj ea
  have h : SharedContact Q e a e a := ⟨ea,i,r,ei,ei,ir,ar',ar'⟩
  exact ⟨single_path_dir flat ei aj ea,.inr ⟨e,a,h,h⟩⟩

#print axioms weave_reverse
#print axioms weave_edge
#print axioms weave_route
#print axioms weave_lift
#print axioms weave_id
#print axioms weave_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

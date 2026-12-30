import RHTableOwn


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



/-- A detected comparison at the mark has a name at every live
    reference. Pull back two positive entries under the same test. -/
theorem table_read (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) (kt : Q k t) (x y : X) :
    ∃ a, RawRead Q k x y a := by
  obtain ⟨cells,fixed,quiet⟩ := h
  obtain ⟨sym,ee,_,resolve,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  have whole := (self_return_iff.mp cells).2.2
  obtain ⟨a,r⟩ := ((raw_whole sym ee).mp whole).2 x y
  rcases r.2.2 with z|⟨H,G,i,p,xi,iy⟩
  · exact ⟨a,(reread_null (e:=k) (a:=k) sym z z).1,
      raw_chain r.2.1 (reread_null (e:=k) (a:=e) sym z z).2.1,.inl z⟩
  obtain ⟨j,kj⟩ := p.1.1 k
  obtain ⟨b,tb⟩ := p.2.1.1 t
  obtain ⟨u,ju,hit⟩ := report_internal fixed resolve ((p.2.2 kj tb).mp kt)
  have ku := local_incidence ((p.1.2.2 kj u).mpr (local_incidence ju))
  have m := raw_chain ((raw_contact sym ee whole i y).mp iy).2.1
    (raw_flip ((raw_contact sym ee whole j u).mp hit).2.1)
  exact ⟨u,ku,raw_transpose sym (raw_second (raw_transpose sym m)
    (sc_swap sym (repeat_paired.mp p)) xi kj),.inr ⟨H,G,i,p,xi,iy⟩⟩

/-- An aligned name is reported by the cell carrying that name. -/
theorem table_named (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) (kt : Q k t) (ka : Contact.A Q k a) :
    RawRead Q k k a a := by
  obtain ⟨cells,fixed,quiet⟩ := h
  obtain ⟨sym,_,point,resolve,carry,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  refine ⟨ka,raw_self,?_⟩
  rcases reach_cases point resolve a with za|⟨i,ai⟩
  · exact .inl za
  obtain ⟨j,aj,hit⟩ := report_internal fixed resolve ai
  have kj := (pivot_flat sym carry k a t i kt ai ka j).mpr aj
  obtain ⟨_,_,p,r⟩ := reread_orbit cells quiet k j t a kt (sym _ _ hit) kj
  exact .inr ⟨_,_,j,p,r,sym _ _ hit⟩

/-- The two opposite readings can always begin at the chosen
    reference, even if it does not contact itself. -/
theorem table_opposite (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) (kt : Q k t) (ka : Contact.A Q k a) :
    ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧ Contact.Match Q v u k a := by
  obtain ⟨cells,fixed,quiet⟩ := h
  have sym := (self_return_iff.mp cells).1
  rcases (reread_axis cells quiet fixed k t a kt).mp ka with za|⟨H,G,u,p,ku,ua⟩
  · have r : RawRead Q k k a a := reread_null sym za za
    have m := raw_transpose sym (reread_null (e:=a) (a:=k) sym za za).2.1
    have n := (reread_null (e:=k) (a:=a) sym za za).2.1
    exact ⟨a,a,r,⟨ka,raw_chain m n,.inl za⟩,n⟩
  have old := And.intro cells (And.intro fixed quiet)
  obtain ⟨v,r⟩ := table_read old kt u k
  have m := raw_flip (raw_transpose sym r.2.1)
  exact ⟨u,v,table_named old kt ((p.1.2.2 ku k).mp (.inl am_refl)),r,
    raw_second m (rb_shift_back (sc_swap sym (repeat_paired.mp p))) ku ua⟩

theorem table_return :
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ↔
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) := by
  refine ⟨table_recover,?_⟩
  rintro ⟨cells,fixed,quiet,order⟩ k x y live
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨t,kt⟩ := live.elim (fun h => h.symm ▸ (show ∃ t, Q e t from ⟨e,ee⟩)) (fun h => h)
  have old := And.intro cells (And.intro fixed quiet)
  obtain ⟨a,r⟩ := table_read old kt x y
  obtain ⟨u,v,ku,uv,vu⟩ := table_opposite old kt r.1
  have m := raw_chain r.2.1 (raw_flip vu)
  have unit := m Eq Eq (repeat_paired.mpr (sc_refl Q)) x v rfl rfl
  refine ⟨u,v,ku,uv,(Iff.intro (sym y x) (sym x y)).trans
    (unit.trans (raw_contact sym ee whole v u)),?_⟩
  intro H G p i j b xi yj
  have inv := reread_invariant.mp ((reread_transpose cells).mp order) H G p x y i j xi yj
  have back := raw_chain (raw_flip m) inv
  exact ⟨fun h => table_transfer (table_named old kt h.1) (raw_chain back h.2),
    fun h => ⟨h.1,raw_chain (raw_flip back) h.2.1⟩⟩

#print axioms table_read
#print axioms table_named
#print axioms table_opposite
#print axioms table_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

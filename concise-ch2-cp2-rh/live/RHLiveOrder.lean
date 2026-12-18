import RHLiveGraph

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


/-- The entire neighborhood of e is a clique. For any represented
    second input, starting at e always returns exactly the row of e. -/
theorem live_graph_value (sym : ∀ x y, Q x y → Q y x)
    (casesQ : ∀ x, Origin Q x ∨ Q x x)
    (meet : ∀ x y, Q x x → Q y y → ∃ t, Q x t ∧ Q y t)
    (ee : Q e e) (clique : ∀ i j, Q i e → Q j e → Q i j)
    (miss : ¬ Q f e) (de : Q d e) (df : Q d f)
    (ke : Q k e) (eb : Contact.A Q e b)
    (ft : Contact.A Q f t) (tb : Contact.Agree Q k t b) :
    CrossReading Q e f k e b v ↔ Contact.Row Q v e := by
  have kk := (casesQ k).resolve_left (fun z => z e ke)
  have ff := (casesQ f).resolve_left (fun z => z d (sym _ _ df))
  have ek := sym _ _ ke
  constructor
  · rintro ⟨_,_,ev,_,x,_,_,xe,_,xv⟩
    have xk := clique x k ((xe e (.inl am_refl)).mpr ee) ke
    have vk := (xv k (.inl am_refl)).mp xk
    exact (live_graph_axis casesQ meet ee ev).resolve_left (fun z => z k vk)
  intro row
  have x : ∃ x, Q x e ∧ Contact.Agree Q f x t := by
    rcases live_graph_axis casesQ meet ff ft with blank|tf
    · exact ⟨e,ee,live_graph_read sym casesQ meet ff
        ⟨fun ef => (miss (sym _ _ ef)).elim,fun h => (blank f h).elim⟩⟩
    exact ⟨d,de,live_graph_read sym casesQ meet ff ⟨fun _ => (tf f).mpr ff,fun _ => df⟩⟩
  obtain ⟨x,xe,xt⟩ := x
  exact ⟨.inl am_refl,eb,.inl row,t,x,ft,tb,
    live_graph_read sym casesQ meet ee ⟨fun _ => ee,fun _ => xe⟩,xt,
    live_graph_read sym casesQ meet kk ⟨fun _ => (row k).mpr ek,fun _ => clique x k xe ke⟩⟩

theorem live_graph_order (sym : ∀ x y, Q x y → Q y x)
    (casesQ : ∀ x, Origin Q x ∨ Q x x)
    (meet : ∀ x y, Q x x → Q y y → ∃ t, Q x t ∧ Q y t)
    (ee : Q e e) (clique : ∀ i j, Q i e → Q j e → Q i j) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  intro f d quiet de df k a b z u v ke az eu
  have miss := quiet e (.inl am_refl)
  have ee' := (casesQ d).resolve_left (fun h => h e de)
  have rep (w : X) (ew : Contact.A Q e w) : ∃ t, Contact.A Q f t ∧ Contact.Agree Q d t w := by
    rcases live_graph_axis casesQ meet ee ew with blank|row
    · exact ⟨w,.inr (fun h => Exists.elim h (fun i g => blank i g.2)),fun _ _ => Iff.rfl⟩
    exact ⟨f,.inl am_refl,live_graph_read sym casesQ meet ee'
      ⟨fun _ => (row d).mpr (sym _ _ de),fun _ => sym _ _ df⟩⟩
  have value {l i j y} (le : Q l e) (ei : Contact.A Q e i)
      (fy : Contact.A Q f y) (yi : Contact.Agree Q l y i) :=
    live_graph_value (v:=j) sym casesQ meet ee clique miss de df le ei fy yi
  obtain ⟨y,fy,ya⟩ := rep a az.1
  have ue := (value de az.1 fy ya).mp eu
  obtain ⟨w,fw,wz⟩ := rep z az.2.2.1
  have rhs := value (j:=v) de az.2.2.1 fw wz
  obtain ⟨_,eb,_,t,_,ft,tb,_⟩ := az
  have lhs := value (j:=v) ke eb ft tb
  exact ⟨fun h => rhs.mpr (lhs.mp (corner_name h ue am_refl am_refl)),
    fun h => corner_name (lhs.mpr (rhs.mp h)) (am_rev ue) am_refl am_refl⟩

#print axioms live_graph_value
#print axioms live_graph_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

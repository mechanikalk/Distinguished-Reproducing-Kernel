import RHLiveCriterion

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


/-- A graph with a loop at every live point and a shared neighbor
    for any two such points has only one live row per direction. -/
theorem live_graph_axis (casesQ : ∀ x, Origin Q x ∨ Q x x)
    (meet : ∀ x y, Q x x → Q y y → ∃ t, Q x t ∧ Q y t)
    (kk : Q k k) (kx : Contact.A Q k x) : Origin Q x ∨ Contact.Row Q x k := by
  rcases casesQ x with blank|xx
  · exact .inl blank
  exact .inr (kx.resolve_right (fun no => no (meet k x kk xx)))

theorem live_graph_read (sym : ∀ x y, Q x y → Q y x)
    (casesQ : ∀ x, Origin Q x ∨ Q x x)
    (meet : ∀ x y, Q x x → Q y y → ∃ t, Q x t ∧ Q y t)
    (kk : Q k k) (same : Q x k ↔ Q y k) : Contact.Agree Q k x y := by
  intro a ka
  rcases live_graph_axis casesQ meet kk ka with blank|row
  · exact ⟨fun xa => (blank x (sym _ _ xa)).elim,fun ya => (blank y (sym _ _ ya)).elim⟩
  exact ⟨fun xa => sym _ _ ((row y).mpr (sym _ _ (same.mp (sym _ _ ((row x).mp (sym _ _ xa)))))),
    fun ya => sym _ _ ((row x).mpr (sym _ _ (same.mpr (sym _ _ ((row y).mp (sym _ _ ya))))))⟩

/-- Every point path leaves its input row fixed. -/
theorem live_graph_path (casesQ : ∀ x, Origin Q x ∨ Q x x)
    (meet : ∀ x y, Q x x → Q y y → ∃ t, Q x t ∧ Q y t)
    (path : ContactPath Q a v x u) : Contact.Row Q x u := by
  rcases path.2 with ⟨bx,bu⟩|⟨_,_,_,_,t,s,_,xt,_,_,us⟩
  · exact fun i => ⟨fun h => (bx i h).elim,fun h => (bu i h).elim⟩
  have xx := (casesQ x).resolve_left (fun z => z t xt)
  exact am_rev ((live_graph_axis casesQ meet xx
    ((path.1 x).mp (.inl am_refl))).resolve_left (fun z => z s us))

/-- The identity comparison is exact in every live direction. -/
theorem live_graph_change (casesQ : ∀ x, Origin Q x ∨ Q x x)
    (meet : ∀ x y, Q x x → Q y y → ∃ t, Q x t ∧ Q y t)
    (kk : Q k k) (kv : Contact.Row Q k v) : ExactChange Q k v ∧ ContactPath Q k v k k := by
  have id (x : X) : ContactPath Q k v x x := by
    refine ⟨fun _ => Iff.rfl,?_⟩
    rcases casesQ x with blank|xx
    · exact .inl ⟨blank,blank⟩
    obtain ⟨t,kt,xt⟩ := meet k x kk xx
    exact .inr ⟨k,k,⟨.inl am_refl,k,k,kk,kk,.inl am_refl,(kv k).mp kk,kk⟩,
      .inl am_refl,t,t,kt,xt,.inl am_refl,kt,xt⟩
  refine ⟨⟨fun x => ⟨x,id x⟩,?_⟩,id k⟩
  intro t
  refine ⟨t,fun _ h => h,?_⟩
  intro x u xu a i j _ xi uj
  exact (live_graph_path casesQ meet xi t).symm.trans
    ((live_graph_path casesQ meet xu t).trans (live_graph_path casesQ meet uj t))

/-- A positive answer returns the reference and a negative answer
    returns the blank. -/
theorem live_graph_cells (sym : ∀ x y, Q x y → Q y x)
    (casesQ : ∀ x, Origin Q x ∨ Q x x)
    (meet : ∀ x y, Q x x → Q y y → ∃ t, Q x t ∧ Q y t)
    (zero : Origin Q o) (dec : ∀ a b, Q a b ∨ ¬ Q a b) :
    ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v := by
  intro k t x kt
  have kk := (casesQ k).resolve_left (fun z => z t kt)
  rcases dec x k with xk|miss
  · refine ⟨k,live_graph_read sym casesQ meet kk ⟨fun _ => kk,fun _ => xk⟩,
      ⟨fun _ => kk,fun _ => sym _ _ xk⟩,.inr ?_⟩
    intro y s ky ys
    have yy := (casesQ y).resolve_left (fun z => z s ys)
    have yk := (live_graph_axis casesQ meet kk ky).resolve_left (fun z => z s ys)
    have id := live_graph_change casesQ meet yy yk
    exact ⟨y,.inl (am_rev yk),id.2,id.1⟩
  exact ⟨o,live_graph_read sym casesQ meet kk
    ⟨fun h => (miss h).elim,fun h => (zero k h).elim⟩,
    ⟨fun h => (miss (sym _ _ h)).elim,fun h => (zero k h).elim⟩,.inl zero⟩

#print axioms live_graph_axis
#print axioms live_graph_read
#print axioms live_graph_path
#print axioms live_graph_change
#print axioms live_graph_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

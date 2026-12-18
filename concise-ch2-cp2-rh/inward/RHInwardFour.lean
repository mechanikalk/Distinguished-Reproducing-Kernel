import RHInwardHub

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The four subsets of two labels, with contact meaning nonempty
    intersection. Every point except the union has a perpendicular
    output. Even testing both marks and the blank misses the defect. -/
theorem inward_four :
    ∃ (Q : Bool × Bool → Bool × Bool → Prop) (e f o d : Bool × Bool),
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Q f f ∧ Origin Q o ∧ Q d e ∧ Q d f ∧
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) ∧
    (∀ x, Contact.A Q f x → ReachesUnit Q f x) ∧
    (∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    PathTurn Q f e e f ∧ PathTurn Q f e f e ∧ PathTurn Q f e o o ∧
    (∀ x, x = o ∨ x = e ∨ x = f ∨ x = d) ∧
    (¬ ∃ u, PathTurn Q f e d u) ∧ ¬ ∃ i K L, rax_solution Q i K L := by
  let X := Bool × Bool
  let e : X := (true,false)
  let f : X := (false,true)
  let d : X := (true,true)
  let o : X := (false,false)
  let Q (x y : X) := (x.1 = true ∧ y.1 = true) ∨ (x.2 = true ∧ y.2 = true)
  have sym (x y : X) (h : Q x y) : Q y x :=
    h.elim (fun k => .inl ⟨k.2,k.1⟩) (fun k => .inr ⟨k.2,k.1⟩)
  have all (x y : X) (h : Q x y) : Q x d :=
    h.elim (fun k => .inl ⟨k.1,rfl⟩) (fun k => .inr ⟨k.1,rfl⟩)
  have list (x : X) : x = o ∨ x = e ∨ x = f ∨ x = d := by
    obtain ⟨a,b⟩ := x
    cases a <;> cases b
    · exact .inl rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inl rfl)
    exact .inr (.inr (.inr rfl))
  have zero : Origin Q o := fun _ h =>
    h.elim (fun k => Bool.noConfusion k.1) (fun k => Bool.noConfusion k.1)
  have ee : Q e e := .inl ⟨rfl,rfl⟩
  have ff : Q f f := .inr ⟨rfl,rfl⟩
  have de : Q d e := .inl ⟨rfl,rfl⟩
  have df : Q d f := .inr ⟨rfl,rfl⟩
  have split (x : X) : Origin Q x ∨ Q x x := by
    rcases list x with rfl|rfl|rfl|rfl
    · exact .inl zero
    · exact .inr ee
    · exact .inr ff
    exact .inr (.inl ⟨rfl,rfl⟩)
  have first {x : X} (h : Q x e) : x.1 = true :=
    h.elim (fun k => k.1) (fun k => Bool.noConfusion k.2)
  have last {x : X} (h : Q x f) : x.2 = true :=
    h.elim (fun k => Bool.noConfusion k.2) (fun k => k.1)
  have agree {k x y : X} (kk : Q k k) (h : Q x k ↔ Q y k) :
      Contact.Agree Q k x y := by
    intro t kt
    rcases split t with z|tt
    · exact ⟨fun q => (z x (sym _ _ q)).elim,fun q => (z y (sym _ _ q)).elim⟩
    have eq := ge_touch (frame_direction.mp kt) (all _ _ kk) (all _ _ tt)
    exact (rw_column sym eq).symm.trans (h.trans (rw_column sym eq))
  have pos {k x y : X} (kk : Q k k) (hx : Q x k) (hy : Q y k) :=
    agree kk (x:=x) (y:=y) ⟨fun _ => hy,fun _ => hx⟩
  have no {k x y : X} (kk : Q k k) (hx : ¬ Q x k) (hy : ¬ Q y k) :=
    agree kk (x:=x) (y:=y) ⟨fun h => (hx h).elim,fun h => (hy h).elim⟩
  have fe : ¬ Q f e := fun h => Bool.noConfusion (first h)
  have ef : ¬ Q e f := fun h => fe (sym _ _ h)
  have dd : Q d d := .inl ⟨rfl,rfl⟩
  have total (x : X) : ∃ u, LocalStep Q e f x u := by
    have out : ∃ u, Q u e ∧ Contact.Agree Q f x u := by
      cases h : x.2 with
      | false => exact ⟨e,ee,no ff (fun r => Bool.noConfusion (h.symm.trans (last r))) ef⟩
      | true => exact ⟨d,de,pos ff (.inr ⟨h,rfl⟩) df⟩
    obtain ⟨u,ue,xu⟩ := out
    have blank (k : X) : Contact.A Q k o := .inr (fun ⟨t,_,h⟩ => zero t h)
    have unit (k : X) : Contact.A Q k k := .inl (fun _ => Iff.rfl)
    refine ⟨u,d,de,df,xu,?_⟩
    cases h : x.1 with
    | false =>
      exact ⟨o,o,e,e,blank _,no ee (fun r => Bool.noConfusion (h.symm.trans (first r))) (zero e),
        blank _,fun _ _ => Iff.rfl,ee,no ff (zero f) ef,unit _,fun _ _ => Iff.rfl,pos ee ue ee⟩
    | true =>
      exact ⟨e,f,d,e,unit _,pos ee (.inl ⟨h,rfl⟩) ee,unit _,
        pos dd (sym _ _ de) (sym _ _ df),de,pos ff ff df,unit _,pos dd (sym _ _ de) dd,pos ee ue ee⟩
  have lands {x u : X} (step : LocalStep Q e f x u) : Q u e := by
    obtain ⟨i,ie,if',_,_,_,c,v,_,_,_,_,ce,_,ev,vc,uv⟩ := step
    have ci : Q c i := .inl ⟨first ce,first ie⟩
    have vi := (vc i (.inl (fun _ => Iff.rfl))).mpr ci
    have r := ge_touch (frame_direction.mp ev) (all _ _ ee) (all _ _ vi)
    exact (uv e (.inl (fun _ => Iff.rfl))).mpr ((r e).mp ee)
  obtain ⟨_,axis,detect,read⟩ := inward_hub_tests sym ee all split
  have tests := inward_hub_tests sym ff all split
  have quiet (t : X) (et : Contact.A Q e t) (ft : Q f t) : False :=
    fe ((rw_column sym (ge_touch (frame_direction.mp et) (all _ _ ee)
      (all _ _ (sym _ _ ft)))).mpr ft)
  have quiet' (t : X) (ft : Contact.A Q f t) (et : Q e t) : False :=
    ef ((rw_column sym (ge_touch (frame_direction.mp ft) (all _ _ ff)
      (all _ _ (sym _ _ et)))).mpr et)
  refine ⟨Q,e,f,o,d,sym,ee,ff,zero,de,df,axis,tests.2.1,detect,inward_point sym zero detect,
    total,?_,⟨quiet,?_⟩,⟨quiet',?_⟩,⟨fun _ _ => zero _,?_⟩,list,?_,inward_hub all split⟩
  · intro k x a u v ke _ _ xu av
    exact pos ((split k).resolve_left (fun z => z e ke))
      (.inl ⟨first (lands xu),first ke⟩) (.inl ⟨first (lands av),first ke⟩)
  · intro p q pf qe miss
    have apart := miss p (.inl (fun _ => Iff.rfl))
    exact (read _ _ _ _).mpr
      ⟨fun h => (apart (.inr ⟨last (sym _ _ h),last pf⟩)).elim,
       fun h => (apart (.inl ⟨first qe,first h⟩)).elim⟩
  · intro p q pf qe _
    exact (read _ _ _ _).mpr ⟨fun _ => pf,fun _ => sym _ _ qe⟩
  · intro p q _ _ _
    exact (read _ _ _ _).mpr ⟨fun h => (zero q h).elim,fun h => (zero p (sym _ _ h)).elim⟩
  rintro ⟨u,h⟩
  have ue := ((read _ _ _ _).mp (h.2 f e ff ee quiet')).mpr (sym _ _ df)
  exact h.1 d (.inl (fun _ => Iff.rfl)) (all _ _ ue)

#print axioms inward_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

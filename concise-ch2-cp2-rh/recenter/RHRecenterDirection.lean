import RHRecenterLink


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

/-- Silence on a direction makes all its points agree transversely.
    Only the first reading rule is used. -/
theorem recenter_silent (back : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    ∀ k f i, Q f i → (∀ t, Contact.A Q k t → ¬ Q f t) →
      ∀ a b, Contact.A Q k a → Contact.A Q k b → Contact.Agree Q f a b := by
  obtain ⟨cells,fixed,quiet,_⟩ := table_recover back
  obtain ⟨sym,_,_,_,carry,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  intro k f i fi off a b ka kb j fj
  have neg {r : X} (kr : Contact.A Q k r) :=
    reach_quiet sym (pivot_flat sym carry) (pivot_transfer carry) fi off fj kr
  exact ⟨fun h => (neg ka (sym _ _ h)).elim,fun h => (neg kb (sym _ _ h)).elim⟩

/-- A pair ending in a blank can return to a pair ending in a live
    row only if that pair has a nonconstant common reading direction. -/
theorem recenter_live (silent : ∀ k f i, Q f i → (∀ t, Contact.A Q k t → ¬ Q f t) →
      ∀ a b, Contact.A Q k a → Contact.A Q k b → Contact.Agree Q f a b)
    (yt : Q y t) (zero : Origin Q o) (h : PairLink Q x y a o) :
    ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y := by
  let B := fun r s => Origin Q s ∨ ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k r s
  have good : B x y ↔ B a o := by
    apply h
    intro e _ f i fi off k r s p q _ rs ep eq _ _
    have miss := off e (.inl am_refl)
    exact ⟨fun _ => .inr ⟨f,i,e,fi,miss,silent e f i fi off p q ep eq⟩,
      fun _ => .inr ⟨f,i,e,fi,miss,rs⟩⟩
  exact (good.mpr (.inl zero)).resolve_left (fun z => z t yt)

theorem recenter_common (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y := by
  obtain ⟨back,ret⟩ := h
  obtain ⟨cells,fixed,quiet,_⟩ := table_recover back
  obtain ⟨sym,ee,point,resolve,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  have live (u v t : X) (vt : Q v t) : ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k u v := by
    obtain ⟨_,_,zero,link⟩ := (recenter_split.mp ret).1 u v t vt
    exact recenter_live (recenter_silent back) vt zero link
  intro x y
  rcases reach_cases point resolve y with zy|⟨t,yt⟩
  · rcases reach_cases point resolve x with zx|⟨s,xs⟩
    · exact ⟨e,e,x,ee,fun ex => zx e (sym _ _ ex),fun i _ =>
        ⟨fun h => (zx i h).elim,fun h => (zy i h).elim⟩⟩
    obtain ⟨k,i,j,ki,miss,same⟩ := live y x s xs
    exact ⟨k,i,j,ki,miss,fun t kt => (same t kt).symm⟩
  exact live x y t yt

/-- The positive half of unit return needs no consistency test
    beyond the first reading rule and a common direction. -/
theorem recenter_positive (back : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (common : ∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (hit : Q e b) :
    ProjectionLink Q e a e a b := by
  obtain ⟨cells,fixed,quiet,_⟩ := table_recover back
  have first := And.intro cells (And.intro fixed quiet)
  obtain ⟨sym,ee,_,_,carry,_⟩ := reread_recover first
  obtain ⟨o,zero⟩ := table_blank first common
  obtain ⟨f,s,fs,same⟩ := table_common common e o
  have fe (i : X) (fi : Contact.A Q f i) (ei : Q e i) := zero i ((same i fi).mp ei)
  have off (t : X) (et : Contact.A Q e t) (ft : Q f t) :=
    reach_quiet sym (pivot_flat sym carry) (pivot_transfer carry) ee fe et
      (.inl am_refl) (sym _ _ ft)
  have row := ge_touch (frame_direction.mp eb) ee (sym _ _ hit)
  exact transit_edge fs off ee (recenter_silent back e f s fs off a e ea (.inl am_refl))
    ea eb (fun _ _ => Iff.rfl) (fun i _ => row i)

#print axioms recenter_silent
#print axioms recenter_live
#print axioms recenter_common
#print axioms recenter_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

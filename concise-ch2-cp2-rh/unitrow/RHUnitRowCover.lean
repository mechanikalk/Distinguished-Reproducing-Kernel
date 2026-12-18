import RHRecenterClosure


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

/-- With a blank first endpoint the original pair projects with the
    very same first endpoint. Cancellation therefore identifies the
    second endpoint with a name on the projecting direction. -/
theorem unitrow_cover (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t)
    (hit : Q y t) : ∃ e f i, Q e e ∧ Contact.A Q e y ∧ Q f i ∧
      ∀ t, Contact.A Q e t → ¬ Q f t := by
  obtain ⟨o,_,zero,_⟩ := (recenter_split.mp ret).1 y y t hit
  obtain ⟨w,a,blank,link⟩ := (recenter_split.mp ret).1 o y t hit
  let B := fun r s => Origin Q s ∨ (Origin Q r →
    ∃ e f i, Q e e ∧ Contact.A Q e s ∧ Q f i ∧ ∀ u, Contact.A Q e u → ¬ Q f u)
  have same : B o y ↔ B a w := by
    apply link
    intro e ee f i fi off k r s p q ke rs _ eq _ sq
    refine ⟨fun _ => .inr (fun _ => ⟨e,f,i,ee,eq,fi,off⟩),fun _ => .inr ?_⟩
    intro zr
    have er : Contact.A Q e r := .inr (fun ⟨u,_,ru⟩ => zr u ru)
    have step := recenter_local ee (transit_edge fi off ke rs er eq (fun _ _ => Iff.rfl) sq)
    have row := recenter_cancel ret step
    exact ⟨e,f,i,ee,frame_direction.mpr (am_along (frame_direction.mp eq) (am_rev row)),fi,off⟩
  exact ((same.mpr (.inl blank)).resolve_left (fun zy => zy t hit)) zero

/-- Two silent directions suffice once they are transverse and
    the first is a unit. This uses only contact return. -/
theorem unitrow_zero (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t)
    (ee : Q e e) (fi : Q f i) (off : ∀ a, Contact.A Q e a → ¬ Q f a)
    (left : ∀ a, Contact.A Q e a → ¬ Q x a)
    (right : ∀ a, Contact.A Q f a → ¬ Q x a) : Origin Q x := by
  obtain ⟨o,_,z,_⟩ := (recenter_split.mp ret).1 x e e ee
  have eo : Contact.A Q e o := .inr (fun ⟨a,_,oa⟩ => z a oa)
  have eq {k : X} (no : ∀ a, Contact.A Q k a → ¬ Q x a) : Contact.Agree Q k x o :=
    fun a ka => ⟨fun xa => (no a ka xa).elim,fun oa => (z a oa).elim⟩
  have same : Contact.Agree Q f o x := fun a fa => (eq right a fa).symm
  have step := recenter_local ee (transit_edge fi off ee same eo eo (fun _ _ => Iff.rfl) (eq left))
  exact fun a xa => z a ((recenter_cancel ret step a).mp xa)

#print axioms unitrow_cover
#print axioms unitrow_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

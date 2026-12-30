import FplCubicRecovery

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e o a b : X} {E O A B : Y} {H : X → Y → Prop}

/-- The operations here are the relations recovered from the two tables.
    A single correspondence must work for all of them on the scalar axes. -/
def cc_scalar (Q : X → X → Prop) (e o : X) (R : Y → Y → Prop) (E O : Y)
    (T : X → Y → Prop) : Prop :=
  (∀ a A, T a A → Aligned Q e a ∧ Aligned R E A) ∧
  (∀ a, Aligned Q e a → ∃ A, T a A) ∧
  (∀ A, Aligned R E A → ∃ a, T a A) ∧ T e E ∧ T o O ∧
  (∀ {a b A B}, T a A → T b B → (SameRow Q a b ↔ SameRow R A B)) ∧
  ir_carry T (IntrinsicSum Q) (IntrinsicSum R) ∧
  ir_carry T (am_mul Q e o) (am_mul R E O) ∧
  (∀ {a b A B}, T a A → T b B → (am_star Q e o a b ↔ am_star R E O A B))

/-- Transport of the two paired motions also transports scalar adjoints. -/
theorem cc_star (d : Bridge Q R H) (de : H e E) (dz : H o O) (da : H a A) (db : H b B) :
    am_star Q e o a b ↔ am_star R E O A B := by
  constructor
  · rintro (⟨ao,bo⟩|⟨U,V,m,ea,be⟩)
    · exact .inl ⟨(ir_push_row d da dz).mp ao,(ir_push_row d db dz).mp bo⟩
    exact .inr ⟨_,_,rw_pair d m,⟨_,_,de,da,ea⟩,⟨_,_,db,de,be⟩⟩
  rintro (⟨ao,bo⟩|⟨U,V,m,ea,be⟩)
  · exact .inl ⟨(ir_push_row d da dz).mpr ao,(ir_push_row d db dz).mpr bo⟩
  exact .inr ⟨_,_,rw_pair d.flip m,⟨_,_,de,da,ea⟩,⟨_,_,db,de,be⟩⟩

/-- Allow either name for a blank. No function choosing representatives
    is needed to compare two already constructed frames. -/
theorem cc_blanks (d : Bridge Q R H) (de : H e E) (zo : Origin Q o) (zO : Origin R O)
    (sym : ∀ u v, R u v → R v u) : ∃ G, Bridge Q R G ∧ G e E ∧ G o O := by
  let G (x : X) (y : Y) := ∃ t, H x t ∧ SameRow R t y
  obtain ⟨k,dk⟩ := d.left o
  have blank : Origin R k := by
    intro v kv
    obtain ⟨x,dx⟩ := d.right v
    exact zo x ((d.edge dk dx).mpr kv)
  refine ⟨G,⟨?_,?_,?_⟩,⟨E,de,am_refl⟩,⟨k,dk,?_⟩⟩
  · intro x
    obtain ⟨y,dy⟩ := d.left x
    exact ⟨y,y,dy,am_refl⟩
  · intro y
    obtain ⟨x,dx⟩ := d.right y
    exact ⟨x,y,dx,am_refl⟩
  · rintro x y u v ⟨_,hx,sx⟩ ⟨_,hy,sy⟩
    exact (d.edge hx hy).trans ((dc_rows sym).edge sx sy)
  intro y
  exact ⟨fun h => (blank y h).elim,fun h => (zO y h).elim⟩

theorem cc_restrict (d : Bridge Q R H) (de : H e E) (dz : H o O) (ao : Aligned Q e o) :
    ∃ T, cc_scalar Q e o R E O T := by
  refine ⟨fun x y => Aligned Q e x ∧ H x y,?_,?_,?_,⟨am_unit,de⟩,⟨ao,dz⟩,?_,?_,?_,?_⟩
  · exact fun _ _ h => ⟨h.1,(ir_aligned d de h.2).mp h.1⟩
  · intro x ax
    obtain ⟨y,dy⟩ := d.left x
    exact ⟨y,ax,dy⟩
  · intro y ay
    obtain ⟨x,dx⟩ := d.right y
    exact ⟨x,(ir_aligned d de dx).mpr ay,dx⟩
  · exact fun hx hy => ir_push_row d hx.2 hy.2
  · exact fun hx hy hz => ir_carry_sum d hx.2 hy.2 hz.2
  · exact fun hx hy hz => un_mul d de dz hx.2 hy.2 hz.2
  exact fun hx hy => cc_star d de dz hx.2 hy.2

#print axioms cc_scalar
#print axioms cc_star
#print axioms cc_blanks
#print axioms cc_restrict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

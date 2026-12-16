import ReturnReadingFrame

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Two rows silent in both directions coincide, even before finding an empty row.
Pull both rows back onto the contact set of e. -/
theorem cpx_quiet (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (q : sx_quiet Q e f) (nf : ¬ Origin Q f)
    (proj : ∀ x y, Q x e → Q y e → Same Q f x y → SameRow Q x y)
    (ex : sx_quiet Q e x) (fx : sx_quiet Q f x)
    (ey : sx_quiet Q e y) (fy : sx_quiet Q f y) : SameRow Q x y := by
  obtain ⟨a,ax⟩ := step.1.onto x
  obtain ⟨b,by'⟩ := step.1.onto y
  have contact := (ex_contact_of sym step q).2
  apply dc_parallel_row sym step.1 ax by'
  apply proj _ _ ((contact _ _ ax).mpr ex) ((contact _ _ by').mpr ey)
  apply (step.1.compare nf ax by').mpr
  exact fun t rt => ⟨fun h => (fx _ rt h).elim,fun h => (fy _ rt h).elim⟩

/-- A full radial orbit would force the reference to be stationary. -/
theorem cpx_fixed (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (nf : ¬ Origin Q f)
    (proj : ∀ x y, Q x e → Q y e → Same Q f x y → SameRow Q x y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a) : ¬¬ rb_still Q e := by
  have turn := lc_weak sym axes loc
  have back := lc_reverse sym axes turn q
  have pt : ¬¬ ∃ y, sx_quiet Q e y ∧ sx_quiet Q f y := by
    intro bad
    obtain ⟨a,r,ea⟩ := (mt_decide sym step q e).resolve_right (fun s => bad ⟨e,s,back⟩)
    have off : ¬ Aligned Q e f := fun al =>
      lc_along sym axes turn (total_aligned_flip al) q a r ea
    have fa := lc_along sym axes turn (show Aligned Q e a from ⟨a,r,fun _ => Iff.rfl⟩) back
    exact lc_common sym step turn axes q off (sym _ _ ea) fa
      (fun y ey fy => bad ⟨y,ey,fy⟩)
  intro bad
  apply pt
  rintro ⟨y,ey,fy⟩
  have fixed : rb_still Q y := fun _ _ p _ yz =>
    cpx_quiet sym step q nf proj ey fy (oc_quiet sym p yz ey) (oc_quiet sym p yz fy)
  have lift (a : X) (D : X → X → Prop) (d : Bridge Q Q D) (ya : D y a)
      (ea : Aligned Q e a) : rb_still Q e := by
    have fixedA : rb_still Q a := by
      intro H J p z az
      obtain ⟨w,wz⟩ := d.right z
      exact (ir_push_row d ya wz).mp
        (fixed _ _ (ir_pair d.flip p) w ⟨a,z,ya,wz,az⟩)
    obtain ⟨_,_,p,v⟩ := ex_cover_axis axes ea
    intro H J h z ez t
    exact (fixedA _ _ (rb_shift_back p) _ v t).symm.trans
      (fixedA _ _ (sc_join (rb_shift_back p) h) _ ⟨e,v,ez⟩ t)
  apply turn y
  rintro ⟨a,D,d,ya,ea⟩
  exact bad (lift a D d ya ea)

#print axioms cpx_quiet
#print axioms cpx_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

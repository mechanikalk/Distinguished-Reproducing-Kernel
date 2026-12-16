import ReturnOrbitContact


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

/-- With silence at f preserved at the marked step, it is preserved everywhere. -/
theorem rad_preserve (step : ex_shift Q e o M) (nf : ¬ Origin Q f)
    (fo : sx_quiet Q f o) (fe : sx_quiet Q f e) (xy : M x y) :
    sx_quiet Q f x ↔ sx_quiet Q f y := by
  have test := step.1.compare nf xy step.2.1
  constructor
  · intro fx t rt yt
    exact fe t rt ((test.mp (fun w rw =>
      ⟨fun i => (fx w rw i).elim,fun i => (fo w rw i).elim⟩) t rt).mp yt)
  intro fy t rt xt
  exact fo t rt ((test.mpr (fun w rw =>
    ⟨fun i => (fy w rw i).elim,fun i => (fe w rw i).elim⟩) t rt).mp xt)

/-- Only the incoming comparison with e needs an isolation test. -/
theorem rad_quiet_row (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (q : sx_quiet Q e f) (nf : ¬ Origin Q f) (fo : sx_quiet Q f o) (back : sx_quiet Q f e)
    (pin : ∀ z, sx_quiet Q f z → Q z e → z=u)
    (ex : sx_quiet Q e x) (fx : sx_quiet Q f x)
    (ey : sx_quiet Q e y) (fy : sx_quiet Q f y) : SameRow Q x y := by
  obtain ⟨a,ax⟩ := step.1.onto x
  obtain ⟨b,by'⟩ := step.1.onto y
  have c := (ex_contact_of sym step q).2
  have au := pin a ((rad_preserve step nf fo back ax).mpr fx) ((c _ _ ax).mpr ex)
  have bu := pin b ((rad_preserve step nf fo back by').mpr fy) ((c _ _ by').mpr ey)
  exact dc_parallel_row sym step.1 ax by' (au.trans bu.symm ▸ (show SameRow Q a a from fun _ => Iff.rfl))

/-- Under full coverage, the two silent directions share a fixed row.
Transporting it back fixes the reference. -/
theorem rad_fixed (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (nf : ¬ Origin Q f) (fo : sx_quiet Q f o) (back : sx_quiet Q f e)
    (pin : ∀ z, sx_quiet Q f z → Q z e → z=u)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a) : ¬¬ rb_still Q e := by
  have turn := lc_weak sym axes loc
  have pt : ∃ x, sx_quiet Q e x ∧ sx_quiet Q f x := by
    rcases mt_decide sym step q e with ⟨t,rt,et⟩|silent
    · obtain ⟨x,tx⟩ := step.1.total t
      refine ⟨x,((ex_contact_of sym step q).2 _ _ tx).mp (sym _ _ et),?_⟩
      exact (rad_preserve step nf fo back tx).mp
        (lc_along sym axes turn (show Aligned Q e t from ⟨t,rt,fun _ => Iff.rfl⟩) back)
    exact ⟨e,silent,back⟩
  obtain ⟨y,ey,fy⟩ := pt
  have fixed : rb_still Q y := fun _ _ p _ yz =>
    rad_quiet_row sym step q nf fo back pin ey fy
      (oc_quiet sym p yz ey) (oc_quiet sym p yz fy)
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
  intro bad
  apply turn y
  rintro ⟨a,D,d,ya,ea⟩
  exact bad (lift a D d ya ea)

#print axioms rad_preserve
#print axioms rad_quiet_row
#print axioms rad_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

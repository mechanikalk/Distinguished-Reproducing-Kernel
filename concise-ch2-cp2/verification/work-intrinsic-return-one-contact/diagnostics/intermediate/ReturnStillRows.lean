import ReturnMotionBlank
import ReturnEntryDirection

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

/-- If all paired probes act trivially at the reference, then
every paired probe fixes every row, including every joint silence. -/
theorem still_rows (h : pmx_base Q e o M) (fixed : rb_still Q e) :
    ∀ x, rb_still Q x := by
  have mark := (pmr_exception h).2.2.2
  have axis := (pmr_still h fixed).2.2.2.2.1
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := h
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  have upgrade : ∀ V a b, pmv_turn Q V a b → Bridge Q Q V :=
    fun _ _ _ => pmv_bridge sym (pmv_axis r) out
  have v := upgrade D f e d
  have proj : ∀ x y u v, M x u → M y v → Q x e → Q y e →
      sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y := by
    intro x y u w xu yw xe ye fu fw
    obtain ⟨a,V,k,ea,s⟩ := turn x u xu xe
    obtain ⟨b,l,eb⟩ := s fu y w yw ye fw
    exact pmx_project r xe ye (upgrade _ _ _ k) k.1 ea l.1 eb
  have joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
      sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
    intro x y ex fx ey fy
    obtain ⟨a,ax⟩ := step.1.2.1 x
    obtain ⟨b,by'⟩ := step.1.2.1 y
    have contact := (pmx_contact sym step q).2
    exact pmx_row sym step.1 ax by'
      (proj a b x y ax by' ((contact _ _ ax).mpr ex) ((contact _ _ by').mpr ey) fx fy)
  have see (x : X) : rb_still Q x ∨ sx_quiet Q e x := by
    rcases pmx_decide sym step q x with ⟨t,rt,xt⟩|off
    · rcases axis t rt with rfl|rfl
      · exact .inl (rb_still_next sym fixed (sym _ _ xt))
      exact .inl (rb_still_next sym mark (sym _ _ xt))
    exact .inr off
  intro x
  rcases see x with s|ex
  · exact s
  obtain ⟨i,xi⟩ := v.left x
  rcases see i with s|ei
  · intro H J p y xy
    obtain ⟨j,yj⟩ := v.left y
    exact (ir_push_row v xi yj).mpr (s _ _ (ir_pair v p) j ⟨x,y,xi,yj,xy⟩)
  have fx := rr_quiet v.flip d.1 xi ei
  exact fun _ _ p _ xy => joint _ _ ex fx (oc_quiet sym p xy ex) (oc_quiet sym p xy fx)

/-- In the stationary case the entire observable is the original bit.
No choice of two cells with the same bit can distinguish them. -/
theorem still_bits (h : pmx_base Q e o M) (fixed : rb_still Q e) :
    ent_same Q x y u v ↔ (Q x y ↔ Q u v) := by
  have rows := still_rows h fixed
  obtain ⟨sym,step,f,D,q,d,r,_⟩ := h
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  refine ⟨ent_forget,?_⟩
  intro bit H J p
  have exactPair := pmv_reflect sym (pmv_axis r) out p
  have read (a b : X) : Chain H Q a b ↔ Q a b := by
    obtain ⟨i,ai⟩ := p.1.1 a
    exact (ent_row exactPair ai).trans (rows a H J exactPair i ai b).symm
  exact (read x y).trans (bit.trans (read u v).symm)

/-- Asymmetry can be observed anywhere. Neither cell has to
contain the reference label. -/
theorem still_asymmetry :
    (pmx_base Q e o M ∧ rg_recur Q M ∧ ∃ x y, ¬ ent_same Q x y y x) ↔
      cpx_base Q e o M ∧ rg_recur Q M := by
  constructor
  · rintro ⟨h,r,x,y,p⟩
    have move : ¬ rb_still Q e := fun fixed =>
      p ((still_bits h fixed).mpr ⟨h.1 x y,h.1 y x⟩)
    exact ⟨(pmr_read h move).1,r⟩
  rintro ⟨b,r⟩
  exact ⟨pmx_restore b,r,e,ent_directed b r⟩

/-- A strict refinement of the incidence bit anywhere suffices,
without even requiring the cells to be transposes of each other. -/
theorem still_refinement :
    (pmx_base Q e o M ∧ rg_recur Q M ∧
      ¬ ∀ x y u v, (Q x y ↔ Q u v) → ent_same Q x y u v) ↔
      cpx_base Q e o M ∧ rg_recur Q M := by
  constructor
  · rintro ⟨h,r,bad⟩
    have move : ¬ rb_still Q e := fun fixed =>
      bad fun _ _ _ _ => (still_bits h fixed).mpr
    exact ⟨(pmr_read h move).1,r⟩
  rintro ⟨b,r⟩
  obtain ⟨t,miss⟩ := ent_directed b r
  exact ⟨pmx_restore b,r,fun all => miss (all _ _ _ _ ⟨b.1 _ _,b.1 _ _⟩)⟩

#print axioms still_rows
#print axioms still_bits
#print axioms still_asymmetry
#print axioms still_refinement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

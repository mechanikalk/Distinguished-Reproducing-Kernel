import ReturnParallelLabReflect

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

/-- Compare the contacts of e only when their images are silent
on f. Each individual contact must also admit a turn. -/
def pmx_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_step Q e o M ∧
  ∃ f D, sx_quiet Q e f ∧ pmv_turn Q D f e ∧ pmv_keep Q e o D ∧
    ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b)

theorem pmx_restore (h : cpx_base Q e o M) : pmx_base Q e o M := by
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := h
  have nf := pmv_live d (ex_live_e sym step)
  refine ⟨sym,⟨pmx_of step.1,step.2⟩,f,D,q,d,r,?_⟩
  intro x u xu xe
  obtain ⟨V,t⟩ := turn x xe
  obtain ⟨a,p,ea⟩ := t x xe (fun _ _ => Iff.rfl)
  refine ⟨a,V,p,ea,?_⟩
  intro fu y v yv ye fv
  exact t y ye ((step.1.compare nf xu yv).mpr
    (fun w rw => ⟨fun h => (fu w rw h).elim,fun h => (fv w rw h).elim⟩))

theorem pmx_project (r : pmv_keep Q e o D) (xe : Q x e) (ye : Q y e)
    (v : Bridge Q Q V) (xa : V x a) (ea : Aligned Q e a)
    (yb : V y b) (eb : Aligned Q e b) : SameRow Q x y := by
  obtain ⟨w,ew⟩ := v.left e
  have aw := (v.edge xa ew).mp xe
  have bw := (v.edge yb ew).mp ye
  apply (ir_push_row v xa yb).mpr
  rcases pmv_cover (pmv_axis r) ea with oa|⟨_,_,p,h⟩
  · rcases pmv_cover (pmv_axis r) eb with ob|⟨_,_,p,h⟩
    · exact fun t => (oa t).symm.trans (ob t)
    exact ge_touch ((p.1.2.2 h a).mp (total_aligned_flip ea)) aw bw
  exact ge_touch (total_aligned_flip ((p.1.2.2 h b).mp (total_aligned_flip eb))) aw bw

/-- The same witness that distinguishes the two readings rules
out a stationary axis before any reverse displacement is available. -/
theorem pmx_read (h : pmx_base Q e o M)
    (p : pmv_pair Q P J) (ei : P e i) (je : J j e) (it : Q i t) (jt : ¬ Q j t) :
    cpx_base Q e o M ∧ ∀ A, pmx_map Q A → Generation.Parallel Q A := by
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := h
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  have upgrade : ∀ V a b, pmv_turn Q V a b → Bridge Q Q V :=
    fun _ _ _ => pmv_bridge sym (pmv_axis r) out
  have v := upgrade D f e d
  have keep : rg_keep Q e o D := by
    intro a ra
    rcases r _ ra with eq|⟨H,J',u,k⟩
    · exact .inl eq
    exact .inr ⟨H,J',pmv_reflect sym (pmv_axis r) out u,k⟩
  have move : ¬ rb_still Q e := by
    intro still
    have both := pmv_reflect sym (pmv_axis r) out p
    have irow := still _ _ both _ ei
    have jrow := still _ _ (rb_shift_back (sc_swap sym both)) _ je
    exact jt ((jrow t).mp ((irow t).mpr it))
  have loc : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
    intro x xe
    obtain ⟨u,xu⟩ := step.1.1 x
    obtain ⟨a,V,k,ea,_⟩ := turn x u xu xe
    exact ⟨a,V,upgrade V x a k,k.1,ea⟩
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
  have stage := pmx_stage_of sym step loc q v d.1 (rg_keep_axis keep).1 move proj joint
  have all : ∀ A, pmx_map Q A → Generation.Parallel Q A :=
    fun _ => pmx_reflect stage step.1 step.2.1
  have zero := stage.2.1
  have seen (x : X) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x :=
    fun z xz => zero z ((joint x o ex fx (fun k _ => zero k) (fun k _ => zero k) z).mp xz)
  exact ⟨cpx_restore ⟨sym,⟨all M step.1,step.2⟩,loc,f,D,q,v,d.1,seen,keep⟩,all⟩


#print axioms pmx_base
#print axioms pmx_restore
#print axioms pmx_project
#print axioms pmx_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

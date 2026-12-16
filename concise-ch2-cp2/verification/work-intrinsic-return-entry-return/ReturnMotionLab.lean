import ReturnParallelLabDatum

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

/-- No distinguished scalar action is needed for reflection. It is
enough that some paired action moves the reference row. -/
theorem pmr_read (h : pmx_base Q e o M)
    (move : ¬ rb_still Q e) :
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



/-- An additional row disjoint from the reference row suffices.
It need only be distinct from the candidate origin. -/
theorem pmr_move (h : pmx_base Q e o M)
    (miss : ∃ a, a ≠ o ∧ ¬ ∃ z, Q e z ∧ Q a z) : ¬ rb_still Q e := by
  obtain ⟨sym,step,f,D,q,d,r,_⟩ := h
  have ne := pmx_live sym step
  have out := ge_off sym (pmv_live d ne) q
  obtain ⟨a,na,dis⟩ := miss
  obtain ⟨H,J,p,ea⟩ := (pmv_axis r a (.inr dis)).resolve_left na
  intro fixed
  have row := fixed _ _ (pmv_reflect sym (pmv_axis r) out p) _ ea
  exact ne fun t et => dis ⟨t,et,(row t).mp et⟩

theorem pmr_miss (h : cpx_base Q e o M) (r : rg_recur Q M) :
    ∃ a, a ≠ o ∧ ¬ ∃ z, Q e z ∧ Q a z := by
  have zero := (rdr_geometry (cpx_read h)).1
  obtain ⟨P,J,i,j,t,p,ei,je,it,jt⟩ := cpx_witness h r
  obtain ⟨upgrade,k,ek⟩ := cpx_pairs h
  obtain ⟨a,ra,ai⟩ := p.1.aligned ei
  rcases ra with rfl|miss
  · obtain ⟨b,rb,bj⟩ := (rb_shift_back (sc_swap h.1 (upgrade _ _ p))).1.aligned je
    rcases rb with rfl|miss
    · exact (jt ((bj t).mp ((ai t).mpr it))).elim
    obtain ⟨w,wk⟩ := p.1.2.1 k
    have jw := h.1 _ _ (((upgrade _ _ p).2.2 wk je).mpr (h.1 _ _ ek))
    exact ⟨j,fun eq => zero w (eq ▸ jw),fun ⟨u,eu,ju⟩ => miss ⟨u,eu,(bj u).mpr ju⟩⟩
  exact ⟨i,fun eq => zero t (eq ▸ it),fun ⟨u,eu,iu⟩ => miss ⟨u,eu,(ai u).mpr iu⟩⟩

theorem pmr_marked :
    (pmx_base Q e o M ∧ rg_recur Q M ∧
       ∃ a, a ≠ o ∧ ¬ ∃ z, Q e z ∧ Q a z) ↔
      cpx_base Q e o M ∧ rg_recur Q M :=
  ⟨fun ⟨h,r,m⟩ => ⟨(pmr_read h (pmr_move h m)).1,r⟩,
    fun ⟨h,r⟩ => ⟨pmx_restore h,r,pmr_miss h r⟩⟩
#print axioms pmr_read
#print axioms pmr_move
#print axioms pmr_miss
#print axioms pmr_marked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

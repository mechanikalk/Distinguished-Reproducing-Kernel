import ReturnOneRecovery

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B C G H J P T U V : X → X → Prop} {r q : X}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Two cells either have a common positive probe, or both miss
every point on the corresponding radial line. -/
def ts_cell (Q : X → X → Prop) (u x e y : X) :=
  (sx_quiet Q u x ∧ sx_quiet Q e y) ∨
    ∃ H J, pmv_pair Q H J ∧ Chain H Q u x ∧ Chain H Q e y

theorem ts_probe (base : cpx_base Q e o M) (nu : ¬ Origin Q u)
    (rt : Radial Q u t) (hit : Q x t) :
    ∃ H J, pmv_pair Q H J ∧ H u t := by
  obtain ⟨zero,ne,axis,_⟩ := ent_facts base
  obtain ⟨a,D,d,ua,ea⟩ := (rdr_geometry (cpx_read base)).2.1.1 u
  obtain ⟨b,tb,_,rb⟩ := d.ray ua rt
  have ra := co_radial axis ne ea
  have eb := co_radial axis ne
    (show Aligned Q e b from by
      obtain ⟨_,_,p,pa⟩ := ((axis a ra).resolve_left
        (fun eq => nu ((d.origin ua).mpr (eq.symm ▸ zero)))).1
      exact total_aligned_flip ((p.1.2.2 pa b).mpr
        (total_aligned_flip ⟨b,rb,fun _ => Iff.rfl⟩)))
  obtain ⟨_,_,m,ab⟩ := ent_between axis ra (fun eq => nu ((d.origin ua).mpr (eq.symm ▸ zero)))
    eb (fun eq => (d.origin tb).mpr (eq.symm ▸ zero) x (base.1 _ _ hit))
  exact ⟨_,_,pmv_of (ir_pair d.flip m),a,b,ua,tb,ab⟩

theorem ts_silent (base : cpx_base Q e o M) (nu : ¬ Origin Q u) :
    sx_quiet Q u x ↔ ∀ H J, pmv_pair Q H J → ¬ Chain H Q u x := by
  constructor
  · rintro q H J p ⟨b,ub,bx⟩
    have a : Aligned Q u b := (p.1.2.2 ub u).mp ⟨u,.inl rfl,fun _ => Iff.rfl⟩
    obtain ⟨c,rc,r⟩ := a
    exact q c rc (base.1 _ _ ((r _).mpr bx))
  intro h t rt xt
  obtain ⟨_,_,p,ut⟩ := ts_probe base nu rt xt
  exact h _ _ p ⟨t,ut,base.1 _ _ xt⟩

theorem ts_cell_iff (base : cpx_base Q e o M) (nu : ¬ Origin Q u) (nk : ¬ Origin Q k) :
    ts_cell Q u x k y ↔ ent_same Q u x k y := by
  constructor
  · rintro (⟨a,b⟩|⟨H,J,p,i,j⟩)
    · exact fun _ _ p => ⟨fun t => ((ts_silent base nu).mp a _ _ p t).elim,
        fun t => ((ts_silent base nk).mp b _ _ p t).elim⟩
    exact (ent_value base p i).mpr j
  intro c
  rcases ent_detect base u x with ⟨_,_,p,i⟩|n
  · exact .inr ⟨_,_,p,i,(c _ _ p).mp i⟩
  exact .inl ⟨(ts_silent base nu).mpr n,(ts_silent base nk).mpr
    (fun _ _ p i => n _ _ p ((c _ _ p).mpr i))⟩

theorem ts_direction (base : cpx_base Q e o M) (nu : ¬ Origin Q u)
    (same : ent_same Q u x u y) : Same Q u x y := by
  intro t rt
  constructor
  · intro xt
    obtain ⟨_,_,p,ut⟩ := ts_probe base nu rt xt
    exact base.1 _ _ ((ent_forget (ent_move base p ut ut same)).mp (base.1 _ _ xt))
  intro yt
  obtain ⟨_,_,p,ut⟩ := ts_probe base nu rt yt
  exact base.1 _ _ ((ent_forget (ent_move base p ut ut same)).mpr (base.1 _ _ yt))

theorem ts_axes (base : cpx_base Q e o M) (nf : ¬ Origin Q f) (q : sx_quiet Q e f) :
    Generation.Separates Q e f := by
  obtain ⟨zero,ne,axis,k,rk,ek⟩ := ent_facts base
  refine cf_four_separate (rdr_geometry (cpx_read base)).2.2 (ex_live_e base.1 base.2.1) nf ?_
  intro ef
  obtain ⟨⟨_,_,p,t⟩,_⟩ := (axis _ (co_radial axis ne ef)).resolve_left
    (fun eq => nf (eq.symm ▸ zero))
  exact oc_quiet base.1 (rb_shift_back p) t q k rk ek

#print axioms ts_cell
#print axioms ts_probe
#print axioms ts_silent
#print axioms ts_cell_iff
#print axioms ts_direction
#print axioms ts_axes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

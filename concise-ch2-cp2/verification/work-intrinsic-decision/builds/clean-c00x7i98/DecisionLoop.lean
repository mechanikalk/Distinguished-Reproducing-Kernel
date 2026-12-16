import DecisionObservation

/- Separate the legacy unswept problem. A self-incidence would also
   encode the binary decision, via two simultaneous observations. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral)
open PencilMoves (drawn_axis product_axis)

open NativeIncidenceDiagram (Drawn)

theorem joint_limit_wlpo (h : Three Q e f i) {U V : Nat → X}
    (u : PointRapidTo Q e f i U x) (v : PointRapidTo Q e f i V y)
    (miss : ∀ n, U n=x → V n=y → False) (bits : Nat → Bool) :
    (∀ n, bits n = false) ∨ ¬ (∀ n, bits n = false) := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,_,ra,fa,ha⟩ := stopped_output h u bits
  obtain ⟨_,_,rb,fb,hb⟩ := stopped_output h v bits
  rcases p.axis_split r ra (rapid_separation h u u.2).1 with ax|ne
  · rcases p.axis_split r rb (rapid_separation h v v.2).1 with by'|ne
    · left
      intro n
      cases hit : bits n with
      | false => rfl
      | true => exact False.elim (miss _ ((ha n hit).symm.trans ax) ((hb n hit).symm.trans by'))
    · exact .inr (fun no => ne (fb no))
  · exact .inr (fun no => ne (fa no))

theorem path_misses (h : Three Q e f i) (sum : PathSum Q e f x y z)
    (hz : Origin Q z) (dx : Drawn Q e f i x) (dy : Drawn Q e f i y) : False := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨w,_,_,_,mul,nx,nw,add,zero⟩ := sum
  have dw := dx.product dy mul
  obtain ⟨a,grid⟩ := p.make x w (drawn_axis r dx) (drawn_axis r dw)
  exact h.drawn_no_loop (x:=a) ⟨x,w,grid,dx,dw⟩
    ((h.edge_pairing (h.norm_pairing grid nx nw add)).mpr ⟨z,hz,zero⟩)

theorem loop_wlpo (h : Three Q e f i) (loop : Q x x) (bits : Nat → Bool) :
    (∀ n, bits n = false) ∨ ¬ (∀ n, bits n = false) := by
  obtain ⟨u,v,_,⟨U,hu⟩,⟨V,hv⟩,sum,hz⟩ := path_of_loop h loop
  obtain ⟨_,eu,_⟩ := hu.1
  obtain ⟨_,ev,_⟩ := hv.1
  refine joint_limit_wlpo h hu hv ?_ bits
  intro n ux vy
  obtain ⟨a,_,du⟩ := eu n
  obtain ⟨b,_,dv⟩ := ev n
  exact path_misses h sum hz ⟨a,ux ▸ du⟩ ⟨b,vy ▸ dv⟩

theorem unswept_boundary (h : Three Q e f i)
    (no : ¬ ∀ bits : Nat → Bool, (∀ n, bits n = false) ∨ ¬ (∀ n, bits n = false)) :
    RowPoint.MetricLaws Q e f ∧ (MetricLaws Q e f ↔ StableEquality X) ∧
      ¬ (∃ z, Numeral Q e f 3 z ∧ Represented Q e f z) ∧ ¬ Sweep Q e := by
  have clean : ∀ x, ¬ Q x x := fun _ loop => no (loop_wlpo h loop)
  exact ⟨h.row_laws_iff.mpr clean,
    ⟨h.stable_of_metric,fun s => h.metric_iff_clean_stable.mpr ⟨clean,s⟩⟩,
    fun ⟨_,num,_,nx⟩ => no (third_wlpo h num nx),fun sw => no (sweep_wlpo h sw)⟩

#print axioms joint_limit_wlpo
#print axioms path_misses
#print axioms loop_wlpo
#print axioms unswept_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

import BinaryReturnNearRaw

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

local notation "L" => Links K
variable {U V : X → X → Prop}

theorem bn_watch (g : br_base K e f o)
    (det : rl_detect L e f) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e x) (tilt : rn_tilt K e f) :
    on_sight K e f := by
  obtain ⟨t,pt,et⟩ := bn_probe g ho cov ex
  intro z
  rcases lr_touch ho cov et pt (g.1 z) with ⟨a,pa,za⟩|zo
  · exact .inr ⟨a,.inl pa,za⟩
  obtain ⟨A,sl,oe⟩ := g.2.2
  obtain ⟨w,zw⟩ := sl.total z
  have ew := (sl.compare (fun h => h t et) oe zw).mp (flip zo)
  have wt := (total_on_line ew pt.aligned).mp et
  obtain ⟨M,N,m,et'⟩ := pt
  obtain ⟨y,yw⟩ := m.2.1.2.1 w
  rcases tilt y ((m.link et' yw).mpr (links_swap wt)) with ay|⟨v,pv,yv⟩
  · have aw := (m.2.1.2.2 yw e).mp ay
    have pw := (cov w aw).resolve_left (fun eq => ho t (eq ▸ wt))
    have fo : Same L f z o := by
      intro b rb
      exact ⟨fun zb => (bn_cross ho g ⟨_,rb,fun _ => Iff.rfl⟩ pw
        (links_swap ((sl.along zw b rb).mp zb))).elim,fun ob => (ho b ob).elim⟩
    exact .inl (fun k zk => ho k ((det _ _ zo fo k).mp zk))
  obtain ⟨b,vb⟩ := m.1.1 v
  have pb := pair_then pv ⟨_,_,m,vb⟩
  exact .inr ⟨b,.inr pb,(total_on_line (sl.along zw) pb.aligned).mpr
    ((m.swap.link yw vb).mp yv)⟩

theorem bn_vertical (g : br_base K e f o)
    (det : rl_detect L e f) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e x) (view : on_sight K e f) :
    on_vertical K e f o := by
  obtain ⟨t,p,ft⟩ := (view f).resolve_left (bn_live ho g ex)
  have pt := p.resolve_left (fun pe => bn_cross ho g (pair_self K f).aligned pe ft)
  intro z oz
  rcases view z with hz|⟨a,p,za⟩
  · exact .inl ((cov z ⟨_,zero_axis hz,fun _ => Iff.rfl⟩).resolve_right
      (fun pe => pe.live (fun h => h x ex) hz))
  have pa := p.resolve_left (fun pe => ho a ((total_on_line oz pe.aligned).mpr za))
  obtain ⟨b,pb,ab⟩ := lg_move ft pt pa
  have bz := det _ _ (link (flip (bn_zero ho cov g pb.aligned)) oz)
    (rn_lock pa (links_swap ab) za)
  exact .inr (pair_then pb (bn_row g bz))

theorem bn_vpin (det : rl_detect L e f) (g : br_base K e f o)
    (ho : Origin L o) (cov : AxisCover K e o) (vt : on_vertical K e f o) :
    on_pin K e f := by
  have axis {k : X} (c : AxisCover K k o) {u v : X} (test : on_read K u k v k) :
      Same L k u v := by
    intro z rz
    rcases c z ⟨z,rz,fun _ => Iff.rfl⟩ with eq|p
    · subst z
      exact ⟨fun hit => (ho _ (links_swap hit)).elim,fun hit => (ho _ (links_swap hit)).elim⟩
    exact on_same test p
  exact fun _ _ h => det _ _ (axis cov h.1)
    (axis (fun z az => vt z (bn_zero ho cov g az)) h.2)

#print axioms bn_watch
#print axioms bn_vertical
#print axioms bn_vpin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint


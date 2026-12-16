import ObservedEntry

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


variable {S T : X → Prop}

local notation "L" => Links K
variable {U V : X → X → Prop}


/-- At points seen by e, test only for axial alignment or a contact
    with a transverse probe. No transverse orbit coverage is specified. -/
def rn_tilt (K : X → X → X → Prop) (e f : X) :=
  ∀ x, Links K e x → Aligned (Links K) e x ∨
    ∃ v, Partner K f v ∧ Links K x v

/-- Shift an unseen point to a horizontal level with known contact.
    There it is visible in the single neighborhood after a paired
    change of the two arguments. -/
theorem rn_watch (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e x) (tilt : rn_tilt K e f) :
    on_sight K e f := by
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  have s := g.productive.mp pop
  have path : PathEquation K e f o (JointStop K e f o) := g
  obtain ⟨t,pt,et⟩ := on_probe g ho cov ex
  intro z
  rcases lr_touch ho cov et pt (contact_addresses path et z) with ⟨a,pa,za⟩|zo
  · exact .inr ⟨a,.inl pa,za⟩
  obtain ⟨A,sl,oe⟩ := s.slides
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
      exact ⟨fun zb => (lr_cross_all ho s ⟨_,rb,fun _ => Iff.rfl⟩ pw
        (links_swap ((sl.along zw b rb).mp zb))).elim,fun ob => (ho b ob).elim⟩
    exact .inl (fun k zk => ho k ((g.joint zo fo k).mp zk))
  obtain ⟨b,vb⟩ := m.1.1 v
  have pb := pair_then pv ⟨_,_,m,vb⟩
  exact .inr ⟨b,.inr pb,(total_on_line (sl.along zw) pb.aligned).mpr
    ((m.swap.link yw vb).mp yv)⟩

/-- A contact with a single transverse partner fixes the complete
    reading on the transverse axis, by radiality. -/
theorem rn_lock (p : Partner K f a) (xa : Links K x a) (ya : Links K y a) :
    Same L f x y := by
  obtain ⟨_,_,m,fa⟩ := p
  intro t rt
  have at' := total_on_axis (linked_reverse m) fa ⟨t,rt,fun _ => Iff.rfl⟩
  constructor
  · intro xt
    exact links_swap ((px_same at' (links_swap xa) (links_swap xt) y).mp (links_swap ya))
  intro yt
  exact links_swap ((px_same at' (links_swap ya) (links_swap yt) x).mp (links_swap xa))

/-- Recover membership in the transverse orbit from contacts.
    This step uses the joint equation to compare the entire rows. -/
theorem rn_vertical (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e x) (view : on_sight K e f) :
    on_vertical K e f o := by
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  have s := g.productive.mp pop
  have path : PathEquation K e f o (JointStop K e f o) := g
  obtain ⟨t,p,ft⟩ := (view f).resolve_left (cm_f_live ho s ex)
  have pt := p.resolve_left (fun pe => lr_cross_all ho s (pair_self K f).aligned pe ft)
  intro z oz
  rcases view z with hz|⟨a,p,za⟩
  · exact .inl ((cov z ⟨_,zero_axis hz,fun _ => Iff.rfl⟩).resolve_right
      (fun pe => pe.live (fun h => h x ex) hz))
  have pa := p.resolve_left (fun pe => ho a ((total_on_line oz pe.aligned).mpr za))
  obtain ⟨b,pb,ab⟩ := lg_move ft pt pa
  have bz := g.joint (link (flip (on_zero ho cov s pb.aligned)) oz)
    (rn_lock pa (links_swap ab) za)
  exact .inr (pair_then pb (path.row_pair bz))

theorem rn_local (g : OrbitEquation K e f o) (ho : Origin L o)
    (cov : AxisCover K e o) (ex : Links K e x) (tilt : rn_tilt K e f) :
    on_vertical K e f o :=
  rn_vertical g ho cov ex (rn_watch g ho cov ex tilt)

#print axioms rn_tilt
#print axioms rn_watch
#print axioms rn_lock
#print axioms rn_vertical
#print axioms rn_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

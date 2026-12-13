import NativeOrbitReturnFrame

/-! Recover the projective tests and substitute the actual unit diagonal for the arbitrary stopping predicate. The weak distinction of equal rows is displayed separately. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

variable {B : X → Prop}

def OrbitSource (K : X → X → X → Prop) (e f o : X) :=
  ProbeFrame K e f o ∧ OrbitSeparated K e ∧ Thin (Links K) ∧
  ∃ B, PathEquation K e f o B

theorem path_evolve (p : Spine (Links K) e f o) (w : Trial K e f o) (B : X → Prop) :
    Agree (RawPath K e f o B) (Evolve (Links K) e f o B) := by
  intro x y z
  have start : RawPath K e f o B x y z ↔
      ∃ h t b, JointEntry K e f o e e h ∧ B t ∧ JointEntry K e f o x y b ∧
        JointTrack K e f o b h z t :=
    ⟨fun h => h.2.2,fun h => ⟨joint_address p w x,joint_address p w y,h⟩⟩
  exact start.trans (exists_congr fun h => exists_congr fun t => exists_congr fun b =>
    and_congr (joint_entry p w e e h) (and_congr Iff.rfl (and_congr (joint_entry p w x y b)
      ((joint_track p w b h z t).trans (pencil_track p b h z t)))))

theorem OrbitSource.site (s : OrbitSource K e f o) :
    Trial K e f o ∧ WeakSite (Links K) e f o ∧ Spine (Links K) e f o := by
  obtain ⟨p,sep,thin,_,g⟩ := s
  have w := p.trial g sep thin
  obtain ⟨_,m,me⟩ := (g.productive.mp p.1.populated).slides
  have h := w.site (p.active g) thin (fun _ _ => g.joint) m me (p.1.addresses g)
  exact ⟨w,h,h.spine m me (p.active g)⟩

theorem OrbitSource.diagonal (s : OrbitSource K e f o) :
    DiagonalClosed (Links K) K e f o := by
  obtain ⟨w,site,sp⟩ := s.site
  obtain ⟨p,_,_,B,g⟩ := s
  have a : Expansion (Links K) K e f o B :=
    expand_at site (fun _ _ => Or.inl) p.1.populated
      (fun x y z => (g.read x y z).trans (path_evolve sp w B x y z))
  exact a.rebuild (a.recognizes (fun r t =>
    (Transport.links g.motion).edge (.inl r) (variation_self K e f t)))

theorem OrbitSource.self_read (s : OrbitSource K e f o) : PathEquation K e f o (K e e) := by
  obtain ⟨w,_,sp⟩ := s.site
  have diag := s.diagonal.1.2.2.2
  obtain ⟨_,_,_,_,g⟩ := s
  have sat := saturated_restore (L:=RawPath K e f o (K e e)) g.motion
    (fun _ _ _ _ => path_rows e f o (K e e))
  exact fun x y z => (diag x y z).trans (((path_evolve sp w (K e e) x y z).symm).trans
    (sat x y z).symm)

theorem orbit_source_iff :
    OrbitSource K e f o ↔ ProbeFrame K e f o ∧ OrbitSeparated K e ∧ Thin (Links K) ∧
      PathEquation K e f o (K e e) :=
  ⟨fun s => ⟨s.1,s.2.1,s.2.2.1,s.self_read⟩,fun ⟨p,h,t,g⟩ => ⟨p,h,t,_,g⟩⟩

theorem ReturnsAt.source (r : ReturnsAt K e f o) : OrbitSource K e f o :=
  ⟨(orbit_criteria_iff.mpr r).1,r.orbitSeparated,r.thin,JointStop K e f o,r.2⟩

#print axioms OrbitSource
#print axioms path_evolve
#print axioms OrbitSource.site
#print axioms OrbitSource.diagonal
#print axioms OrbitSource.self_read
#print axioms orbit_source_iff
#print axioms ReturnsAt.source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

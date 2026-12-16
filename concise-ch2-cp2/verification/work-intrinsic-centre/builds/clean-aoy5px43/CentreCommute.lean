import CentreBase

/-! A parallel bridge admits a radial representative on every incidence row.
Using this representative as a dilation probe shows that its action commutes
with every transport of the table. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Radial)
variable {X : Type} {K : X → X → X → Prop} {e f o : X} {D : X → X → Prop}

theorem parallel_central (s : OrbitSource K e f o) (d : Bridge (Links K) (Links K) D)
    (p : Generation.Parallel (Links K) D) : CentralMotion K D := by
  have g := s.site.2.2
  let R := fun x y => Radial (Links K) x y ∧ SaturateRows (Links K) D x y
  have h : Bridge (Links K) (Links K) R := phase_radial g p (g.bridge_pin d) d
  have row {x u y : X} (dx : D x u) (rx : R x y) : SameRow (Links K) y u := by
    obtain ⟨_,_,dy,r⟩ := rx
    exact fun z => (r z).symm.trans (d.same_row dy dx z)
  constructor
  · have q := (invariant_datum.mpr s.diagonal.tests).2 R h (fun w => w.1)
    refine (s.transport_probes D).mpr ⟨d.left,d.right,?_⟩
    intro x y u v dx dy
    obtain ⟨_,rx⟩ := h.left x
    obtain ⟨_,ry⟩ := h.left y
    exact fun T t => (q.2.2 rx ry T t).trans
      (total_probe_rows g.symmetric (row dx rx) (row dy ry) T t)
  have dil : Dilation (Links K) R := by
    refine ⟨h.left,fun w => w.1,?_⟩
    rintro k x y u v nk same ⟨_,_,dx,l⟩ ⟨_,_,dy,r⟩ z rz
    exact (l z).symm.trans (((p.compare nk dx dy).mp same z rz).trans (r z))
  have read {x u z : X} (dx : D x u) : ProbeHit (Links K) R z x ↔ Links K u z := by
    obtain ⟨_,rx⟩ := h.left x
    exact (probe_hit_row g.symmetric dil rx (j:=x) (fun _ => Iff.rfl)).trans (row dx rx z)
  intro M m x u v a b dx mx mu dv z
  obtain ⟨_,mz⟩ := m.2.1 z
  have test := ((s.transport_probes M).mp m).2.2 mz mx R dil
  exact ((Transport.links m).edge mu mz).symm.trans
    ((read dx).symm.trans (test.trans (read dv)))

#print axioms parallel_central
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

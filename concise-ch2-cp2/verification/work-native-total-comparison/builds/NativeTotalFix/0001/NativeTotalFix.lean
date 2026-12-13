import NativeTotalRows

/-! A probe symmetry fixing a live row also fixes every row aligned with it. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q D : X → X → Prop} {K : X → X → X → Prop}
variable {e f o k j x y : X}

theorem total_probe_fix (p : Spine Q e f o) (nk : ¬ Origin Q k)
    (d : ProbeSymmetry Q D) (kj : D k j) (r : SameRow Q k j)
    (a : Aligned Q k x) (xy : D x y) : SameRow Q x y := by
  obtain ⟨z,rz,rows⟩ := a
  obtain ⟨_,_,_,_,m,_,g,row⟩ := radial_scale p nk rz
  obtain ⟨T,h,t⟩ := dilation_reach m g row rz
  intro u
  obtain ⟨v,vu⟩ := d.2.1 u
  have eq : Q z v ↔ Q z u :=
    (probe_hit_row p.symmetric h t (j:=k) (fun _ => Iff.rfl)).symm.trans
      ((d.2.2 vu kj T h).trans (probe_hit_row p.symmetric h t r))
  exact (rows u).symm.trans (eq.symm.trans ((rows v).trans ((probe_bridge d).edge xy vu)))

theorem total_exchange (t : Datum K e f o) :
    ∃ D, Transport K D ∧ D e f ∧ D f e ∧
      ∀ k j x y, ¬ Origin (Links K) k → D k j → SameRow (Links K) k j →
        Aligned (Links K) k x → D x y → SameRow (Links K) x y := by
  have p := (links_tests t).1.geometry.spine
  obtain ⟨D,d,ef,fe⟩ := probe_exchange p
  refine ⟨D,⟨d.1,d.2.1,?_⟩,ef,fe,fun _ _ _ _ nk => total_probe_fix p nk d⟩
  intro a b u v au bv z
  have eq := total_read_probes (Links K) K e f o a b u v (d.2.2 au bv) z
  exact (datum_read t a b z).trans (eq.trans (datum_read t u v z).symm)

#print axioms total_probe_fix
#print axioms total_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

import CrossLocal

/- Return a horizontal crossing through a correspondence that covers
   both sides. No representatives of the rows have to be fixed. -/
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
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)

theorem pointwise_crossing (h : Three Q e f i) (sw : Sweep Q e) (x y : X) :
    ∃ z, (∀ t, Q x t → Q y t → Q x z ∧ Q y z) ∧
      ((∀ t, Q x t → ¬ Q y t) → Origin Q z) ∧
      (SameRow Q x y → Radial Q x z) := by
  have p := panel_of_three h
  obtain ⟨S,a,d,xa,ra⟩ := centered_motion p ((sweep_iff p).mp sw) x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨c,hit,empty,same⟩ := horizontal_cross h ra b
  have back : ∃ z, S z c ∧ (SameRow Q x y → Radial Q x z) := by
    rcases Direction.row_cases p x y with xy|diff
    · have ab : SameRow Q a b := by
        intro u
        obtain ⟨t,tu⟩ := d.right u
        exact (d.edge xa tu).symm.trans ((xy t).trans (d.edge yb tu))
      obtain ⟨z,zc,_,rz⟩ := d.flip.ray xa (same ab)
      exact ⟨z,zc,fun _ => rz⟩
    · obtain ⟨z,zc⟩ := d.right c
      exact ⟨z,zc,fun xy => False.elim (diff xy)⟩
  obtain ⟨z,zc,rz⟩ := back
  refine ⟨z,?_,?_,rz⟩
  · intro t xt yt
    obtain ⟨u,tu⟩ := d.left t
    obtain ⟨ac,bc⟩ := hit u ((d.edge xa tu).mp xt) ((d.edge yb tu).mp yt)
    exact ⟨(d.edge xa zc).mpr ac,(d.edge yb zc).mpr bc⟩
  · intro no
    apply (d.origin zc).mpr
    apply empty
    intro u au bu
    obtain ⟨t,tu⟩ := d.right u
    exact no t ((d.edge xa tu).mpr au) ((d.edge yb tu).mpr bu)

/- Two distinct input rows have at most one common neighbour by the box
   exclusion. A repeated row has only one radial polar up to its row. -/
theorem pointwise_crossing_unique (h : Three Q e f i) (sw : Sweep Q e)
    (hz : (∀ t, Q x t → Q y t → Q x z ∧ Q y z) ∧
      ((∀ t, Q x t → ¬ Q y t) → Origin Q z) ∧
      (SameRow Q x y → Radial Q x z))
    (hw : (∀ t, Q x t → Q y t → Q x w ∧ Q y w) ∧
      ((∀ t, Q x t → ¬ Q y t) → Origin Q w) ∧
      (SameRow Q x y → Radial Q x w)) : SameRow Q z w := by
  have p := panel_of_three h
  rcases Direction.row_cases p z w with same|diff
  · exact same
  have no : ∀ t, Q x t → ¬ Q y t := by
    intro t xt yt
    obtain ⟨xz,yz⟩ := hz.1 t xt yt
    obtain ⟨xw,yw⟩ := hw.1 t xt yt
    rcases Direction.row_cases p x y with xy|ne
    · obtain ⟨_,a,d,xa,ra⟩ := centered_motion p ((sweep_iff p).mp sw) x
      obtain ⟨u,zu,_,ru⟩ := d.ray xa (hz.2.2 xy)
      obtain ⟨v,wv,_,rv⟩ := d.ray xa (hw.2.2 xy)
      have au := (d.edge xa zu).mp xz
      have av := (d.edge xa wv).mp xw
      have na : ¬ Origin Q a := fun o => o _ au
      have frame : ShiftFrame Q e f := ⟨Generation.frame p,p.movements.shifts⟩
      have uv := polar_single h ra (frame.stays ra na ru) (frame.stays ra na rv) au av
      exact diff (d.flip.same_row (uv ▸ zu) wv)
    · have nxy : x ≠ y := by rintro rfl; exact ne (fun _ => Iff.rfl)
      have nzw : z ≠ w := by rintro rfl; exact diff (fun _ => Iff.rfl)
      exact h.no_box ⟨x,y,z,w,nxy,nzw,xz,yz,xw,yw⟩
  exact fun t => ⟨fun hit => False.elim (hz.2.1 no t hit),fun hit => False.elim (hw.2.1 no t hit)⟩

#print axioms pointwise_crossing
#print axioms pointwise_crossing_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

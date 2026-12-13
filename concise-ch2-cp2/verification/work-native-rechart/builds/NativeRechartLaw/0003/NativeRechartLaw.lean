import NativeRechartRows
import NativeRechartVector
import NativeRechartPole
import NativeRechartReach

/-! The translated row solves the inverse chart equation and the vector equation. Neither of these steps requires commutative multiplication. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def ChartVolume (Q : X → X → Prop) (e f o x y z : X) :=
  ChartTable Q e f o x y z ∧
    ∀ u, FiniteChart Q e f o x y u → ∀ w, ∃ t, ChartVector Q e o x y u w t

theorem exterior_zero (Q : X → X → Prop) (e f o : X) : Exterior Q e f o o o o := by
  intro A t
  have zero (x : X) : PointScale Q e o o x o := .inl ⟨rfl,rfl⟩
  exact t.second (t.first t.seed (zero e) (zero e)) (zero f) (zero o)

theorem chart_missing (h : ¬ ∃ u, FiniteChart Q e f o x y u) : ChartVolume Q e f o x y o :=
  ⟨.inl ⟨h,exterior_zero _ _ _ _⟩,fun _ r => (h ⟨_,r⟩).elim⟩

variable (p : Spine Q e f o) (anc : Anchor Q e)
include p anc

theorem RowChart.finite (t : RowChart Q e f o x y u) : FiniteChart Q e f o x y u := by
  obtain ⟨_,_,h,_⟩ := form_value p true x y
  obtain ⟨na,s⟩ := row_scaled p anc h t
  exact ⟨t,scaled_value_law p h na s⟩

theorem RowChart.vector (t : RowChart Q e f o x y u) (w z : X) :
    ChartVector Q e o x y u w z ↔ Relay Q e x y w z := by
  obtain ⟨_,_,h,_⟩ := form_value p true x y
  obtain ⟨na,s⟩ := row_scaled p anc h t
  exact scaled_vector p h na s w z

theorem RowChart.all (t : RowChart Q e f o x y u) (w : X) :
    ∃ z, ChartVector Q e o x y u w z := by
  obtain ⟨_,s⟩ := relay_total p x y w
  exact ⟨_,(t.vector p anc w _).mpr s⟩

theorem chart_total (y : X) : ∃ u, RowChart Q e f o o y u :=
  (row_domain p anc _ _).mpr (p.origin y)

theorem all_entry_rows : EntryRows Q e f o := by
  intro y w
  obtain ⟨_,u⟩ := chart_total p anc y
  obtain ⟨_,z⟩ := u.all p anc w
  exact ⟨_,_,u,z⟩

theorem chart_recorded (x y z : X) : ChartTable Q e f o x y z ↔ Recorded Q e f x y z := by
  obtain ⟨a,ra,h,_⟩ := form_value p true x y
  rcases p.split ra with az|na
  · have azero := p.pin az
    subst a
    have missing : ¬ ∃ u, FiniteChart Q e f o x y u :=
      fun ⟨_,t⟩ => t.1.away p ((contact_level p anc h).mpr rfl)
    constructor
    · rintro (⟨_,t⟩|⟨_,_,_,c,_⟩)
      · exact ⟨_,_,(relay_iff p).mpr (tangent_collapse p h e),
          (relay_iff p).mpr (tangent_collapse p h f),(exterior_iff p _ _ _).mp t⟩
      exact (missing ⟨_,c⟩).elim
    rintro ⟨_,_,u,v,t⟩
    obtain rfl := relay_vanish p h u
    obtain rfl := relay_vanish p h v
    exact .inl ⟨missing,(exterior_iff p _ _ _).mpr t⟩
  obtain ⟨u,t⟩ := (row_domain p anc x y).mpr (fun k =>
    na (((contact_level p anc h).mp k).symm ▸ p.origin))
  constructor
  · rintro (⟨n,_⟩|⟨_,_,_,c,l,r,g⟩)
    · exact (n ⟨_,t.finite p anc⟩).elim
    exact ⟨_,_,(c.1.vector p anc _ _).mp l,(c.1.vector p anc _ _).mp r,(exterior_iff p _ _ _).mp g⟩
  rintro ⟨_,_,l,r,g⟩
  exact .inr ⟨u,_,_,t.finite p anc,(t.vector p anc _ _).mpr l,(t.vector p anc _ _).mpr r,
    (exterior_iff p _ _ _).mpr g⟩

theorem volume_recorded : Agree (ChartVolume Q e f o) (Recorded Q e f) :=
  fun x y z => ⟨fun h => (chart_recorded p anc x y z).mp h.1,
    fun g => ⟨(chart_recorded p anc x y z).mpr g,fun _ t => t.1.all p anc⟩⟩

#print axioms ChartVolume
#print axioms exterior_zero
#print axioms chart_missing
#print axioms RowChart.finite
#print axioms RowChart.vector
#print axioms RowChart.all
#print axioms chart_total
#print axioms all_entry_rows
#print axioms chart_recorded
#print axioms volume_recorded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

import ReturnDirectionAdd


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

/-- Independent motions of the row and column labels transport the
    shifted incidence tests. The probe w remains in its original place. -/
theorem dr_keep (p : dr_pair K M N) (mx : M x u) (ny : N y v) (ma : M a b)
    (k : sh_keep (Links K) x y a) : sh_keep (Links K) u v b := by
  intro s t hit sum
  obtain ⟨_,ns⟩ := p.2.1.2 s
  obtain ⟨_,nt⟩ := p.2.1.2 t
  exact (dr_edge p ma nt).mp (k _ _ ((dr_edge p mx ns).mpr hit)
    (dr_add (dr_inv (dr_reverse p)) ny ns nt sum))

theorem dr_shift_probe (p : dr_pair K M N) (mx : M x u) (ny : N y v)
    (test : sh_probe K x y w) : sh_probe K u v w := by
  obtain ⟨⟨a,t,h,k,i⟩,b,s,g,l,j⟩ := test
  obtain ⟨_,ma⟩ := p.1.1 a
  obtain ⟨_,nb⟩ := p.2.1.1 b
  exact ⟨⟨_,t,dr_keep p mx ny ma h,(p.2.2 ma ny t).1.mp k,i⟩,
    _,s,dr_keep (dr_reverse p) ny mx nb g,(p.2.2 mx nb s).1.mp l,j⟩

theorem dr_shift_entry (p : dr_pair K M N) (mx : M x u) (ny : N y v) (z : X) :
    sh_table K x y z ↔ sh_table K u v z := by
  have probes (w) : sh_probe K x y w ↔ sh_probe K u v w :=
    ⟨dr_shift_probe p mx ny,dr_shift_probe (dr_inv p) mx ny⟩
  exact and_congr Iff.rfl ⟨fun h w => (h w).trans (probes w),
    fun h w => (h w).trans (probes w).symm⟩

/-- No return hypothesis, scalar geometry, or sign is needed for this implication. -/
theorem dr_transfer (p : dr_pair K M N) (g : Agree (sh_table K) L) : dr_pair L M N := by
  refine ⟨p.1,p.2.1,?_⟩
  intro x y u v mx ny z
  exact ⟨(g _ _ _).symm.trans ((dr_shift_entry p mx ny z).trans (g _ _ _)),
    (g _ _ _).symm.trans ((dr_shift_entry (dr_reverse p) ny mx z).trans (g _ _ _))⟩

theorem dr_mutual (kl : Agree (sh_table K) L) (lk : Agree (sh_table L) K) :
    dr_pair K M N ↔ dr_pair L M N :=
  ⟨fun p => dr_transfer p kl,fun p => dr_transfer p lk⟩

theorem dr_partners (du : Partners K L e f o) : dr_pair K M N ↔ dr_pair L M N :=
  dr_mutual (fun x y z => ((sh_choose (datum_returns_at du.1)).mp du x y z).symm) (sh_reverse du)

#print axioms dr_keep
#print axioms dr_shift_probe
#print axioms dr_shift_entry
#print axioms dr_transfer
#print axioms dr_mutual
#print axioms dr_partners
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

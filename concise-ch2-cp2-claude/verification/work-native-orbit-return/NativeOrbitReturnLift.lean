import NativeOrbitReturnProbe
import NativeOrbitReturnEliminate

/-! Convert simultaneous preservation of every paired test into preservation of the entire labelled table. A single incidence supplies every address. -/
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

def RawOrient (K : X → X → X → Prop) (e : X) :=
  ∀ x, ∃ y D, Coupled K D ∧ D x y ∧ Aligned (Links K) e y

def Contrast (K : X → X → X → Prop) :=
  (∃ x y, Links K x y) ∧ Varies K

theorem Coupled.lift (c : Coupled K D) (g : PathEquation K e f o B)
    (addr : ∀ x, Address K e x) : Transport K D := by
  refine ⟨c.1,c.2.1,?_⟩
  intro x y u v xu yv z
  refine (g.read x y z).trans (Iff.trans ?_ (g.read u v z).symm)
  have both (i j : X) : Address K e i ↔ Address K e j := ⟨fun _ => addr j,fun _ => addr i⟩
  exact and_congr (both x u) (and_congr (both y v)
    (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr (c.entry xu yv) Iff.rfl))))

theorem RawSwap.lift (sw : RawSwap K e f) (g : PathEquation K e f o B)
    (addr : ∀ x, Address K e x) : StableSwap K e f := by
  obtain ⟨_,c,ef,fe⟩ := sw
  exact ⟨_,c.lift g addr,ef,fe,fun _ _ _ _ _ => c.stable⟩

theorem RawOrient.lift (a : RawOrient K e) (g : PathEquation K e f o B)
    (addr : ∀ x, Address K e x) : Orient K e := by
  intro x
  obtain ⟨y,_,c,h,r⟩ := a x
  exact ⟨y,⟨_,c.lift g addr,h⟩,r⟩

theorem Contrast.populated (h : Contrast K) : Populated K := by
  obtain ⟨x,y,a⟩ := h.1
  exact a.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)

theorem Contrast.addresses (h : Contrast K) (g : PathEquation K e f o B) :
    ∀ x, Address K e x := by
  obtain ⟨_,_,k⟩ := h.1
  exact contact_addresses g k

theorem ReturnsAt.contrast (r : ReturnsAt K e f o) : Contrast K := by
  obtain ⟨_,_,_,_,_,h⟩ := (links_tests r.datum).1.geometry.anchor
  exact ⟨⟨_,_,h⟩,fun g => r.1.2.1 o (g o o)⟩

theorem ReturnsAt.coupled_iff (r : ReturnsAt K e f o) (D : X → X → Prop) :
    Coupled K D ↔ Transport K D := by
  have g : PathEquation K e f o (JointStop K e f o) := r.2
  refine ⟨fun c => c.lift g r.address,fun m => ProbeSymmetry.coupled ?_⟩
  have c := ((datum_input r.datum).symmetries D).mp m
  exact ⟨c.1,c.2.1,fun a b => probes_under (datum_links r.datum).reverse (c.2.2 a b)⟩

theorem ReturnsAt.rawOrient (r : ReturnsAt K e f o) : RawOrient K e := by
  intro x
  obtain ⟨y,⟨D,m,h⟩,a⟩ := r.1.2.2.2.1 x
  exact ⟨y,D,(r.coupled_iff D).mpr m,h,a⟩

#print axioms RawOrient
#print axioms Contrast
#print axioms Coupled.lift
#print axioms RawSwap.lift
#print axioms RawOrient.lift
#print axioms Contrast.populated
#print axioms Contrast.addresses
#print axioms ReturnsAt.contrast
#print axioms ReturnsAt.coupled_iff
#print axioms ReturnsAt.rawOrient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

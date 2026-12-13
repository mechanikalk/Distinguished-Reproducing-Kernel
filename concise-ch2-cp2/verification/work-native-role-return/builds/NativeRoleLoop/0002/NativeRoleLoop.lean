import NativeRoleExpansion

/-! Closed panel paths change labels invisibly in every cell. At the origin all interchangeable labels arise this way. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

theorem Expansion.extend (g : Expansion Q K e f o B) (k : K x y u)
    (loop : PanelMove Q e f o u e v e) : K x y v := by
  obtain ⟨h,t,b,tick,stop,row,run⟩ := (g.2.2.2 x y u).mp k
  rcases run.last with init|⟨_,_,path,last,clock⟩
  · exact (g.not_initial (init.2 ▸ stop)).elim
  exact (g.2.2.2 x y v).mpr ⟨h,t,b,tick,stop,row,
    path.step (panel_trans g.spine last loop) clock⟩

theorem Expansion.profile (g : Expansion Q K e f o B)
    (loop : PanelMove Q e f o u e v e) : CoLabel K u v :=
  fun _ _ => ⟨fun h => g.extend h loop,fun h => g.extend h (panel_flip g.spine loop)⟩

theorem Expansion.origin_loop (g : Expansion Q K e f o B) (y z : X) :
    K o y z ↔ PanelMove Q e f o e e z e := by
  refine ⟨fun k => ?_,g.extend (g.unit y)⟩
  obtain ⟨_,_,b,_,_,entry,run⟩ := (g.2.2.2 o y z).mp k
  have p := g.spine
  have be := entry_unique p entry ((shift_entry p o y _).mpr (p.origin_form y))
  subst b
  exact run (fun u _ => PanelMove Q e f o e e u e)
    (panel_left p (p.unit_left (show Radial Q e e from .inl rfl)))
    (fun _ _ _ _ prev next _ => panel_trans p prev next)

theorem Expansion.unit_profile (g : Expansion Q K e f o B) (y z : X) :
    K o y z ↔ CoLabel K e z :=
  ⟨fun k => g.profile ((g.origin_loop y z).mp k),fun same => (same o y).mp (g.unit y)⟩

theorem Expansion.unit_role (g : Expansion Q K e f o B) (y z : X) :
    K o y z ↔ Role K e z :=
  ⟨fun k => .inr ⟨⟨o,y,g.unit y⟩,(g.unit_profile y z).mp k⟩,
    fun r => (g.unit_profile y z).mpr r.same⟩

theorem Expansion.unit_constant (g : Expansion Q K e f o B) (z : X) :
    ConstantRow K o z ↔ Role K e z :=
  ⟨fun k => (g.unit_role e z).mp (k e),fun r y => (g.unit_role y z).mpr r⟩

theorem Expansion.label_axis (g : Expansion Q K e f o B) (h : LabelUse K z) :
    Radial Q e z := by
  obtain ⟨x,y,k⟩ := h
  obtain ⟨_,_,_,_,stop,_,run⟩ := (g.2.2.2 x y z).mp k
  rcases run.last with init|⟨_,_,_,⟨_,_,_,_,_,_,grid,_⟩,_⟩
  · exact (g.not_initial (init.2 ▸ stop)).elim
  exact grid.1

#print axioms Expansion.extend
#print axioms Expansion.profile
#print axioms Expansion.origin_loop
#print axioms Expansion.unit_profile
#print axioms Expansion.unit_role
#print axioms Expansion.unit_constant
#print axioms Expansion.label_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

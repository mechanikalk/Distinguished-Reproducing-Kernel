import NativeOrbitReturnBase

/-! On a singleton the scan finishes at its starting point. Even the full orbit equation
and all three orbit conditions then allow a populated table with no incidence origin. -/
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

theorem flat_joint (h : ∀ x y : X, x=y) (K : X → X → X → Prop) (e : X) :
    JointRead K e e e e e e := by
  have ad : Address K e e := aligned_address ⟨e,.inl rfl,fun _ => Iff.rfl⟩
  obtain ⟨a,p⟩ := ad
  have slide : Slide (Links K) e Eq :=
    ⟨⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,by rintro _ _ _ _ _ _ rfl rfl; exact Iff.rfl⟩,
      by rintro _ _ rfl; exact ident⟩
  have entry : JointEntry K e e e e e e := ⟨a,Eq,p,slide,rfl,h a e⟩
  have done : Finished (Links K) (Transport K) := by
    intro _ _ x y _
    obtain rfl := h x y
    exact ⟨fun _ => Iff.rfl,fun ne => ne rfl⟩
  have stop : JointStop K e e e e := ⟨e,Transport K,e,Scan.start,done,fun _ => Iff.rfl⟩
  exact ⟨⟨a,p⟩,⟨a,p⟩,e,e,e,entry,stop,entry,fun _ start _ => start⟩

theorem flat_orbit (h : ∀ x y : X, x=y) (e : X) (p : Populated K) :
    AxisOrbit K e e ∧ Orient K e ∧ StableSwap K e e ∧ OrbitEquation K e e e ∧
    ¬ ReturnsAt K e e e := by
  have d : Transport K Eq :=
    ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,by rintro _ _ _ _ rfl rfl _; exact Iff.rfl⟩
  refine ⟨⟨fun x _ => .inl (h x e),fun x y _ _ => .inl (h x y)⟩,
    fun x => ⟨e,⟨Eq,d,h x e⟩,e,.inl rfl,fun _ => Iff.rfl⟩,
    ⟨Eq,d,rfl,rfl,?_⟩,?_,fun m => m.active m.1.2.1⟩
  · rintro _ _ _ _ _ _ _ _ rfl _
    exact Iff.rfl
  intro x y z
  obtain rfl := h e x
  obtain rfl := h e y
  obtain rfl := h e z
  obtain ⟨u,v,w,k⟩ := p
  obtain rfl := h e u
  obtain rfl := h e v
  obtain rfl := h e w
  exact ⟨fun _ => ⟨e,e,chain_at_self K e e e,chain_at_self K e e e,flat_joint h K e⟩,fun _ => k⟩

theorem flat_counterexample :
    ∃ (K : Unit → Unit → Unit → Prop) (e : Unit), Populated K ∧ AxisOrbit K e e ∧
      Orient K e ∧ StableSwap K e e ∧ OrbitEquation K e e e ∧ ¬ ReturnsAt K e e e := by
  have p : Populated (fun (_ _ _ : Unit) => True) := ⟨(),(),(),True.intro⟩
  exact ⟨_,(),p,flat_orbit (fun _ _ => rfl) () p⟩

#print axioms flat_joint
#print axioms flat_orbit
#print axioms flat_counterexample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

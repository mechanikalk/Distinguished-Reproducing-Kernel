import RHReadingRaw

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q : X → X → Prop} {e a x y u v z : X}

/-- If a is an output and the reference cell (e,a) shares a reading
    with (u,v), then (u,v) also reports a. The output hypothesis
    prevents an undetected nonblank name from replacing a blank. -/
theorem raw_transfer (sym : ∀ x y, Q x y → Q y x)
    (out : RawRead Q e x y a) (first : RawRead Q e e a z)
    (other : RawRead Q e u v z) : RawRead Q e u v a := by
  refine ⟨out.1,?_,?_⟩
  · intro H G p i j ui ej
    obtain ⟨k,ek⟩ := p.1.1 e
    exact (other.2.1 H G p i k ui ek).trans (first.2.1 H G p j k ej ek).symm
  rcases other.2.2 with blank|hit
  · rcases out.2.2 with zero|⟨H,G,i,p,xi,iy⟩
    · exact .inl zero
    obtain ⟨j,ej⟩ := p.1.1 e
    have ja := (out.2.1 H G p i j xi ej).mp iy
    exact (blank j (sym _ _ ((first.2.1 H G p j j ej ej).mp ja))).elim
  exact .inr hit

/-- The two-table return test applied to the same intrinsic reading
    on both faces suffices once every direction name occurs. -/
theorem raw_echo (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (range : ∀ a, Contact.A Q e a → ∃ x y, RawRead Q e x y a)
    (ret : Contact.Return (RawRead Q e) (RawRead Q e)) : Contact.Reproduce Q e := by
  apply (raw_reproduce sym loop).mpr
  intro a
  refine ⟨?_,fun ⟨_,_,_,_,_,_,read⟩ => read.1⟩
  intro ea
  obtain ⟨b,c,out⟩ := range a ea
  obtain ⟨d,f,unit⟩ := range e (.inl (fun _ => Iff.rfl))
  obtain ⟨u,v,⟨x,y,pair⟩,⟨z,first,other⟩,_⟩ :=
    ret e a ⟨d,f,.inl unit⟩ ⟨b,c,.inl out⟩
  obtain ⟨left,right⟩ := Or.elim pair (fun h => h) (fun h => h)
  rcases other with uv|vu
  · exact ⟨y,x,v,u,right,left,raw_transfer sym out first uv⟩
  exact ⟨x,y,u,v,left,right,raw_transfer sym out first vu⟩

#print axioms raw_transfer
#print axioms raw_echo
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

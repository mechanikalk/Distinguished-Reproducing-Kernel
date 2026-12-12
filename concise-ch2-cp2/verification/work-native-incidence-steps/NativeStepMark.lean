import NativeStepUnits

/-! Identify the second frame point from the projected heights.
A ray with unique projection to the zero column cannot carry both
height zero and height one there. This determines the missing grid
label of the second mark without choosing a vertical direction. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Grid)
variable {X : Type} {Q : X → X → Prop} {e f i o a b z w : X}

def Projection (Q : X → X → Prop) (e f : X) :=
  ∀ a b z t, Grid Q e f a b z → ¬ (Origin Q a ∧ Radial Q f z) →
    Radial Q e t → ∃ u y, Grid Q e f t y u ∧ Radial Q u z ∧
      ∀ z' v w, Grid Q e f a b z' → Grid Q e f t v w → Radial Q w z' → v=y

theorem Rays.projection (s : Rays Q e f) : Projection Q e f := s.sectionAt

namespace PencilMoves
variable (p : PencilMoves Q e f)
include p

theorem unit_from_reflection (r : Reflection Q e f i) : ¬ Origin Q e := by
  intro he
  obtain ⟨g,ge,_,_,test⟩ := r
  have axis : Radial Q e e := .inl rfl
  have h := p.on_axis axis he
  apply he e
  apply (test e e axis axis).mpr
  rw [ge]
  exact ⟨e,⟨e,e,h,h,axis⟩,e,he,p.plus_zero axis he⟩

private theorem exclude_height (s : Projection Q e f) (he : ¬ Origin Q e)
    (ho : Origin Q o) (hz : Grid Q e f a b z) (hn : ¬ (Origin Q a ∧ Radial Q f z))
    (hw : Grid Q e f o e w) : ¬ Radial Q w z := by
  intro hr
  obtain ⟨_,_,_,_,height⟩ := s _ _ _ _ hz hn (zero_axis ho)
  have bottom := p.on_axis (zero_axis (e:=e) ho) ho
  have h₀ := height _ _ _ hz bottom (.inr (fun ⟨t,ht,_⟩ => ho t ht))
  have h₁ := height _ _ _ hz hw hr
  exact he ((h₀.trans h₁.symm) ▸ ho)

theorem mark_from_projection (s : Projection Q e f) (he : ¬ Origin Q e)
    (ho : Origin Q o) : Grid Q e f o e f := by
  obtain ⟨a,_,ha⟩ := p.grid.cover f
  obtain ⟨_,_,_,_,k,_,hk,_⟩ := p.make e e (.inl rfl) (.inl rfl)
  have hf : Grid Q e f a e f :=
    ⟨ha.1,.inl rfl,ha.2.2.1,k,k,hk,.inl rfl,hk.1,hk.2⟩
  obtain ⟨z,hz⟩ := p.make o e (zero_axis ho) (.inl rfl)
  have h₀ : Origin Q a := by
    intro y hy
    have h := p.exclude_height s he ho hf (fun h => h.1 y hy) hz
    have hn : ¬ (Origin Q o ∧ Radial Q f z) := by
      rintro ⟨_,hr⟩
      exact h (hr.elim (fun h => .inl h.symm) (fun h => .inr (fun ⟨t,u,v⟩ => h ⟨t,v,u⟩)))
    exact p.exclude_height s he ho hz hn hz (.inl rfl)
  exact p.zero_unique h₀ ho ▸ hf

theorem full_rays (r : Reflection Q e f i) (s : Projection Q e f) : Rays Q e f :=
  ⟨p.unit_from_reflection r,fun _ => p.mark_from_projection s (p.unit_from_reflection r),s⟩

end PencilMoves
#print axioms Projection
#print axioms Rays.projection
#print axioms PencilMoves.unit_from_reflection
#print axioms PencilMoves.mark_from_projection
#print axioms PencilMoves.full_rays
end Concise.NativeIncidenceDiagram

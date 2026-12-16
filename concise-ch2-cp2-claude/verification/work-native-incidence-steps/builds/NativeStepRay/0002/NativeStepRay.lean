import NativeStepReflection

/-! On a ray away from the vertical, projection onto each column
selects a single height. Comparing the column through zero with the
unit column recovers the exceptional direction and both uniqueness
statements used for multiplication. -/
set_option genInjectivity false
set_option maxHeartbeats 2100000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Origin Radial Grid Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

/-- A point is certified vertical when both its first label is zero
and its ray contains f. A projection is required whenever these two
tests cannot hold together. Heights agree even if another representative
of the input grid is used. -/
structure Rays (Q : X → X → Prop) (e f : X) : Prop where
  unit : ¬ Origin Q e
  mark : ∀ o, Origin Q o → Grid Q e f o e f
  sectionAt : ∀ a b z t, Grid Q e f a b z → ¬ (Origin Q a ∧ Radial Q f z) →
    Radial Q e t → ∃ u y, Grid Q e f t y u ∧ Radial Q u z ∧
      ∀ z' v w, Grid Q e f a b z' → Grid Q e f t v w → Radial Q w z' → v=y

open NativeCompletedScalarAlgebra

theorem chart_rays (C : ChartMap Q) : Rays Q C.E C.F := by
  refine ⟨fun h => zero_ne_one ((C.axis_eq 0 1).mp ((C.origin C.E).mp h).symm),
    fun o ho => ?_,?_⟩
  · rw [(C.origin _).mp ho]
    exact (C.grid 0 1 _).mpr rfl
  intro a b z t hg hn ht
  obtain ⟨x,rfl⟩ := (C.axis _).mp hg.1
  obtain ⟨y,rfl⟩ := (C.axis _).mp hg.2.1
  obtain ⟨r,rfl⟩ := (C.axis _).mp ht
  obtain rfl := (C.grid _ _ _).mp hg
  have hx : x≠0 := by
    rintro rfl
    exact hn ⟨(C.origin _).mpr rfl,(C.radial 0 1 0 y).mpr (by grind only)⟩
  have hix := NativeCauchyScalarInverse.inverse_mul_cancel x hx
  refine ⟨_,_,(C.grid r (r*y*x⁻¹) _).mpr rfl,(C.radial _ _ _ _).mpr (by grind only),?_⟩
  intro z' v w hg' hw hr
  obtain ⟨u,rfl⟩ := (C.axis _).mp hw.2.1
  rw [(C.grid _ _ _).mp hg',(C.grid _ _ _).mp hw,C.radial] at hr
  exact (C.axis_eq _ _).mpr (by grind only)

namespace Rays
variable (h : Rays Q e f)
include h

private theorem height {a b z t u y z' v w : X}
    (hg : Grid Q e f a b z) (hn : ¬ Origin Q a) (hu : Grid Q e f t y u)
    (hr : Radial Q u z) (hg' : Grid Q e f a b z') (hw : Grid Q e f t v w)
    (hs : Radial Q w z') : y=v := by
  obtain ⟨_,_,_,_,eq⟩ := h.sectionAt a b z t hg (fun hc => hn hc.1) hu.1
  exact (eq _ _ _ hg hu hr).trans (eq _ _ _ hg' hw hs).symm

omit h in
private theorem flip {w z : X} (r : Radial Q w z) : Radial Q z w :=
  r.elim (fun h => .inl h.symm) (fun h => .inr (fun ⟨a,u,v⟩ => h ⟨a,v,u⟩))

theorem single {x y u v : X} (hu : Times Q e f x y u) (hv : Times Q e f x y v) : u=v := by
  obtain ⟨_,_,g,j,r⟩ := hu
  obtain ⟨_,_,g',j',r'⟩ := hv
  exact h.height j h.unit g (flip r) j' g' (flip r')

omit h in
private theorem bottom (p : LeanPencils Q e f)
    (make : ∀ x y, Radial Q e x → Radial Q e y → ∃ z, Grid Q e f x y z)
    {o : X} (ho : Origin Q o) : Grid Q e f o o o := by
  have hr : Radial Q e o := .inr (fun ⟨w,_,hw⟩ => ho _ hw)
  obtain ⟨z,hz⟩ := make o o hr hr
  exact (p.strip o o z ho hz) ▸ hz

/-- A nonvertical source has height zero at the zero column. If the ray
also passed through f this would identify the two marks zero and one. -/
theorem vertical {x z o : X} (hg : Grid Q e f x e z) (hz : Radial Q f z)
    (ho : Origin Q o) (g : Grid Q e f o o o) : Origin Q x := by
  intro y hy
  have hn : ¬ Origin Q x := fun hx => hx _ hy
  have hr : Radial Q o z := .inr (fun ⟨w,hw,_⟩ => ho _ hw)
  have eq := h.height hg hn (h.mark o ho) hz hg g hr
  exact h.unit (eq.symm ▸ ho)

theorem nonzero {x y : X} (t : Times Q e f x y e) (hz : Origin Q x)
    (g : Grid Q e f x x x) : False := by
  obtain ⟨z,w,hg,hw,hr⟩ := t
  have hx : Radial Q x w := .inr (fun ⟨a,ha,_⟩ => hz _ ha)
  have eq := h.height hw h.unit hg (flip hr) hw g hx
  exact h.unit (eq.symm ▸ hz)

theorem unique {x y v : X} (hy : Times Q e f x y e) (hv : Times Q e f x v e)
    (hn : ¬ Origin Q x) : y=v := by
  obtain ⟨_,_,g,j,r⟩ := hy
  obtain ⟨_,_,g',j',r'⟩ := hv
  exact h.height g hn j r g' j' r'

theorem drawings (r : Reflection Q e f i) (p : LeanPencils Q e f)
    (o : ∃ z, Origin Q z)
    (make : ∀ x y, Radial Q e x → Radial Q e y → ∃ z, Grid Q e f x y z)
    (sum : ∀ x y, Drawn Q e f i x → Drawn Q e f i y → ∃ z, Plus Q e f x y z) :
    LeanDrawings Q e f i := by
  have hn (x y : X) (ht : Times Q e f x y e) : ¬ Origin Q x :=
    fun hx => h.nonzero ht hx (bottom p make hx)
  refine r.drawings p o make hn (fun _ _ _ ht hv => h.unique ht hv (hn _ _ ht)) sum ?_ ?_ ?_
  · intro x y hx hy
    obtain ⟨_,_,_,_,g,_⟩ := sum x y hx hy
    obtain ⟨z,hz⟩ := make e y (.inl rfl) g.2.1
    obtain ⟨u,v,hu,hr,_⟩ := h.sectionAt e y z x hz (fun hc => h.unit hc.1) g.1
    exact ⟨v,u,z,hu,hz,flip hr⟩
  · intro x z _ hg hr
    obtain ⟨t,ht⟩ := o
    exact h.vertical hg hr ht (bottom p make ht)
  · intro x z _ hg hr
    obtain ⟨u,y,hu,hy,_⟩ := h.sectionAt x e z e hg (fun hc => hr hc.2) (.inl rfl)
    exact ⟨u,y,hu,hy⟩

end Rays

#print axioms Rays
#print axioms chart_rays
#print axioms Rays.single
#print axioms Rays.vertical
#print axioms Rays.nonzero
#print axioms Rays.unique
#print axioms Rays.drawings
end Concise.NativeIncidenceDiagram

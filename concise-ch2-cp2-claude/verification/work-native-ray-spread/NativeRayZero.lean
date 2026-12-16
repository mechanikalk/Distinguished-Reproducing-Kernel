import NativeRayBase

/-! At zero spread the projected point and the original point have
    the same incidence row. This gives an exact scale reading. Literal
    radiality additionally tests equality of coincident labels. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)
open PencilMoves (product_axis)

variable {X : Type} {Q : X → X → Prop}
variable {e f o x y s t : X}

variable (p : Spine Q e f o) (anc : Anchor Q e) (c : Abelian Q e f)
include p anc c

theorem ray_zero_scale (r : RayReading Q e x y s t) (z : Origin Q s) :
    ∃ a, ProjectiveScale Q e a y x ∧ ∀ b, ProjectiveScale Q e b y x → b=a := by
  have ny := (ray_live p r).2
  obtain ⟨_,_,_,_,_,_,xx,yy,xy,yx,ab,live,jl,td,ts⟩ := r
  have mul := p.incidence.projective_times p.moves
  have nb := (live_factors p ab live).2
  have den := (mul _ _ _).mp ab
  have step := (p.incidence.projective_plus p.moves _ _ _).mp ts
  have un := (norm_equal p step).mpr z
  have eq := p.incidence.rays.single (un ▸ (mul _ _ _).mp td) (p.unit_left (product_axis den))
  have cross := eq ▸ (mul _ _ _).mp jl
  obtain ⟨a,ra,ay,_⟩ := p.divide_right yy.1 nb xy.1
  obtain ⟨_,al⟩ := p.product ra yx.1
  have ax := p.cancel_right nb (p.associate (c al) ay (c cross)) den ▸ al
  obtain ⟨g,sc⟩ := scale_full p ra y
  obtain ⟨w,shift⟩ := gap_displace p x g
  obtain ⟨_,_,ww,_⟩ := pair_value p w w
  obtain ⟨_,_,wy,_⟩ := pair_value p w y
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,k⟩ := ops.sum_exists p.origin xy.1 wy.1
  obtain rfl := pair_unique p (add_first p shift (scale_pairing_left p sc yy ay) wy k) xy
  obtain rfl := ops.cancel p.origin k (ops.plus_zero xy.1 p.origin)
  have gw := scale_pairing_left p sc (square_zero_flip p wy) (p.times_zero_right ra)
  have wx := add_second p shift (square_zero_flip p gw) ww
    (ops.commute p.origin (ops.plus_zero ww.1 p.origin))
  obtain ⟨_,j⟩ := ops.sum_exists p.origin xx.1 ww.1
  obtain rfl := pair_unique p (add_first p shift (scale_pairing_left p sc yx ax) wx j) xx
  obtain rfl := ops.cancel p.origin j (ops.plus_zero xx.1 p.origin)
  obtain rfl := p.pin (diagonal_zero p anc ww)
  have law := sum_laws p
  have same := law.single (law.reversible.zero p.origin g).2 shift
  obtain ⟨_,_,_,d,m,n,h⟩ := sc
  have out : ProjectiveScale Q e a y x := ⟨ra,_,_,d,m,n,fun k => (h k).trans (same k)⟩
  exact ⟨a,out,fun _ other => fixed_scale p ny other out⟩

theorem ray_aligned (r : RayReading Q e x y s t) (z : Origin Q s) : Aligned Q y x := by
  obtain ⟨_,⟨_,_,_,d,_,n,h⟩,_⟩ := ray_zero_scale p anc c r z
  exact ⟨_,d.ray n,h⟩

theorem ray_radial_iff (r : RayReading Q e x y s t) (z : Origin Q s) :
    Radial Q y x ↔ (SameRow Q y x → y=x) := by
  constructor
  · rintro (h|apart) row
    · exact h
    exact ((ray_live p r).2 fun k hit => apart ⟨_,hit,(row k).mp hit⟩).elim
  intro pin
  obtain ⟨_,h|apart,row⟩ := ray_aligned p anc c r z
  · exact .inl (pin (h.symm ▸ row))
  exact .inr fun ⟨_,a,b⟩ => apart ⟨_,a,(row _).mpr b⟩

theorem ray_radial_on_axis (r : RayReading Q e x y s t) (z : Origin Q s)
    (ry : Radial Q e y) : Radial Q y x :=
  (ray_radial_iff p anc c r z).mpr fun row =>
    (p.axis ry (fun w => (row w).symm)).symm

theorem ray_radial_stable (r : RayReading Q e x y s t) (z : Origin Q s) :
    ¬ ¬ Radial Q y x := by
  intro reject
  obtain ⟨_,h|apart,row⟩ := ray_aligned p anc c r z
  · exact p.thin row (fun eq => reject (.inl (h.trans eq)))
  exact reject (.inr fun ⟨_,a,b⟩ => apart ⟨_,a,(row _).mpr b⟩)

#print axioms ray_zero_scale
#print axioms ray_aligned
#print axioms ray_radial_iff
#print axioms ray_radial_on_axis
#print axioms ray_radial_stable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

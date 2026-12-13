import NativeBasisEncode

/-! The elementary shift has exactly one value at each pair on the ray.
Induction gives the same local existence and uniqueness for any expression. -/
set_option genInjectivity false
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite Numeral)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w : X}
variable (h : Basic Q e f i)
include h

theorem mate_reverse (m : Mate Q e x y) : Mate Q e y x :=
  ⟨m.2.1,m.1,m.2.2.imp (fun g => g.symm) (h.symmetric x y).mp⟩

theorem mate_unique (m : Mate Q e x y) (k : Mate Q e x z) : y=z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  rcases m.2.2 with a|a <;> rcases k.2.2 with b|b
  · exact p.zero_unique a.2 b.2
  · exact False.elim (a.1 _ b)
  · exact False.elim (b.1 _ a)
  · exact p.radial_neighbor r (p.full_rays r t) m.1 m.2.1 k.2.1 a b

theorem shift_unique (g : Seed.Shift Q e x y z) (u : Seed.Shift Q e x y w) : z=w := by
  obtain ⟨_,ho⟩ := h.panel.reflection.origin
  obtain ⟨_,a,s⟩ := g
  obtain ⟨_,b,t⟩ := u
  obtain rfl := mate_unique h a b
  exact h.panel.moves.single ho ((h.panel.plus_iff _ _ _).mp s) ((h.panel.plus_iff _ _ _).mp t)

theorem shift_value (rx : Radial Q e x) (ry : Radial Q e y) :
    ∃ z, Seed.Shift Q e x y z ∧ ∀ w, Seed.Shift Q e x y w → w=z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have mate : ∃ a, Mate Q e y a := by
    rcases p.origin_split r ry with hy|ny
    · exact ⟨y,ry,ry,.inl ⟨hy,hy⟩⟩
    obtain ⟨a,ra,hit⟩ := p.radial_hit r t ry ny
    exact ⟨a,ry,ra,.inr hit⟩
  obtain ⟨_,m⟩ := mate
  obtain ⟨z,s⟩ := p.sum_exists ho rx m.2.1
  have v : Seed.Shift Q e x y z := ⟨_,m,(h.panel.plus_iff _ _ _).mpr s⟩
  exact ⟨z,v,fun _ w => shift_unique h w v⟩

theorem expr_value (t : Expr) :
    ∃ x, Radial Q e x ∧ t.Value Q e i x ∧ ∀ y, t.Value Q e i y → y=x := by
  induction t with
  | zero =>
    obtain ⟨o,ho⟩ := h.panel.reflection.origin
    exact ⟨o,zero_axis ho,ho,fun _ g => h.panel.moves.zero_unique g ho⟩
  | unit => exact ⟨e,.inl rfl,rfl,fun _ g => g⟩
  | imag =>
    obtain ⟨_,ci,_⟩ := h.imag_unit
    exact ⟨i,ci.1,rfl,fun _ g => g⟩
  | shift a b ha hb =>
    obtain ⟨u,ru,gu,one⟩ := ha
    obtain ⟨v,rv,gv,two⟩ := hb
    obtain ⟨w,act,single⟩ := shift_value h ru rv
    obtain ⟨_,_,s⟩ := id act
    refine ⟨w,s.2.2.1,⟨u,v,gu,gv,act⟩,?_⟩
    rintro y ⟨_,_,g,j,k⟩
    obtain rfl := one _ g
    obtain rfl := two _ j
    exact single _ k

theorem expr_unique {t : Expr} (a : t.Value Q e i x) (b : t.Value Q e i y) : x=y := by
  obtain ⟨_,_,_,one⟩ := expr_value h t
  exact (one x a).trans (one y b).symm

theorem expr_radial {t : Expr} (g : t.Value Q e i x) : Radial Q e x := by
  obtain ⟨_,rx,_,one⟩ := expr_value h t
  exact (one x g).symm ▸ rx

#print axioms shift_unique
#print axioms expr_value
#print axioms expr_unique
#print axioms expr_radial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis

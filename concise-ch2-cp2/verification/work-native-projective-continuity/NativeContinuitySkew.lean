import NativeContinuityBounds

/-! A mirror displacement is negated by the mirror. Matching its squared
norm with that of a fixed scalar gives a unique turn for that match.
Conversely, any turn supplies such a match for every displacement. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction
open Flow (SquareNorm)
open NativeIncidencePlane (Origin Radial Plus Times Opposite Conjugate)
open PencilMoves (cancel_factor product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c n u v : X}
variable {d j k : X}

def Balance (Q : X → X → Prop) (e : X) :=
  ∃ x z d y a, Projective.star Q e x z ∧ x≠z ∧ Projective.minus Q e x z d ∧
    Projective.star Q e y y ∧ SquareNorm Q e d a ∧ SquareNorm Q e y a

variable (p : ReciprocalPanel Q e f i)
include p

theorem skew_norm_iff (x a : X) : SquareNorm Q e x a ↔ NormGraph Q e f x a :=
  exists_congr fun t => and_congr (p.star_iff x t) (p.times_iff t x a)

theorem mirror_skew (cx : Projective.star Q e x z) (sub : Projective.minus Q e x z d)
    (cd : Conjugate Q e f d c) : Opposite Q e f d c := by
  obtain ⟨hb,g,r,s⟩ := p.toPanel
  obtain ⟨o,ho⟩ := r.origin
  have star := (p.star_iff _ _).mp cx
  have add := (p.minus_iff _ _ _).mp sub
  have back := (g.conj_plus r (g.conj_involutive r s hb star) cd star).mp add
  obtain ⟨_,sum⟩ := g.sum_exists ho cd.1 cd.2.1
  obtain ⟨_,full⟩ := g.sum_exists ho star.2.1 sum.1
  have eq := g.add_assoc r s hb add sum back full
  have zero := g.cancel ho (eq.symm ▸ full) (g.plus_zero star.2.1 ho)
  exact ⟨o,ho,zero ▸ sum⟩

theorem skew_quotient (cx : Projective.star Q e x z) (ne : x≠z) (sub : Projective.minus Q e x z d)
    (cy : Projective.star Q e y y) (nd : SquareNorm Q e d a) (ny : SquareNorm Q e y a) :
    ¬ Origin Q a ∧ ∃ j, Basis.Turning Q e f j ∧ Projective.times Q e y j d ∧
      ∀ k, Projective.times Q e y k d → k=j := by
  obtain ⟨hb,g,r,s⟩ := p.toPanel
  have rays := g.full_rays r s
  have fixed := (p.star_iff _ _).mp cy
  have hd := (skew_norm_iff p _ _).mp nd
  have hy := (skew_norm_iff p _ _).mp ny
  obtain ⟨_,cd,dc⟩ := hd
  obtain ⟨o,ho,opp⟩ := mirror_skew p cx sub cd
  have na : ¬ Origin Q a := by
    intro za
    have zd := (g.norm_zero r s cd (p.drawing_comm dc)).mp za
    exact ne (g.single ho ((p.minus_iff _ _ _).mp sub)
      (g.plus_zero ((p.star_iff _ _).mp cx).2.1 zd))
  have nz : ¬ Origin Q y := by
    obtain ⟨_,star,prod⟩ := hy
    exact fun zy => na ((g.norm_zero r s star (p.drawing_comm prod)).mpr zy)
  obtain ⟨j,rj,mul,single⟩ := g.divide s fixed.1 nz cd.1
  refine ⟨na,j,?_,(p.times_iff _ _ _).mpr mul,fun _ mk => single _ ((p.times_iff _ _ _).mp mk)⟩
  obtain ⟨_,cj⟩ := g.conjugate_exists r rj
  have prod := (g.conj_times r fixed cj cd).mp mul
  obtain ⟨_,sum⟩ := g.sum_exists ho rj cj.2.1
  obtain ⟨_,scale⟩ := g.product_exists r s fixed.1 sum.1
  have zero := g.single ho (g.left_dist r s hb sum mul prod scale) opp
  have eq := cancel_factor rays nz (zero ▸ scale) (p.mul_zero fixed.1 ho)
  have neg : Opposite Q e f j _ := ⟨o,ho,eq ▸ sum⟩
  obtain ⟨_,nj⟩ := Basis.norm_axis p rj
  have unit := cancel_factor rays na (Basis.norm_product p hy nj ⟨_,cd,dc⟩ mul) (g.times_one r (product_axis dc))
  have refl := Direction.reflection_of_opposite p cj neg
  have panel : ReciprocalPanel Q e f j := ⟨⟨hb,g,refl,s⟩,p.exchange⟩
  exact ⟨panel,Basis.turn_of_equal panel
    ⟨e,g.unit_pairing refl,Basis.radial_pair p ho (unit ▸ nj)⟩⟩

theorem skew_match (cx : Projective.star Q e x z) (sub : Projective.minus Q e x z d)
    (turn : Basis.Turning Q e f j) :
    ∃ y a, Projective.star Q e y y ∧ SquareNorm Q e d a ∧ SquareNorm Q e y a ∧
      Projective.times Q e y j d := by
  obtain ⟨hb,g,r,s⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have rd := ((g.vertical ho).mpr ((p.minus_iff _ _ _).mp sub)).axes.2.1
  obtain ⟨a,nd⟩ := Basis.norm_axis p rd
  obtain ⟨_,cd,vd⟩ := nd
  have nd : NormGraph Q e f d a := ⟨_,cd,vd⟩
  obtain ⟨k,cj,⟨o,hz,neg⟩,inv⟩ := turn.imag_unit
  have ck := g.conj_involutive r s hb cj
  have nk : NormGraph Q e f k e := ⟨j,ck,inv⟩
  obtain ⟨y,prod⟩ := g.product_exists r s rd ck.1
  have both := Direction.opposite_product p (mirror_skew p cx sub cd)
    (show Opposite Q e f k j from ⟨o,hz,g.commute hz neg⟩) prod
  obtain ⟨b,ny⟩ := Basis.norm_axis p (product_axis prod)
  obtain ⟨_,cy,vy⟩ := ny
  have ny : NormGraph Q e f y b := ⟨_,cy,vy⟩
  have fixed := (g.full_rays r s).single ((g.conj_times r cd ck cy).mp prod) both
  have eq := (g.full_rays r s).single (Basis.norm_product p nd nk ny prod) (g.times_one r (norm_output nd))
  obtain ⟨_,back⟩ := g.product_exists r s (product_axis prod) cj.1
  have out := g.mul_assoc r s hb prod (p.drawing_comm inv) back (g.times_one r rd)
  exact ⟨y,a,(p.star_iff _ _).mpr (fixed ▸ cy),(skew_norm_iff p _ _).mpr nd,
    (skew_norm_iff p _ _).mpr (eq ▸ ny),(p.times_iff _ _ _).mpr (out ▸ back)⟩

theorem balance_at (cx : Projective.star Q e x z) (ne : x≠z) (sub : Projective.minus Q e x z d) :
    (∃ y a, Projective.star Q e y y ∧ SquareNorm Q e d a ∧ SquareNorm Q e y a) ↔
      ∃ j, Basis.Turning Q e f j := by
  constructor
  · rintro ⟨_,_,cy,nd,ny⟩
    obtain ⟨_,j,turn,_⟩ := skew_quotient p cx ne sub cy nd ny
    exact ⟨j,turn⟩
  · rintro ⟨_,turn⟩
    obtain ⟨_,_,cy,nd,ny,_⟩ := skew_match p cx sub turn
    exact ⟨_,_,cy,nd,ny⟩

omit p in
theorem balance_iff (m : Mobile Q e f i) : Balance Q e ↔ ∃ j, Basis.Turning Q e f j := by
  constructor
  · rintro ⟨_,_,_,_,_,cx,ne,sub,rest⟩
    exact (balance_at m.panel cx ne sub).mp ⟨_,_,rest⟩
  · rintro ⟨j,turn⟩
    obtain ⟨z,cj,opp,_⟩ := turn.imag_unit
    obtain ⟨_,neg,edge⟩ := turn.turn
    have ne : j≠z := fun eq => m.bootstrap.clean j ((turn.opposite_single neg opp).trans eq.symm ▸ edge)
    obtain ⟨_,ho⟩ := m.tests.origin
    obtain ⟨d,sub⟩ := m.panel.moves.solve ho cj.2.1 cj.1
    have cx := (m.panel.star_iff _ _).mpr cj
    have diff := (m.panel.minus_iff _ _ _).mpr sub
    obtain ⟨y,a,cy,nd,ny,_⟩ := skew_match m.panel cx diff turn
    exact ⟨j,z,d,y,a,cx,ne,diff,cy,nd,ny⟩

#print axioms Balance
#print axioms skew_norm_iff
#print axioms mirror_skew
#print axioms skew_quotient
#print axioms skew_match
#print axioms balance_at
#print axioms balance_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity

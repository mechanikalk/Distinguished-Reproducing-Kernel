import NativeHomogeneousTrackBase
import NativeHomogeneousStop

/-! A common stopping value fixes the result at every width for the doubled unit. -/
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


variable {h : X}

theorem PanelTrack.mark (p : Spine Q e f o) (comm : Abelian Q e f)
    (two : Plus Q e f e e h) (g : PanelTrack Q e f o b h z t) : Mark Q e t := by
  have me := depth_unit p
  have mh := mark_add p me me two
  exact g (fun _ y => Mark Q e y) me
    (fun _ _ _ _ m _ n => mark_mul p m mh ((panel_product p comm).mp n))

theorem PanelTrack.unique (p : Spine Q e f o) (anc : Anchor Q e) (comm : Abelian Q e f)
    (two : Plus Q e f e e h) (r : PanelTrack Q e f o b h z t)
    (s : PanelTrack Q e f o b h w t) : z=w := by
  have fresh : NoReturn Q e := no_return p anc
  have nh := fresh (depth_unit p) ((p.incidence.projective_plus p.moves _ _ _).mpr two)
  let P := fun a c => Mark Q e c ∧ ∀ d, PanelTrack Q e f o b h d c → a=d
  suffices h₀ : P z t from h₀.2 w s
  refine r P ⟨depth_unit p,?_⟩ ?_
  · intro d g
    rcases g.last with init|⟨_,_,prev,_,n⟩
    · exact init.1.symm
    exact (marked_double_ne_unit p fresh two (prev.mark p comm two)
      ((panel_product p comm).mp n)).elim
  rintro x y u v ⟨my,ih⟩ m n
  have ny := (panel_product p comm).mp n
  refine ⟨mark_mul p my (mark_add p (depth_unit p) (depth_unit p) two) ny,?_⟩
  intro d g
  rcases g.last with init|⟨_,_,prev,m',n'⟩
  · exact (marked_double_ne_unit p fresh two my (init.2 ▸ ny)).elim
  obtain rfl := p.cancel_right nh ny ((panel_product p comm).mp n')
  obtain rfl := ih _ prev
  exact p.incidence.rays.single ((panel_product p comm).mp m) ((panel_product p comm).mp m')

theorem PanelTrack.powers (p : Spine Q e f o) (anc : Anchor Q e) (comm : Abelian Q e f)
    (base : Projective.exponent Q e b j z) (clock : Projective.exponent Q e h j t) :
    PanelTrack Q e f o b h z t := by
  have eqs := direct_rec_equations (init:=e)
    (step:=fun _ u v => Projective.times Q e u h v) p anc
  have mul := p.incidence.projective_times p.moves
  refine Projective.exponent_induction base
    (fun a u => ∀ v, Projective.exponent Q e h a v → PanelTrack Q e f o b h u v)
    ?_ ?_ t clock
  · intro a ha v g
    obtain rfl := (eqs.zero a ha v).mp g.2
    exact .start
  intro a c x u prev ih inc step v g
  obtain ⟨y,gy,step'⟩ := (eqs.succ a c prev.2.mark inc v).mp g.2
  exact (ih y ⟨g.1,gy⟩).step ((panel_product p comm).mpr ((mul _ _ _).mp step))
    ((panel_product p comm).mpr ((mul _ _ _).mp step'))

theorem panel_track_at (p : Spine Q e f o) (anc : Anchor Q e) (comm : Abelian Q e f)
    (two : Plus Q e f e e h) (rb : Radial Q e b) (clock : Projective.exponent Q e h j t) :
    PanelTrack Q e f o b h z t ↔ Projective.exponent Q e b j z := by
  refine ⟨fun r => ?_,fun g => PanelTrack.powers p anc comm g clock⟩
  obtain ⟨_,_,k,_⟩ := direct_area_power_value p anc rb clock.2.mark
  have g := (Polar.area_power_iff p anc _ _ _).mp k
  exact (PanelTrack.powers p anc comm g clock).unique p anc comm two r ▸ g

#print axioms PanelTrack.mark
#print axioms PanelTrack.unique
#print axioms PanelTrack.powers
#print axioms panel_track_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

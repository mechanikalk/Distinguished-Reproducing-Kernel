import NativeHomogeneousTrackClock

/-! The doubled unit encodes the width injectively. Its third power selects exactly the cube. -/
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

theorem panel_clock_injective (p : Spine Q e f o) (anc : Anchor Q e)
    (two : Plus Q e f e e h)
    (a : Projective.exponent Q e h j t) (c : Projective.exponent Q e h k t) : j=k := by
  have fresh : NoReturn Q e := no_return p anc
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have me := depth_unit p
  have mh := mark_add p me me two
  have nh := fresh me ((add _ _ _).mpr two)
  have marked {i z} (g : Projective.exponent Q e h i z) : Mark Q e z :=
    g.2 (fun _ v => Mark Q e v) (fun _ _ => me)
      (fun _ _ _ _ prev _ step => mark_mul p prev mh ((mul _ _ _).mp step))
  refine Projective.exponent_induction a
    (fun i z => ∀ u, Projective.exponent Q e h u z → i=u) ?_ ?_ k c
  · intro i hi u g
    rcases rec_cases g.2 with init|⟨_,_,v,_,last⟩
    · exact (p.pin hi).trans (p.pin init.1).symm
    exact (marked_double_ne_unit p fresh two (marked ⟨two.1,v⟩) ((mul _ _ _).mp last)).elim
  intro i d x y prev ih inc step u g
  have xh := (mul _ _ _).mp step
  rcases rec_cases g.2 with init|⟨_,_,v,s,last⟩
  · exact (marked_double_ne_unit p fresh two (marked prev) (init.2 ▸ xh)).elim
  obtain rfl := p.cancel_right nh xh ((mul _ _ _).mp last)
  obtain rfl := ih _ ⟨two.1,v⟩
  exact p.incidence.single p.moves ((add _ _ _).mp inc) ((add _ _ _).mp s)

theorem PanelTrack.width (p : Spine Q e f o) (anc : Anchor Q e) (comm : Abelian Q e f)
    (two : Plus Q e f e e h) (rb : Radial Q e b) (r : PanelTrack Q e f o b h z t) :
    ∃ j, Projective.exponent Q e b j z ∧ Projective.exponent Q e h j t ∧
      ∀ k, Projective.exponent Q e h k t → k=j := by
  have ops := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  have reached : ∃ j, Projective.exponent Q e h j t := by
    refine r (fun _ y => ∃ j, Projective.exponent Q e h j y)
      ⟨o,two.1,.zero p.origin⟩ ?_
    rintro _ y _ v ⟨j,_,prev⟩ _ step
    obtain ⟨_,s⟩ := ops.sum_exists p.origin prev.mark.radial (show Radial Q e e from .inl rfl)
    exact ⟨_,two.1,prev.next ((p.incidence.projective_plus p.moves _ _ _).mpr s)
      ((mul _ _ _).mpr ((panel_product p comm).mp step))⟩
  obtain ⟨_,clock⟩ := reached
  exact ⟨_,(panel_track_at p anc comm two rb clock).mp r,clock,
    fun _ w => panel_clock_injective p anc two w clock⟩

theorem panel_track_cube (p : Spine Q e f o) (sq : Times Q e f h h i)
    (cu : Times Q e f i h t) (g : Cube Q e b z) : PanelTrack Q e f o b h z t := by
  have mul := p.incidence.projective_times p.moves
  obtain ⟨_,m,n⟩ := g
  have bb := (mul _ _ _).mp m
  have step := (PanelTrack.start (Q:=Q) (e:=e) (f:=f) (o:=o) (b:=b) (h:=h)).step
    (panel_left p (p.unit_right m.1)) (panel_left p (p.unit_right (product_axes sq).1))
  exact (step.step (panel_left p bb) (panel_left p sq)).step
    (panel_left p (mul_chain p bb bb ((mul _ _ _).mp n))) (panel_left p (mul_chain p sq sq cu))

theorem panel_track_iff (p : Spine Q e f o) (anc : Anchor Q e) (comm : Abelian Q e f)
    (two : Plus Q e f e e h) (sq : Times Q e f h h i) (cu : Times Q e f i h t)
    (ex : Plus Q e f e x b) : PanelTrack Q e f o b h z t ↔ Cube Q e b z := by
  refine ⟨fun r => ?_,panel_track_cube p sq cu⟩
  obtain ⟨j,bb⟩ := p.product ex.1 ex.1
  obtain ⟨w,jb⟩ := p.product (product_axis bb) ex.1
  have mul := p.incidence.projective_times p.moves
  have g : Cube Q e b w := ⟨j,(mul _ _ _).mpr bb,(mul _ _ _).mpr jb⟩
  exact (panel_track_cube p sq cu g).unique p anc comm two r ▸ g

#print axioms panel_clock_injective
#print axioms PanelTrack.width
#print axioms panel_track_cube
#print axioms panel_track_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

import ReturnFrameSeed

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Every point can be reached by a motion of the same projection
    geometry. No requirement of progress is used. -/
theorem cf_move (g : cf_seed Q e o M) (x : X) : ∃ T, Generation.Parallel Q T ∧ T o x := by
  have z := (cf_empty g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  obtain ⟨_,p,u⟩ := rl_translate ((s.origin o).mp z) (fun h => l ((s.origin e).mpr h))
    (gr_axes g.1 z l (g.2.2.1)) (gr_orient s g.2.2.2.1)
    (parallel_under s g.2.1.1) g.2.1.2.1 x
  exact ⟨_,parallel_under s.reverse p,u⟩

theorem cf_pair (g : cf_seed Q e o M) (d : sc_pair Q U V) :
    Generation.Parallel Q U ∧ U o o := by
  obtain ⟨z,c⟩ := cf_empty g
  have s := sx_graph g.1 z (ex_live_e g.1 g.2.1)
  obtain ⟨a,oa⟩ := d.1.1 o
  exact ⟨parallel_under s.reverse (sc_link g.1 s d).parallel,
    (c a).mp ((sc_origin d oa).mp z) ▸ oa⟩

theorem cf_live (g : cf_seed Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) : Origin Q x ↔ Origin Q y := by
  obtain ⟨z,c⟩ := cf_empty g
  constructor
  · intro zx
    have row := dc_parallel_row g.1 p oo xy (fun t => ⟨fun h => (z t h).elim,fun h => (zx t h).elim⟩)
    exact fun t h => z t ((row t).mpr h)
  intro zy
  have row := dc_parallel_row g.1 (parallel_reverse p) oo xy
    (fun t => ⟨fun h => (z t h).elim,fun h => (zy t h).elim⟩)
  exact fun t h => z t ((row t).mpr h)

/-- Every parallel motion fixing zero preserves each direction. -/
theorem cf_aligned (g : cf_seed Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) : Aligned Q x y := by
  obtain ⟨z,c⟩ := cf_empty g
  have r := g.2.2.1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  have ax := gr_axes g.1 z l r
  have rot := gr_orient s g.2.2.2.1
  have ho := (s.origin o).mp z
  have ne := fun h => l ((s.origin e).mpr h)
  obtain ⟨f,nf,ef⟩ := g.2.2.2.2
  obtain ⟨k,nk,kx⟩ := tr_perp ho ne ax rot (fun h => nf ((s.origin f).mpr h))
    ((sc_transfer s).mp ef) x
  have self : ¬ sx_quiet Q e e := fun q => z e (((ex_contact g.1 g.2.1 r.1).2 _ _ g.2.1.2.1).mpr q)
  have quiet : Same (Links (sx_edges Q e o)) k o x :=
    fun t rt => ⟨fun h => (ho t h).elim,fun h => (kx t rt h).elim⟩
  have ky := ((parallel_under s p).compare nk oo xy).mp quiet
  rcases (ex_classify g.1 g.2.1 r.1 (fun _ h => ct_partner r h) g.2.2.2.1 x).2 with eq|⟨t,xt⟩
  · have zy := (cf_live g p oo xy).mp ((c x).mpr eq)
    exact ⟨y,zero_axis zy,fun _ => Iff.rfl⟩
  have nx := fun h => (s.origin x).mpr h t xt
  exact (aligned_change s _ _).mpr (tr_local ho ne ax rot (tr_layers s r.1)
    (fun q => self ((sc_transfer s).mpr q)) nx nk (sc_reverse ho ax rot nx kx)
    (fun t rt h => ho t ((ky t rt).mpr h)))

theorem cf_slide_unit (g : cf_seed Q e o M) (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) :
    ∃ U V, sc_pair Q U V ∧ U o o ∧ Chain U M o e ∧ Slide Q f (Chain U M) := by
  obtain ⟨zero,_⟩ := cf_empty g
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 zero ne
  have loc := g.2.2.1
  have ax := gr_axes g.1 zero ne loc
  have rot := gr_orient s g.2.2.2.1
  have z := (s.origin o).mp zero
  have live := fun h => ne ((s.origin e).mpr h)
  have n := fun h => nf ((s.origin f).mpr h)
  have q := (sc_transfer s).mp ef
  have self : ¬ sx_quiet Q e e :=
    fun v => zero e (((ex_contact g.1 g.2.1 loc.1).2 _ _ g.2.1.2.1).mpr v)
  have test (k : X) : (∃ t, Radial (Links (sx_edges Q e o)) e t ∧
      Links (sx_edges Q e o) k t) ∨ sx_quiet (Links (sx_edges Q e o)) e k :=
    (ex_decide g.1 g.2.1 loc.1 k).imp (fun ⟨t,r,h⟩ =>
      ⟨t,(s.radial _ _).mp r,(s _ _).mp h⟩) (sc_transfer s).mp
  obtain ⟨a,ae⟩ := (ex_contact g.1 g.2.1 loc.1).1
  obtain ⟨x,xf⟩ := tr_filled z ax rot ((s _ _).mp (g.1 _ _ ae)) n
  have p := parallel_under s g.2.1.1
  obtain ⟨U,V,y,d,oo,xy,yf⟩ := uf_compensate z live ax rot test p g.2.1.2.1 n q xf
  have oe : Chain U M o e := ⟨o,oo,g.2.1.2.1⟩
  have slide := tr_slide z live ax rot (tr_layers s loc.1) (fun v => self ((sc_transfer s).mpr v))
    (chain_parallel d.parallel p) oe test q xy xf yf
  exact ⟨U,V,sc_pair_of s d,oo,oe,bn_move_slide s.reverse slide⟩

theorem cf_reverse (g : cf_seed Q e o M) (ny : ¬ Origin Q y)
    (q : sx_quiet Q x y) : sx_quiet Q y x := by
  have z := (cf_empty g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  exact (sc_transfer s).mpr (sc_reverse ((s.origin o).mp z) (gr_axes g.1 z l (g.2.2.1))
    (gr_orient s g.2.2.2.1) (fun h => ny ((s.origin y).mpr h)) ((sc_transfer s).mp q))

/-- Transport the compensated motion to any point on the reference axis.
    No length comparison at the new point is required. -/
theorem cf_axis_slide (g : cf_seed Q e o M) (nk : ¬ Origin Q k)
    (al : Aligned Q e a) (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  obtain ⟨z,c⟩ := cf_empty g
  have l := ex_live_e g.1 g.2.1
  have ne : e≠o := fun eq => l ((c _).mpr eq)
  rcases ct_partner (g.2.2.1) (ct_aligned ne g.2.2.1 al) with eq|⟨U,V,d,ea⟩
  · subst a
    refine ⟨Eq,⟨⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩,?_⟩,rfl⟩
    · rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl
    rintro _ _ rfl
    exact ident
  have na := fun h => l ((sc_origin d ea).mpr h)
  have ak := cf_reverse g na (x:=k) (fun t rt h => z t ((ka t rt).mpr h))
  have ek : sx_quiet Q e k := by
    intro t rt kt
    obtain ⟨v,rv,row⟩ := total_aligned_flip ((d.1.2.2 ea t).mp
      (total_aligned_flip (show Aligned Q e t from ⟨t,rt,fun _ => Iff.rfl⟩)))
    exact ak v rv (g.1 _ _ ((row k).mpr (g.1 _ _ kt)))
  obtain ⟨_,_,_,_,oe,sl⟩ := cf_slide_unit g nk ek
  obtain ⟨p,oo⟩ := cf_pair g d
  exact ⟨_,via_motion (parallel_reverse p) nk sl,o,e,oo,oe,ea⟩

theorem cf_begin (g : cf_seed Q e o M) (nk : ¬ Origin Q k)
    (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  obtain ⟨b,D,d,ab,al⟩ := g.2.2.2.1 a
  obtain ⟨j,kj⟩ := d.left k
  obtain ⟨t,ot⟩ := d.left o
  obtain ⟨z,c⟩ := cf_empty g
  have oo : D o o := (c t).mp ((d.origin ot).mp z) ▸ ot
  obtain ⟨T,s,ob⟩ := cf_axis_slide g (fun h => nk ((d.origin kj).mpr h)) al (d.same kj oo ab ka)
  exact ⟨_,via_slide d kj s,o,b,oo,ob,ab⟩

/-- All slides exist, even if the specified displacement has a fixed
    point and the entire incidence graph admits no calibrated unit. -/
theorem cf_slides (g : cf_seed Q e o M) : Generation.Slides Q := by
  intro k nk x y s
  obtain ⟨T,t,ox⟩ := cf_move g x
  obtain ⟨a,ay⟩ := t.onto y
  obtain ⟨A,sl,oa⟩ := cf_begin g nk ((t.compare nk ox ay).mpr s)
  exact ⟨_,via_motion (parallel_reverse t) nk sl,o,a,ox,oa,ay⟩

/-- A moving row must lie in every fixed direction. For this implication
    no action on the opposite endpoint of incidence is assumed. -/
theorem cf_spread (g : cf_seed Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) :
    SameRow Q x y ∨ ∀ a b, P a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨u,r,s⟩ := cf_aligned g p oo xy
  rcases r with eq|miss
  · subst u
    exact .inl s
  right
  intro a b ab fixed
  right
  rintro ⟨t,at',xt⟩
  have live : ¬ Origin Q t := fun z => z x (g.1 x t xt)
  have high := (p.compare live ab xy).mp (rb_shift_meet g.1 at' xt)
  have yt := (high t (.inl rfl)).mp ((fixed t).mp at')
  exact miss ⟨t,xt,(s t).mpr yt⟩

/-- Any nonzero direction has a transverse direction. -/
theorem cf_outside (g : cf_seed Q e o M) (nx : ¬ Origin Q x) : ¬ ∀ y, Aligned Q x y := by
  have z := (cf_empty g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  have ax := gr_axes g.1 z l (g.2.2.1)
  have rot := gr_orient s g.2.2.2.1
  have ho := (s.origin o).mp z
  obtain ⟨f,nf,ef⟩ := g.2.2.2.2
  obtain ⟨k,nk,kx⟩ := tr_perp ho (fun h => l ((s.origin e).mpr h)) ax rot
    (fun h => nf ((s.origin f).mpr h)) ((sc_transfer s).mp ef) x
  have xk := sc_reverse ho ax rot (fun h => nx ((s.origin _).mpr h)) kx
  exact ge_off g.1 (fun h => nk ((s.origin k).mp h)) ((sc_transfer s).mpr xk)

theorem cf_swap_line (g : cf_seed Q e o M) (nx : ¬ Origin Q x) (na : ¬ Origin Q a)
    (ax : Aligned Q a x) : Aligned Q x y → Aligned Q a y := by
  have z := (cf_empty g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  obtain ⟨_,_,m,ea⟩ := sc_orbit ((s.origin o).mp z) (gr_axes g.1 z l (g.2.2.1))
    (gr_orient s g.2.2.2.1) (fun h => na ((s.origin _).mpr h))
    (fun h => nx ((s.origin _).mpr h)) ((aligned_change s _ _).mp ax)
  exact fun xy => (aligned_change s _ _).mpr (total_on_axis m ea ((aligned_change s _ _).mp xy))

/-- A parallel motion fixing zero and one other row fixes every row. -/
theorem cf_centred (g : cf_seed Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (na : ¬ Origin Q a) (ab : P a b) (fixed : SameRow Q a b)
    (xy : P x y) : SameRow Q x y := by
  rcases cf_spread g p oo xy with row|off
  · exact row
  have ax : Aligned Q a x := ⟨x,off _ _ ab fixed,fun _ => Iff.rfl⟩
  have zero : Origin Q x := by
    intro t xt
    have nx : ¬ Origin Q x := fun h => h t xt
    apply cf_outside g na
    intro u
    obtain ⟨v,uv⟩ := p.total u
    rcases cf_spread g p oo uv with same|sep
    · exact cf_swap_line g nx na ax (total_aligned_flip ⟨x,off _ _ uv same,fun _ => Iff.rfl⟩)
    exact ⟨u,sep _ _ ab fixed,fun _ => Iff.rfl⟩
  have zy := (cf_live g p oo xy).mp zero
  exact fun t => ⟨fun k => (zero t k).elim,fun k => (zy t k).elim⟩

#print axioms cf_move
#print axioms cf_pair
#print axioms cf_live
#print axioms cf_aligned
#print axioms cf_slide_unit
#print axioms cf_reverse
#print axioms cf_axis_slide
#print axioms cf_begin
#print axioms cf_slides
#print axioms cf_spread
#print axioms cf_outside
#print axioms cf_swap_line
#print axioms cf_centred
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

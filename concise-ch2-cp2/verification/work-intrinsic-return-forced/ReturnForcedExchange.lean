import ReturnPolarityExample

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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


/-- A trial displacement and orientation, with no preferred
    symmetry aligning a transverse direction. -/
def fj_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧ ge_axis Q e o ∧
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧ e≠o

theorem fj_local_axis (g : fj_base Q e o M) : ct_axis Q e o :=
  ⟨ex_angular g.1 g.2.2.1 (.inl rfl) g.2.2.2.2,fun _ => ge_target (ex_live_e g.1 g.2.1) g.2.2.1⟩

theorem fj_origin (g : fj_base Q e o M) :
    Origin Q o ∧ (∀ x, Origin Q x ↔ x=o) ∧ ∀ x, rb_still Q x ↔ x=o := by
  have r := fj_local_axis g
  have a := fun x (h : Radial Q e x) => ct_partner r h
  have rot := g.2.2.2.1
  exact ⟨ex_origin g.1 g.2.1 r.1 a rot,fun x => (ex_classify g.1 g.2.1 r.1 a rot x).1,
    ex_stationary g.1 g.2.1 r.1 a rot⟩

theorem fj_quiet (g : fj_base Q e o M) : ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f :=
  ge_quiet (ex_live_e g.1 g.2.1) g.2.2.2.2 g.2.2.1

/-! The following pre-calibration arguments generalize ReturnUniformSpace
    through ReturnUniformExchange to the weaker hypotheses above. -/

section
variable {P R U V A B T : X → X → Prop}

/-- Every point can be reached by a motion of the same projection
    geometry. No requirement of progress is used. -/
theorem fj_move (g : fj_base Q e o M) (x : X) : ∃ T, Generation.Parallel Q T ∧ T o x := by
  have z := (fj_origin g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  obtain ⟨_,p,u⟩ := rl_translate ((s.origin o).mp z) (fun h => l ((s.origin e).mpr h))
    (gr_axes g.1 z l (fj_local_axis g)) (gr_orient s g.2.2.2.1)
    (parallel_under s g.2.1.1) g.2.1.2.1 x
  exact ⟨_,parallel_under s.reverse p,u⟩

theorem fj_pair (g : fj_base Q e o M) (d : sc_pair Q U V) :
    Generation.Parallel Q U ∧ U o o := by
  obtain ⟨z,c,_⟩ := fj_origin g
  have s := sx_graph g.1 z (ex_live_e g.1 g.2.1)
  obtain ⟨a,oa⟩ := d.1.1 o
  exact ⟨parallel_under s.reverse (sc_link g.1 s d).parallel,
    (c a).mp ((sc_origin d oa).mp z) ▸ oa⟩

theorem fj_live (g : fj_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) : Origin Q x ↔ Origin Q y := by
  obtain ⟨z,c,_⟩ := fj_origin g
  constructor
  · intro zx
    have row := dc_parallel_row g.1 p oo xy (fun t => ⟨fun h => (z t h).elim,fun h => (zx t h).elim⟩)
    exact fun t h => z t ((row t).mpr h)
  intro zy
  have row := dc_parallel_row g.1 (parallel_reverse p) oo xy
    (fun t => ⟨fun h => (z t h).elim,fun h => (zy t h).elim⟩)
  exact fun t h => z t ((row t).mpr h)

/-- Every parallel motion fixing zero preserves each direction. -/
theorem fj_aligned (g : fj_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) : Aligned Q x y := by
  obtain ⟨z,c,_⟩ := fj_origin g
  have r := fj_local_axis g
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  have ax := gr_axes g.1 z l r
  have rot := gr_orient s g.2.2.2.1
  have ho := (s.origin o).mp z
  have ne := fun h => l ((s.origin e).mpr h)
  obtain ⟨f,nf,ef⟩ := fj_quiet g
  obtain ⟨k,nk,kx⟩ := tr_perp ho ne ax rot (fun h => nf ((s.origin f).mpr h))
    ((sc_transfer s).mp ef) x
  have self : ¬ sx_quiet Q e e := fun q => z e (((ex_contact g.1 g.2.1 r.1).2 _ _ g.2.1.2.1).mpr q)
  have quiet : Same (Links (sx_edges Q e o)) k o x :=
    fun t rt => ⟨fun h => (ho t h).elim,fun h => (kx t rt h).elim⟩
  have ky := ((parallel_under s p).compare nk oo xy).mp quiet
  rcases (ex_classify g.1 g.2.1 r.1 (fun _ h => ct_partner r h) g.2.2.2.1 x).2 with eq|⟨t,xt⟩
  · have zy := (fj_live g p oo xy).mp ((c x).mpr eq)
    exact ⟨y,zero_axis zy,fun _ => Iff.rfl⟩
  have nx := fun h => (s.origin x).mpr h t xt
  exact (aligned_change s _ _).mpr (tr_local ho ne ax rot (tr_layers s r.1)
    (fun q => self ((sc_transfer s).mpr q)) nx nk (sc_reverse ho ax rot nx kx)
    (fun t rt h => ho t ((ky t rt).mpr h)))
end

section
variable {P R U V A B T : X → X → Prop}

/-- A moving row must lie in every fixed direction. For this implication
    no action on the opposite endpoint of incidence is assumed. -/
theorem fj_spread (g : fj_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (xy : P x y) :
    SameRow Q x y ∨ ∀ a b, P a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨u,r,s⟩ := fj_aligned g p oo xy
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
theorem fj_outside (g : fj_base Q e o M) (nx : ¬ Origin Q x) : ¬ ∀ y, Aligned Q x y := by
  have z := (fj_origin g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  have ax := gr_axes g.1 z l (fj_local_axis g)
  have rot := gr_orient s g.2.2.2.1
  have ho := (s.origin o).mp z
  obtain ⟨f,nf,ef⟩ := fj_quiet g
  obtain ⟨k,nk,kx⟩ := tr_perp ho (fun h => l ((s.origin e).mpr h)) ax rot
    (fun h => nf ((s.origin f).mpr h)) ((sc_transfer s).mp ef) x
  have xk := sc_reverse ho ax rot (fun h => nx ((s.origin _).mpr h)) kx
  exact ge_off g.1 (fun h => nk ((s.origin k).mp h)) ((sc_transfer s).mpr xk)

theorem fj_swap_line (g : fj_base Q e o M) (nx : ¬ Origin Q x) (na : ¬ Origin Q a)
    (ax : Aligned Q a x) : Aligned Q x y → Aligned Q a y := by
  have z := (fj_origin g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  obtain ⟨_,_,m,ea⟩ := sc_orbit ((s.origin o).mp z) (gr_axes g.1 z l (fj_local_axis g))
    (gr_orient s g.2.2.2.1) (fun h => na ((s.origin _).mpr h))
    (fun h => nx ((s.origin _).mpr h)) ((aligned_change s _ _).mp ax)
  exact fun xy => (aligned_change s _ _).mpr (total_on_axis m ea ((aligned_change s _ _).mp xy))

/-- A parallel motion fixing zero and one other row fixes every row. -/
theorem fj_centred (g : fj_base Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) (na : ¬ Origin Q a) (ab : P a b) (fixed : SameRow Q a b)
    (xy : P x y) : SameRow Q x y := by
  rcases fj_spread g p oo xy with row|off
  · exact row
  have ax : Aligned Q a x := ⟨x,off _ _ ab fixed,fun _ => Iff.rfl⟩
  have zero : Origin Q x := by
    intro t xt
    have nx : ¬ Origin Q x := fun h => h t xt
    apply fj_outside g na
    intro u
    obtain ⟨v,uv⟩ := p.total u
    rcases fj_spread g p oo uv with same|sep
    · exact fj_swap_line g nx na ax (total_aligned_flip ⟨x,off _ _ uv same,fun _ => Iff.rfl⟩)
    exact ⟨u,sep _ _ ab fixed,fun _ => Iff.rfl⟩
  have zy := (fj_live g p oo xy).mp zero
  exact fun t => ⟨fun k => (zero t k).elim,fun k => (zy t k).elim⟩
end

section
theorem fj_slide_unit (g : fj_base Q e o M) (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) :
    ∃ U V, sc_pair Q U V ∧ U o o ∧ Chain U M o e ∧ Slide Q f (Chain U M) := by
  obtain ⟨zero,_,_⟩ := fj_origin g
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 zero ne
  have loc := fj_local_axis g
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
end

section
variable {P R U V A B T : X → X → Prop}

theorem fj_reverse (g : fj_base Q e o M) (ny : ¬ Origin Q y)
    (q : sx_quiet Q x y) : sx_quiet Q y x := by
  have z := (fj_origin g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  exact (sc_transfer s).mpr (sc_reverse ((s.origin o).mp z) (gr_axes g.1 z l (fj_local_axis g))
    (gr_orient s g.2.2.2.1) (fun h => ny ((s.origin y).mpr h)) ((sc_transfer s).mp q))

/-- Transport the compensated motion to any point on the reference axis.
    No length comparison at the new point is required. -/
theorem fj_axis_slide (g : fj_base Q e o M) (nk : ¬ Origin Q k)
    (al : Aligned Q e a) (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  obtain ⟨z,c,_⟩ := fj_origin g
  have l := ex_live_e g.1 g.2.1
  have ne : e≠o := fun eq => l ((c _).mpr eq)
  rcases ct_partner (fj_local_axis g) (ge_aligned l ne g.2.2.1 al) with eq|⟨U,V,d,ea⟩
  · subst a
    refine ⟨Eq,⟨⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩,?_⟩,rfl⟩
    · rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl
    rintro _ _ rfl
    exact ident
  have na := fun h => l ((sc_origin d ea).mpr h)
  have ak := fj_reverse g na (x:=k) (fun t rt h => z t ((ka t rt).mpr h))
  have ek : sx_quiet Q e k := by
    intro t rt kt
    obtain ⟨v,rv,row⟩ := total_aligned_flip ((d.1.2.2 ea t).mp
      (total_aligned_flip (show Aligned Q e t from ⟨t,rt,fun _ => Iff.rfl⟩)))
    exact ak v rv (g.1 _ _ ((row k).mpr (g.1 _ _ kt)))
  obtain ⟨_,_,_,_,oe,sl⟩ := fj_slide_unit g nk ek
  obtain ⟨p,oo⟩ := fj_pair g d
  exact ⟨_,via_motion (parallel_reverse p) nk sl,o,e,oo,oe,ea⟩

theorem fj_begin (g : fj_base Q e o M) (nk : ¬ Origin Q k)
    (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  obtain ⟨b,D,d,ab,al⟩ := g.2.2.2.1 a
  obtain ⟨j,kj⟩ := d.left k
  obtain ⟨t,ot⟩ := d.left o
  obtain ⟨z,c,_⟩ := fj_origin g
  have oo : D o o := (c t).mp ((d.origin ot).mp z) ▸ ot
  obtain ⟨T,s,ob⟩ := fj_axis_slide g (fun h => nk ((d.origin kj).mpr h)) al (d.same kj oo ab ka)
  exact ⟨_,via_slide d kj s,o,b,oo,ob,ab⟩

/-- All slides exist, even if the specified displacement has a fixed
    point and the entire incidence graph admits no calibrated unit. -/
theorem fj_slides (g : fj_base Q e o M) : Generation.Slides Q := by
  intro k nk x y s
  obtain ⟨T,t,ox⟩ := fj_move g x
  obtain ⟨a,ay⟩ := t.onto y
  obtain ⟨A,sl,oa⟩ := fj_begin g nk ((t.compare nk ox ay).mpr s)
  exact ⟨_,via_motion (parallel_reverse t) nk sl,o,a,ox,oa,ay⟩
end

section
/-- Two live directions in the same pencil test the same projection. -/
theorem fj_four_change (g : fj_base Q e o M) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (al : Aligned Q a b) (x y : X) : Same Q b x y ↔ Same Q a x y := by
  have ho := (fj_origin g).1
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 ho ne
  have ab := sc_orbit ((s.origin o).mp ho) (gr_axes g.1 ho ne (fj_local_axis g))
    (gr_orient s g.2.2.2.1) (fun h => na ((s.origin a).mpr h))
    (fun h => nb ((s.origin b).mpr h)) ((aligned_change s _ _).mp al)
  exact (s.same b x y).trans ((cm_partner_same ab _ _).trans (s.same a x y).symm)

/-- If two live directions are not aligned, their joint projection
    identifies each row. This uses a move to the initial point and
    the shortening of a two-step path of quiet directions. -/
theorem fj_four_separate (g : fj_base Q e o M) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (off : ¬ Aligned Q a b) : Generation.Separates Q a b := by
  have ho := (fj_origin g).1
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 ho ne
  have ax := gr_axes g.1 ho ne (fj_local_axis g)
  have rot := gr_orient s g.2.2.2.1
  have z := (s.origin o).mp ho
  have self : ¬ sx_quiet Q e e :=
    fun q => ho e (((ex_contact g.1 g.2.1 (fj_local_axis g).1).2 _ _ g.2.1.2.1).mpr q)
  have detect : Detects Q a b := by
    intro u low t ut
    have nu : ¬ Origin Q u := fun h => h t ut
    have au : sx_quiet Q a u := fun v r => low v (.inl r)
    have bu : sx_quiet Q b u := fun v r => low v (.inr r)
    have n : ¬ Origin (Links (sx_edges Q e o)) u := fun h => nu ((s.origin u).mpr h)
    have ub := sc_reverse z ax rot n ((sc_transfer s).mp bu)
    exact off ((aligned_change s _ _).mpr (tr_local z (fun h => ne ((s.origin e).mpr h))
      ax rot (tr_layers s (fj_local_axis g).1) (fun q => self ((sc_transfer s).mpr q))
      (fun h => na ((s.origin a).mpr h)) n ((sc_transfer s).mp au) ub))
  intro u v h k
  obtain ⟨_,p,ou⟩ := fj_move g u
  exact detects_row detect g.1 ho na nb p ou h k

/-- Translate the second row to zero and use the projection foot
    on the reference axis. This constructs a crossing for any live
    transverse direction. -/
theorem fj_four_cross (g : fj_base Q e o M) (nf : ¬ Origin Q f)
    (ef : sx_quiet Q e f) : Generation.Crossing Q e f := by
  have ho := (fj_origin g).1
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 ho ne
  have ax := gr_axes g.1 ho ne (fj_local_axis g)
  have rot := gr_orient s g.2.2.2.1
  have z := (s.origin o).mp ho
  have n : ¬ Origin (Links (sx_edges Q e o)) e := fun h => ne ((s.origin e).mpr h)
  have test (k : X) : (∃ t, Radial (Links (sx_edges Q e o)) e t ∧
      Links (sx_edges Q e o) k t) ∨ sx_quiet (Links (sx_edges Q e o)) e k :=
    (ex_decide g.1 g.2.1 (fj_local_axis g).1 k).imp (fun ⟨t,r,h⟩ =>
      ⟨t,(s.radial _ _).mp r,(s _ _).mp h⟩) (sc_transfer s).mp
  have hit := (test e).resolve_right fun quiet =>
    ho e (((ex_contact g.1 g.2.1 (fj_local_axis g).1).2 _ _ g.2.1.2.1).mpr
      ((sc_transfer s).mpr quiet))
  intro x y
  obtain ⟨_,p,oy⟩ := fj_move g y
  obtain ⟨u,ux⟩ := p.onto x
  obtain ⟨w,fw,uw⟩ := gr_foot z n ax rot (fun h => nf ((s.origin f).mpr h))
    ((sc_transfer s).mp ef) test n hit u
  obtain ⟨v,wv⟩ := p.total w
  exact ⟨v,(p.compare ne ux wv).mp ((s.same _ _ _).mpr uw),
    flip ((p.compare nf oy wv).mp ((s.same _ _ _).mpr fw))⟩

/-- Turning a desired direction onto the original axis and pulling
    the crossing back supplies its transverse partner. -/
theorem fj_four_partner (g : fj_base Q e o M) (nf : ¬ Origin Q f)
    (ef : sx_quiet Q e f) (cross : Generation.Crossing Q e f) (nk : ¬ Origin Q k) :
    ∃ l, ¬ Origin Q l ∧ Generation.Crossing Q k l ∧ sx_quiet Q k l := by
  have ho := (fj_origin g).1
  have ne := ex_live_e g.1 g.2.1
  obtain ⟨a,D,d,ka,ea⟩ := g.2.2.2.1 k
  have na : ¬ Origin Q a := fun z => nk ((d.origin ka).mpr z)
  obtain ⟨l,lf⟩ := d.right f
  refine ⟨l,fun z => nf ((d.origin lf).mp z),?_,?_⟩
  · intro x y
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨v,yv⟩ := d.left y
    obtain ⟨w,uw,wv⟩ := cross u v
    obtain ⟨z,zw⟩ := d.right w
    exact ⟨z,d.flip.same ka xu zw ((fj_four_change g ne na ea _ _).mpr uw),
      d.flip.same lf zw yv wv⟩
  have ez : Same Q e o f :=
    fun t rt => ⟨fun h => (ho t h).elim,fun h => (ef t rt h).elim⟩
  have az := (fj_four_change g ne na ea o f).mpr ez
  exact sn_move_quiet d.flip ka lf (fun t r h => ho t ((az t r).mpr h))

/-- A point with two occupied original projections supplies an
    oblique direction. The new transverse pair separates the two old
    directions. No step growth or contact with a particular opposite
    point is required. -/
theorem fj_four (g : fj_base Q e o M) : Generation.Four Q := by
  have ho := (fj_origin g).1
  have ne := ex_live_e g.1 g.2.1
  obtain ⟨f,nf,ef⟩ := fj_quiet g
  have cross := fj_four_cross g nf ef
  have occupied (a : X) (na : ¬ Origin Q a) : ∃ x, Q x a := by
    have r := fj_local_axis g
    obtain ⟨x,ax⟩ := ((ex_classify g.1 g.2.1 r.1 (fun _ h => ct_partner r h)
      g.2.2.2.1 a).2).resolve_left (fun eq => na (eq.symm ▸ ho))
    exact ⟨x,g.1 _ _ ax⟩
  obtain ⟨x,xe⟩ := occupied e ne
  obtain ⟨y,yf⟩ := occupied f nf
  obtain ⟨k,xk,ky⟩ := cross x y
  have ke := (xk e (.inl rfl)).mp xe
  have kf := (ky f (.inl rfl)).mpr yf
  have nk : ¬ Origin Q k := fun h => h e ke
  obtain ⟨l,nl,cut,kl⟩ := fj_four_partner g nf ef cross nk
  have s := sx_graph g.1 ho ne
  have ax := gr_axes g.1 ho ne (fj_local_axis g)
  have rot := gr_orient s g.2.2.2.1
  have back {a b : X} (live : ¬ Origin Q b) (q : sx_quiet Q a b) : sx_quiet Q b a :=
    (sc_transfer s).mpr (sc_reverse ((s.origin o).mp ho) ax rot
      (fun z => live ((s.origin _).mpr z)) ((sc_transfer s).mp q))
  have first {a b : X} (q : sx_quiet Q a b) (hit : Q k b) : ¬ Aligned Q a k := by
    rintro ⟨t,r,row⟩
    exact q t r (g.1 _ _ ((row b).mpr hit))
  have last {a : X} (na : ¬ Origin Q a) (hit : Q k a) : ¬ Aligned Q a l := by
    intro al
    have lk := back nl kl
    have same : Same Q l o k :=
      fun t r => ⟨fun h => (ho t h).elim,fun h => (lk t r h).elim⟩
    exact ho a (((fj_four_change g na nl al o k).mp same a (.inl rfl)).mpr hit)
  exact ⟨e,f,k,l,ne,nf,nk,nl,cross,cut,
    fj_four_separate g ne nk (first ef kf),fj_four_separate g ne nl (last ne ke),
    fj_four_separate g nf nk (first (back nf ef) ke),fj_four_separate g nf nl (last nf kf)⟩
end

section
variable {P R U V A B T : X → X → Prop}

theorem fj_classify (g : fj_base Q e o M) (x : X) :
    (Origin Q x ↔ x=o) ∧ (x=o ∨ ∃ t, Q x t) :=
  ex_classify g.1 g.2.1 (fj_local_axis g).1 (fun _ r => ct_partner (fj_local_axis g) r) g.2.2.2.1 x

theorem fj_local (g : fj_base Q e o M) : rb_local Q e o := by
  have l := ex_live_e g.1 g.2.1
  exact ge_local g.1 l (fun eq => l ((fj_classify g e).1.mpr eq)) g.2.2.1

theorem fj_pin (g : fj_base Q e o M) : DistinctAxis Q e :=
  rb_axis g.1 (fj_origin g).1 (ex_live_e g.1 g.2.1) (fj_local g)

theorem fj_not_quiet (g : fj_base Q e o M) : ¬ sx_quiet Q e e :=
  fun q => (fj_origin g).1 e (((ex_contact g.1 g.2.1 (fj_local_axis g).1).2 _ _ g.2.1.2.1).mpr q)

theorem fj_positive (g : fj_base Q e o M) : ∃ t, Radial Q e t ∧ Q e t :=
  (ex_decide g.1 g.2.1 (fj_local_axis g).1 e).resolve_right (fj_not_quiet g)

theorem fj_away (g : fj_base Q e o M) (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) :
    ¬ Aligned Q e f := by
  have z := (fj_origin g).1
  have l := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 z l
  exact fun al => tr_away ((s.origin o).mp z) (gr_axes g.1 z l (fj_local_axis g))
    (fun h => fj_not_quiet g ((sc_transfer s).mpr h)) (fun h => nf ((s.origin f).mpr h))
    ((sc_transfer s).mp ef) ((aligned_change s _ _).mp al)

/-- Repeated walks give genuine square roots on the axis before
    any requirement that the displacement keep growing. -/
theorem fj_square (g : fj_base Q e o M) : rb_square Q e o := by
  have ne := ex_live_e g.1 g.2.1
  have h := fj_local g
  obtain ⟨f,nf,ef⟩ := fj_quiet g
  have fe := fj_reverse g nf ef
  have away := fj_away g nf ef
  intro a b ra rb
  rcases h a b ra rb with eq|eq|⟨M,N,U,V,S,z,m,p,eb,az,w,_,ret⟩
  · exact .inl eq
  · exact .inr (.inl eq)
  obtain ⟨W,r,ea,bz⟩ := rb_trace w
  have off : ¬ S f := by
    intro sf
    have af : Aligned Q a f := ⟨_,ret _ sf,fun _ => Iff.rfl⟩
    exact away (total_aligned_flip (((sc_pair_run r m).1.2.2 ea f).mpr
      (total_aligned_flip af)))
  obtain ⟨H,J,l,_,twice⟩ := sc_halve r ne nf ef fe off m
  obtain ⟨t,et,ta⟩ := (twice _ _).mp ea
  obtain ⟨v,bv,vz⟩ := (twice _ _).mp bz
  exact .inr (.inr ⟨H,J,U,V,t,v,z,l,p,eb,az,et,ta,bv,vz⟩)
end

section
variable {P R U V A B T : X → X → Prop}

/-- The entire additive group on incidence rows is already present
    before ruling out a fixed point. It is independent of the polarity sign. -/
theorem fj_addition (g : fj_base Q e o M) : SumLaws Q o := by
  have slides := fj_slides g
  have four := fj_four g
  have zero := (fj_origin g).1
  have ho : ∃ v, Origin Q v := ⟨o,zero⟩
  have rev := Generation.intrinsic_reversible ho slides four
  have pin {z : X} (s : SameRow Q o z) : z = o :=
    (fj_classify g _).1.mp (fun k h => zero k ((s k).mpr h))
  have both (x : X) : ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o := by
    obtain ⟨y,v⟩ := rev.onto x o
    obtain ⟨z,w⟩ := rev.total y x
    have eq := pin (four_comm four zero rev.toProbeSum v w)
    exact ⟨y,v,eq ▸ w⟩
  have at_origin {T : X → X → X → Prop} {x y : X} (t : ProbeSum Q T)
      (v : IntrinsicSum Q x y o) : T x y o := by
    obtain ⟨z,w⟩ := t.total x y
    exact pin (Generation.intrinsic_single ho four v ⟨_,t,w⟩) ▸ w
  refine ⟨zero,slides,four,rev,fun s t => Generation.intrinsic_single ho four s t,
    fun a b u v => four_assoc four zero rev.toProbeSum a b u v,
    fun s t => four_comm four zero rev.toProbeSum s t,?_,both,?_,
    fun h g s t => Generation.sum_rows ho four h g s t,?_⟩
  · intro x y z u v l r eq k
    have back (nk : ¬ Origin Q k) : Q y k ↔ Q z k :=
      rev.back nk l r (fun w _ => eq w) k (Or.inl rfl)
    exact ⟨fun h => (back (fun o => o y (g.1 _ _ h))).mp h,
      fun h => (back (fun o => o z (g.1 _ _ h))).mpr h⟩
  · intro x k nk s
    obtain ⟨_,u,_⟩ := both x
    exact four_slide four zero u nk s
  intro x
  obtain ⟨y,u,v⟩ := both x
  exact ⟨y,fun t => ⟨at_origin t u,at_origin t v⟩⟩

theorem fj_pull (g : fj_base Q e o N) (m : Generation.Parallel Q M) (fix : M o o)
    (xa : M x a) (yb : M y b) (zc : M z c) (s : IntrinsicSum Q a b c) :
    IntrinsicSum Q x y z := by
  obtain ⟨T,h,t⟩ := s
  let R := fun u v w => ∃ j k l, M u j ∧ M v k ∧ M w l ∧ T j k l
  refine ⟨R,⟨?_,?_,?_⟩,a,b,c,xa,yb,zc,t⟩
  · intro u v
    obtain ⟨j,mj⟩ := m.total u
    obtain ⟨k,mk⟩ := m.total v
    obtain ⟨l,out⟩ := h.total j k
    obtain ⟨_,ml⟩ := m.onto l
    exact ⟨_,j,k,l,mj,mk,ml,out⟩
  · intro u hu v
    obtain rfl := (fj_classify g _).1.mp hu
    obtain ⟨j,mj⟩ := m.total v
    exact ⟨⟨_,j,j,fix,mj,mj,(h.zero hu j).1⟩,⟨j,_,j,mj,fix,mj,(h.zero hu j).2⟩⟩
  · rintro k _ _ _ _ _ _ nk dx dy ⟨_,_,_,u,v,w,g⟩ ⟨_,_,_,u',v',w',g'⟩
    exact (m.compare nk w w').mpr
      (h.compatible nk ((m.compare nk u u').mp dx) ((m.compare nk v v').mp dy) g g')

theorem fj_linear (g : fj_base Q e o M) (d : sc_pair Q U V)
    (xa : U x a) (yb : U y b) (zc : U z c) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q a b c :=
  fj_pull g (parallel_reverse (fj_pair g d).1) (fj_pair g d).2 xa yb zc s
end

section
variable {P R U V A B T : X → X → Prop}

theorem fj_radial (g : fj_base Q e o M) (d : sc_pair Q U V) (ea : U e a) :
    Radial Q e a := by
  have l := ex_live_e g.1 g.2.1
  exact ge_aligned l (fun eq => l ((fj_classify g e).1.mpr eq)) g.2.2.1 (d.1.aligned ea)

/-- At a radial contact t of e take the paired square root U,V
    with U²(e)=t. Then V²(t)=e, by symmetry and uniqueness on the ray. -/
theorem fj_square_contact (g : fj_base Q e o M)
    (rt : Radial Q e t) (et : Q e t) :
    ∃ U V a b, sc_pair Q U V ∧ U e a ∧ U a t ∧ V t b ∧ V b e ∧ Q a b := by
  have nt : t≠o := fun eq => (fj_origin g).1 _ (eq ▸ g.1 _ _ et)
  obtain ⟨U,V,_,_,a,_,_,d,_,_,_,ea,at',_⟩ :=
    ((fj_square g t t rt rt).resolve_left nt).resolve_left nt
  have v := sc_swap g.1 d
  obtain ⟨b,tb⟩ := v.1.1 t
  obtain ⟨w,bw⟩ := v.1.1 b
  have ew : Aligned Q e w := ((sc_double v).1.2.2 (show Chain V V t w from ⟨b,tb,bw⟩) e).mp
    ⟨t,rt,fun _ => Iff.rfl⟩
  have ab := (d.2.2 ea tb).mp et
  have wt := g.1 _ _ ((d.2.2 at' bw).mp ab)
  have eq := fj_pin g (x:=e) (.inl rfl) (fun k => (ge_touch ew et wt k).symm)
  exact ⟨U,V,a,b,d,ea,at',tb,eq ▸ bw,ab⟩

/-- The two orders of the paired actions agree at all inputs. -/
theorem fj_commute (g : fj_base Q e o M) (d : sc_pair Q U V) (p : sc_pair Q A B)
    (xy : Chain A U x y) (xz : Chain U A x z) : SameRow Q y z := by
  have l := ex_live_e g.1 g.2.1
  obtain ⟨t,_,et⟩ := fj_positive g
  have cross := ge_pair_cross et (ge_prior g.1 (fj_origin g).1 l (fj_local g)) d
  exact ge_commute g.1 l (fun eq => l ((fj_classify g e).1.mpr eq)) g.2.2.1 d cross p xy xz

/-- Two incident radial points are interchanged by a common action.
    They have been constructed without a choice of polarity sign. -/
theorem fj_exchange (g : fj_base Q e o M) :
    ∃ a b U V, Radial Q e a ∧ sc_pair Q U V ∧ U a b ∧ U b a ∧ Q a b := by
  obtain ⟨t,rt,et⟩ := fj_positive g
  obtain ⟨U,V,a,b,d,ea,at',tb,be,ab⟩ := fj_square_contact g rt et
  have v := sc_swap g.1 d
  have p := sc_join d v
  have ra := fj_radial g d ea
  obtain ⟨w,bw⟩ := p.1.1 b
  have row := fj_commute g d v (show Chain V U b a from ⟨e,be,ea⟩) bw
  exact ⟨_,_,_,_,ra,p,⟨t,at',tb⟩,(fj_pin g ra (fun k => (row k).symm)) ▸ bw,ab⟩

/-- Either polarity has a loop, or the interchanged points sum to
    zero. Their sum is fixed, so a nonzero sum forces every row fixed. -/
theorem fj_sign (g : fj_base Q e o M) (d : sc_pair Q U V)
    (ab : U a b) (ba : U b a) (hit : Q a b) :
    Q a a ∨ IntrinsicSum Q a b o := by
  have law := fj_addition g
  obtain ⟨s,sum⟩ := law.reversible.total a b
  rcases (fj_classify g s).2 with eq|⟨t,st⟩
  · exact .inr (eq ▸ sum)
  obtain ⟨w,sw⟩ := d.1.1 s
  have fixed := law.comm sum (fj_linear g d ab ba sw sum)
  obtain ⟨p,oo⟩ := fj_pair g d
  have same := fj_centred g p oo (fun z => z t st) sw fixed ab
  exact .inl ((same a).mpr (g.1 _ _ hit))
end

#print axioms fj_base
#print axioms fj_local_axis
#print axioms fj_origin
#print axioms fj_quiet
#print axioms fj_move
#print axioms fj_pair
#print axioms fj_live
#print axioms fj_aligned
#print axioms fj_spread
#print axioms fj_outside
#print axioms fj_swap_line
#print axioms fj_centred
#print axioms fj_slide_unit
#print axioms fj_reverse
#print axioms fj_axis_slide
#print axioms fj_begin
#print axioms fj_slides
#print axioms fj_four_change
#print axioms fj_four_separate
#print axioms fj_four_cross
#print axioms fj_four_partner
#print axioms fj_four
#print axioms fj_classify
#print axioms fj_local
#print axioms fj_pin
#print axioms fj_not_quiet
#print axioms fj_positive
#print axioms fj_away
#print axioms fj_square
#print axioms fj_addition
#print axioms fj_pull
#print axioms fj_linear
#print axioms fj_radial
#print axioms fj_square_contact
#print axioms fj_commute
#print axioms fj_exchange
#print axioms fj_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

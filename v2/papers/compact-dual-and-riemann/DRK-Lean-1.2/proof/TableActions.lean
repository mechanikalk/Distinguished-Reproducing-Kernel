import NativeGenerationShiftUnique

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Generation

/-! ## NativeTotalAction -/
section
variable {X : Type} {Q P : X → X → Prop}
variable {x y z r t : X}
variable {h : X}

theorem aligned_change (h : Equivalent Q P) (x y : X) : Aligned Q x y ↔ Aligned P x y :=
  exists_congr fun z => and_congr (h.radial x z)
    ⟨fun r t => (h z t).symm.trans ((r t).trans (h y t)),
      fun r t => (h z t).trans ((r t).trans (h y t).symm)⟩

end

/-! ## NativeTotalPairs -/
section
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {g i k x y z a b r s t u v m : X}
variable {K : X → X → X → Prop}
variable {M N : X → X → Prop} {h : X}

def LineMotion (Q T : X → X → Prop) :=
  (∀ x, ∃ y, T x y) ∧ (∀ y, ∃ x, T x y) ∧
    ∀ {x y}, T x y → ∀ k, Aligned Q k x ↔ Aligned Q k y

def LinkedPair (K : X → X → X → Prop) (M N : X → X → Prop) :=
  LineMotion (Links K) M ∧ LineMotion (Links K) N ∧
    ∀ {x y u v}, M x u → N y v → ∀ z, (K x y z ↔ K u v z) ∧ (K y x z ↔ K v u z)

theorem LinkedPair.link (m : LinkedPair K M N) (a : M x u) (b : N y v) :
    Links K x y ↔ Links K u v :=
  or_congr (exists_congr fun z => exists_congr fun _ => and_congr (m.2.2 a b z).1 Iff.rfl)
    (exists_congr fun z => exists_congr fun _ => and_congr (m.2.2 a b z).2 Iff.rfl)

theorem total_on_line (s : Same (Links K) k x y) (a : Aligned (Links K) k t) :
    Links K x t ↔ Links K y t := by
  obtain ⟨v,h,g⟩ := a
  exact (show Links K x t ↔ Links K x v from
      ⟨fun i => links_swap ((g x).mpr (links_swap i)),fun i => links_swap ((g x).mp (links_swap i))⟩).trans
    ((s v h).trans ⟨fun i => links_swap ((g y).mp (links_swap i)),
      fun i => links_swap ((g y).mpr (links_swap i))⟩)

theorem LinkedPair.parallel (m : LinkedPair K M N) : Generation.Parallel (Links K) M := by
  refine ⟨m.1.1,m.1.2.1,?_⟩
  intro k x y u v _ xu yv
  constructor
  · intro h t rt
    obtain ⟨s,st⟩ := m.2.1.2.1 t
    have eq := total_on_line h ((m.2.1.2.2 st k).mpr ⟨_,rt,fun _ => Iff.rfl⟩)
    exact (m.link xu st).symm.trans (eq.trans (m.link yv st))
  intro h t rt
  obtain ⟨s,ts⟩ := m.2.1.1 t
  have eq := total_on_line h ((m.2.1.2.2 ts k).mp ⟨_,rt,fun _ => Iff.rfl⟩)
  exact (m.link xu ts).trans (eq.trans (m.link yv ts).symm)

theorem LineMotion.aligned (m : LineMotion Q M) (r : M x y) : Aligned Q x y :=
  (m.2.2 r x).mp ⟨_,.inl rfl,fun _ => Iff.rfl⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Generation

/-! ## SymmetryCorePair -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e o a b h k m x y z u v t : X}
variable {M N : X → X → Prop}

/-- Two motions along directions. Only incidence of the moved
    arguments has to agree. No family of dilations occurs here. -/
def sc_pair (Q M N : X → X → Prop) :=
  LineMotion Q M ∧ LineMotion Q N ∧
  ∀ {x y u v}, M x u → N y v → (Q x y ↔ Q u v)

theorem sc_refl (Q : X → X → Prop) : sc_pair Q Eq Eq := by
  have m : LineMotion Q Eq := ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,
    fun h k => h ▸ Iff.rfl⟩
  exact ⟨m,m,fun a b => by cases a; cases b; exact Iff.rfl⟩

theorem sc_origin (m : sc_pair Q M N) (xu : M x u) :
    Origin Q x ↔ Origin Q u := by
  constructor
  · intro z v h
    obtain ⟨y,yv⟩ := m.2.1.2.1 v
    exact z _ ((m.2.2 xu yv).mpr h)
  intro z y h
  obtain ⟨v,yv⟩ := m.2.1.1 y
  exact z _ ((m.2.2 xu yv).mp h)

theorem sc_swap (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) : sc_pair Q N M :=
  ⟨m.2.1,m.1,fun a b => ⟨fun h => sym _ _ ((m.2.2 b a).mp (sym _ _ h)),
    fun h => sym _ _ ((m.2.2 b a).mpr (sym _ _ h))⟩⟩

theorem sc_row (m : sc_pair Q M N) (xy : M x y) (xz : M x z) : SameRow Q y z := by
  intro t
  obtain ⟨u,ut⟩ := m.2.1.2.1 t
  exact (m.2.2 xy ut).symm.trans (m.2.2 xz ut)

theorem sc_line (s : Equivalent Q (Links K)) (m : LineMotion Q M) :
    LineMotion (Links K) M :=
  ⟨m.1,m.2.1,fun h k => (aligned_change s k _).symm.trans
    ((m.2.2 h k).trans (aligned_change s k _))⟩

theorem sc_link (sym : ∀ x y, Q x y → Q y x) (s : Equivalent Q (Links (sx_edges Q e o)))
    (m : sc_pair Q M N) : LinkedPair (sx_edges Q e o) M N := by
  have n := sc_swap sym m
  exact ⟨sc_line s m.1,sc_line s m.2.1,fun a b z =>
    ⟨sx_rows (m.2.2 a b) (sc_origin m a) z,sx_rows (n.2.2 b a) (sc_origin n b) z⟩⟩

end

/-! ## ReturnBasisContact -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e a b h k m x y u t : X}
variable {M N : X → X → Prop}

/-- A witnessed contact survives either half of an incidence motion.
    Lifting from a row to its radial representative avoids deciding equality. -/
theorem rb_contact_move (sym : ∀ x y, Q x y → Q y x)
    (m : sc_pair Q M N) (xy : M x y) :
    (∃ t, Radial Q e t ∧ Q x t) ↔ ∃ t, Radial Q e t ∧ Q y t := by
  have lift {a b} (h : Aligned Q e a) (k : Q b a) : ∃ t, Radial Q e t ∧ Q b t := by
    obtain ⟨t,rt,row⟩ := h
    exact ⟨t,rt,sym _ _ ((row b).mpr (sym _ _ k))⟩
  constructor
  · rintro ⟨t,rt,xt⟩
    obtain ⟨u,tu⟩ := m.2.1.1 t
    exact lift ((m.2.1.2.2 tu e).mp ⟨t,rt,fun _ => Iff.rfl⟩) ((m.2.2 xy tu).mp xt)
  rintro ⟨u,ru,yu⟩
  obtain ⟨t,tu⟩ := m.2.1.2.1 u
  exact lift ((m.2.1.2.2 tu e).mpr ⟨u,ru,fun _ => Iff.rfl⟩) ((m.2.2 xy tu).mpr yu)

end

/-! ## ReturnBasisShiftStill -/
section
variable {X : Type} {Q : X → X → Prop}
variable {h k m x y z v t : X}
variable {M N : X → X → Prop}

/-- A point whose row is stationary under every half of a paired motion. -/
def rb_still (Q : X → X → Prop) (x : X) :=
  ∀ M N, sc_pair Q M N → ∀ z, M x z → SameRow Q x z

theorem rb_shift_back (p : sc_pair Q M N) :
    sc_pair Q (fun x z => M z x) (fun x z => N z x) :=
  ⟨⟨p.1.2.1,p.1.1,fun h k => (p.1.2.2 h k).symm⟩,
    ⟨p.2.1.2.1,p.2.1.1,fun h k => (p.2.1.2.2 h k).symm⟩,
    fun h k => (p.2.2 h k).symm⟩

/-- A moving neighbor would share a contact with its image, although
    that image is aligned with it. Only the same row is possible. -/
theorem rb_still_next (sym : ∀ x y, Q x y → Q y x) (fixed : rb_still Q x)
    (xy : Q x y) : rb_still Q y := by
  intro M N m z yz
  obtain ⟨v,xv⟩ := m.2.1.1 x
  have xz := (fixed _ _ (sc_swap sym m) _ xv z).mpr (sym _ _ ((m.2.2 yz xv).mp (sym _ _ xy)))
  obtain ⟨t,r,row⟩ := (m.1.2.2 yz y).mp ⟨_,.inl rfl,fun _ => Iff.rfl⟩
  obtain rfl := r.resolve_right (fun miss => miss ⟨x,sym _ _ xy,(row x).mpr (sym _ _ xz)⟩)
  exact row

end

/-! ## ReturnBasisTurn -/
section
variable {X : Type} {Q : X → X → Prop}
variable {m x y w v : X}
variable {M N : X → X → Prop}

theorem rb_hit (sym : ∀ x y, Q x y → Q y x)
    (m : sc_pair Q M N) (yw : M y w) (x : X) : ProbeHit Q M x y ↔ Q x w := by
  constructor
  · rintro ⟨v,yv,xv⟩
    exact sym _ _ ((sc_row m yv yw x).mp (sym _ _ xv))
  exact fun xw => ⟨w,yw,xw⟩

end

/-! ## ReturnPhaseLabRead -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e u v : X}
variable {A B P T : X → X → Prop}

/-- Only one ordered pair of motions varies. Its mate, run backwards
and then followed by the fixed P, gives the other path. Compare the
two orders just at the reference and allow repeated names. -/
def phl_read (Q : X → X → Prop) (e : X) (P : X → X → Prop) :=
  ∀ A B, sc_pair Q A B →
    let T := Chain (Reverse B) P
    ∃ u v, Chain T A e u ∧ Chain A T e v ∧ SameRow Q u v

end

/-! ## ReturnGeoCommute -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b k x y z t : X}
variable {U V : X → X → Prop}

theorem ge_saturate (p : sc_pair Q U V) :
    ∃ P, sc_pair Q P V ∧ ∀ x y z, U x y → SameRow Q y z → P x z := by
  let P := fun x z => ∃ y, U x y ∧ SameRow Q y z
  have inc {x y} (xy : U x y) : P x y := ⟨y,xy,fun _ => Iff.rfl⟩
  refine ⟨P,⟨⟨fun x => (p.1.1 x).imp (fun _ => inc),
    fun y => (p.1.2.1 y).imp (fun _ => inc),?_⟩,p.2.1,?_⟩,fun _ y _ xy r => ⟨y,xy,r⟩⟩
  · rintro x z ⟨y,xy,r⟩ k
    apply (p.1.2.2 xy k).trans
    constructor
    · rintro ⟨b,rb,t⟩
      exact ⟨b,rb,fun a => (t a).trans (r a)⟩
    rintro ⟨b,rb,t⟩
    exact ⟨b,rb,fun a => (t a).trans (r a).symm⟩
  rintro _ _ _ _ ⟨_,xy,row⟩ uv
  exact (p.2.2 xy uv).trans (row _)

end

/-! ## ReturnExcOrbit -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e a h m x : X}

/-- Full radial coverage extends to every name of a covered row. -/
theorem ex_cover_axis (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (al : Aligned Q e x) : ∃ P R, sc_pair Q P R ∧ P e x := by
  obtain ⟨a,r,row⟩ := al
  obtain ⟨_,_,m,ea⟩ := axes _ r
  obtain ⟨_,p,h⟩ := ge_saturate m
  exact ⟨_,_,p,h _ _ _ ea row⟩

end

/-! ## ReturnGeoFaithful -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b x y w t : X}
variable {M N : X → X → Prop}

theorem ge_rows (p : sc_pair Q M N) (xa : M x a) (yb : M y b) :
    SameRow Q x y ↔ SameRow Q a b := by
  constructor
  · intro row t
    obtain ⟨w,wt⟩ := p.2.1.2.1 t
    exact (p.2.2 xa wt).symm.trans ((row _).trans (p.2.2 yb wt))
  intro row t
  obtain ⟨w,tw⟩ := p.2.1.1 t
  exact (p.2.2 xa tw).trans ((row _).trans (p.2.2 yb tw).symm)

end

/-! ## ReturnGeoSpread -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f a m x y z w u v t : X}
variable {M N : X → X → Prop}

theorem ge_touch (al : Aligned Q x y) (xt : Q x t) (yt : Q y t) : SameRow Q x y := by
  obtain ⟨z,rz,row⟩ := al
  obtain rfl := rz.resolve_right (fun miss => miss ⟨t,xt,(row t).mpr yt⟩)
  exact row

/-- A fixed row for one component fixes each neighboring row for
    the other component. -/
theorem ge_next (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N)
    (xu : M x u) (r : SameRow Q x u) (yv : N y v) (xy : Q x y) :
    SameRow Q y v :=
  ge_touch (m.2.1.aligned yv) (sym _ _ xy) (sym _ _ ((r v).mpr ((m.2.2 xu yv).mp xy)))

theorem ge_pass (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N)
    (xu : M x u) (r : SameRow Q x u) (yv : M y v)
    (share : ∃ t, Q x t ∧ Q y t) : SameRow Q y v := by
  obtain ⟨t,xt,yt⟩ := share
  obtain ⟨w,tw⟩ := m.2.1.1 t
  exact ge_next sym (sc_swap sym m) tw (ge_next sym m xu r tw xt) yv (sym _ _ yt)

/-- A moving point lies on the direction of every fixed row. -/
theorem ge_spread (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (yv : M y v) :
    SameRow Q y v ∨ ∀ x u, M x u → SameRow Q x u → Radial Q x y := by
  obtain ⟨a,ra,row⟩ := m.1.aligned yv
  rcases ra with eq|miss
  · subst a
    exact .inl row
  right
  intro x u xu r
  right
  intro share
  have same := ge_pass sym m xu r yv share
  obtain ⟨t,_,yt⟩ := share
  exact miss ⟨t,yt,(row t).mpr ((same t).mp yt)⟩

theorem ge_off (sym : ∀ x y, Q x y → Q y x)
    (live : ¬ Origin Q f) (quiet : sx_quiet Q e f) :
    ¬ ∀ y, Aligned Q e y := by
  intro all
  apply live
  intro y fy
  obtain ⟨a,ra,row⟩ := all y
  exact quiet a ra (sym _ _ ((row f).mpr (sym _ _ fy)))

end

/-! ## ReturnPositiveLabMotion -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e a b c d h k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {C H J U V : X → X → Prop}

/-- Paired motions carry positive comparisons forward. No reverse
implication about comparisons is required. -/
def pmv_pair (Q H J : X → X → Prop) :=
  LineMotion Q H ∧ LineMotion Q J ∧
  ∀ {x y u v}, H x u → J y v → Q x y → Q u v

theorem pmv_of (p : sc_pair Q H J) : pmv_pair Q H J :=
  ⟨p.1,p.2.1,fun a b => (p.2.2 a b).mp⟩

theorem pmv_swap (sym : ∀ x y, Q x y → Q y x) (m : pmv_pair Q M N) : pmv_pair Q N M :=
  ⟨m.2.1,m.1,fun a b h => sym _ _ (m.2.2 b a (sym _ _ h))⟩

theorem pmv_join (m : pmv_pair Q M N) (n : pmv_pair Q U V) :
    pmv_pair Q (Chain M U) (Chain N V) := by
  have move {C D : X → X → Prop} (c : LineMotion Q C) (d : LineMotion Q D) :
      LineMotion Q (Chain C D) := by
    refine ⟨?_,?_,fun ⟨_,l,r⟩ k => (c.2.2 l k).trans (d.2.2 r k)⟩
    · intro x
      obtain ⟨y,l⟩ := c.1 x
      obtain ⟨z,r⟩ := d.1 y
      exact ⟨z,y,l,r⟩
    intro z
    obtain ⟨y,r⟩ := d.2.1 z
    obtain ⟨x,l⟩ := c.2.1 y
    exact ⟨x,y,l,r⟩
  exact ⟨move m.1 n.1,move m.2.1 n.2.1,
    fun ⟨_,a,b⟩ ⟨_,c,d⟩ xy => n.2.2 b d (m.2.2 a c xy)⟩

/-- An image can be replaced by any representative of its row. -/
theorem pmv_replace (p : pmv_pair Q U V) (ea : U e a) (r : SameRow Q a b) :
    ∃ H J, pmv_pair Q H J ∧ H e b := by
  let L := fun x z => ∃ y, U x y ∧ SameRow Q y z
  have inc {x y} (xy : U x y) : L x y := ⟨y,xy,fun _ => Iff.rfl⟩
  refine ⟨L,V,⟨⟨fun x => (p.1.1 x).imp (fun _ => inc),
    fun y => (p.1.2.1 y).imp (fun _ => inc),?_⟩,p.2.1,?_⟩,a,ea,r⟩
  · rintro x z ⟨y,xy,s⟩ k
    exact (p.1.2.2 xy k).trans (fc_aligned s)
  rintro x y u v ⟨_,h,s⟩ k xy
  exact (s v).mp (p.2.2 h k xy)

/-- Sharing one positive comparison with a fixed row fixes the
other component at that comparison. -/
theorem pmv_next (sym : ∀ x y, Q x y → Q y x) (m : pmv_pair Q M N)
    (xu : M x u) (r : SameRow Q x u) (yv : N y v) (xy : Q x y) :
    SameRow Q y v :=
  ge_touch (m.2.1.aligned yv) (sym _ _ xy) (sym _ _ ((r v).mpr (m.2.2 xu yv xy)))

theorem pmv_spread (sym : ∀ x y, Q x y → Q y x) (m : pmv_pair Q M N) (yv : M y v) :
    SameRow Q y v ∨ ∀ x u, M x u → SameRow Q x u → Radial Q x y := by
  obtain ⟨a,ra,row⟩ := m.1.aligned yv
  rcases ra with eq|miss
  · subst a
    exact .inl row
  right
  intro x u xu r
  right
  rintro ⟨t,xt,yt⟩
  obtain ⟨w,tw⟩ := m.2.1.1 t
  have same := pmv_next sym (pmv_swap sym m) tw (pmv_next sym m xu r tw xt) yv (sym _ _ yt)
  exact miss ⟨t,yt,(row t).mpr ((same t).mp yt)⟩

end

/-! ## ReturnMidForms -/
section
variable {X : Type} {Q : X → X → Prop}
variable {h m x y z u : X}
variable {M N : X → X → Prop}

theorem mi_read (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (yz : M y z) :
    ProbeHit Q M x y ↔ Q x z := by
  refine ⟨?_,fun h => ⟨z,yz,h⟩⟩
  rintro ⟨u,yu,h⟩
  exact sym _ _ ((sc_row m yu yz x).mp (sym _ _ h))

end

/-! ## ReturnMidAddition -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {a b h i j k m x y z u v t : X}
open NativeIncidencePlane (Same)
variable {M N : X → X → Prop}

theorem mi_origin (m : sc_pair Q M N) : Origin (ProbeHit Q M) x ↔ Origin Q x := by
  constructor
  · intro z y xy
    obtain ⟨u,uy⟩ := m.1.2.1 y
    exact z u ⟨y,uy,xy⟩
  rintro z _ ⟨y,_,xy⟩
  exact z _ xy

theorem mi_ray (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    Radial (ProbeHit Q M) x y ↔ Radial Q x y := by
  apply or_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨z,p,q⟩
    obtain ⟨v,zv⟩ := m.1.1 z
    exact ⟨v,(mi_read sym m zv).mp p,(mi_read sym m zv).mp q⟩
  rintro ⟨v,p,q⟩
  obtain ⟨z,zv⟩ := m.1.2.1 v
  exact ⟨z,⟨v,zv,p⟩,v,zv,q⟩

theorem mi_col (sym : ∀ x y, Q x y → Q y x) (h : SameRow Q t z) (x : X) :
    Q x t ↔ Q x z :=
  ⟨fun a => sym _ _ ((h x).mp (sym _ _ a)),fun a => sym _ _ ((h x).mpr (sym _ _ a))⟩

/-- Changing columns within their directions leaves every parallel
    comparison unchanged. -/
theorem mi_parallel (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    Same (ProbeHit Q M) k x y ↔ Same Q k x y := by
  constructor
  · intro s z rz
    obtain ⟨u,uz⟩ := m.1.2.1 z
    obtain ⟨t,rt,row⟩ := (m.1.2.2 uz k).mpr ⟨_,rz,fun _ => Iff.rfl⟩
    obtain ⟨v,tv⟩ := m.1.1 t
    have row' : SameRow Q v z := by
      intro i
      obtain ⟨j,ji⟩ := m.2.1.2.1 i
      exact (m.2.2 tv ji).symm.trans ((row j).trans (m.2.2 uz ji))
    have q := (mi_read sym m tv).symm.trans
      ((s _ ((mi_ray sym m).mpr rt)).trans (mi_read sym m tv))
    exact (mi_col sym row' x).symm.trans (q.trans (mi_col sym row' y))
  intro s z rz
  obtain ⟨v,zv⟩ := m.1.1 z
  obtain ⟨t,rt,row⟩ := (m.1.2.2 zv k).mp ⟨_,(mi_ray sym m).mp rz,fun _ => Iff.rfl⟩
  have q := (mi_col sym row x).symm.trans ((s _ rt).trans (mi_col sym row y))
  exact (mi_read sym m zv).trans (q.trans (mi_read sym m zv).symm)

theorem mi_sum (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    IntrinsicSum (ProbeHit Q M) x y z ↔ IntrinsicSum Q x y z := by
  apply exists_congr
  intro A
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    exact ⟨h.total,fun v => h.zero ((mi_origin m).mpr v),fun n s t a b =>
      (mi_parallel sym m).mp (h.compatible (fun g => n ((mi_origin m).mp g))
        ((mi_parallel sym m).mpr s) ((mi_parallel sym m).mpr t) a b)⟩
  intro h
  exact ⟨h.total,fun v => h.zero ((mi_origin m).mp v),fun n s t a b =>
    (mi_parallel sym m).mpr (h.compatible (fun g => n ((mi_origin m).mpr g))
      ((mi_parallel sym m).mp s) ((mi_parallel sym m).mp t) a b)⟩

end

/-! ## ReturnMidReindex -/
section
variable {X : Type} {Q : X → X → Prop}
variable {h k l m x y z t : X}
variable {M N : X → X → Prop}
variable {T : X → X → Prop}

theorem mi_rows (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    SameRow (ProbeHit Q M) x y ↔ SameRow Q x y := by
  constructor
  · intro h z
    obtain ⟨t,tz⟩ := m.1.2.1 z
    exact (mi_read sym m tz).symm.trans ((h t).trans (mi_read sym m tz))
  intro h t
  obtain ⟨z,tz⟩ := m.1.1 t
  exact (mi_read sym m tz).trans ((h z).trans (mi_read sym m tz).symm)

theorem mi_align (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    Aligned (ProbeHit Q M) x y ↔ Aligned Q x y :=
  exists_congr fun _ => and_congr (mi_ray sym m) (mi_rows sym m)

theorem mi_line (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    LineMotion (ProbeHit Q M) T ↔ LineMotion Q T := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,fun l k => (mi_align sym m).symm.trans
      ((h.2.2 l k).trans (mi_align sym m))⟩
  intro h
  exact ⟨h.1,h.2.1,fun l k => (mi_align sym m).trans
    ((h.2.2 l k).trans (mi_align sym m).symm)⟩

end

/-! ## ReturnBareProduct -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e a b : X}
variable {H J : X → X → Prop}

/-- Run the chosen action backwards from the unit. -/
def ls_inverse (Q : X → X → Prop) (e a b : X) :=
  ∃ H J, pmv_pair Q H J ∧ H e a ∧ H b e

end

/-! ## ReturnOrbitPin -/
section
variable {X : Type} {Q : X → X → Prop}
variable {f b x y v t : X}
variable {H J : X → X → Prop}

/-- Sharing a transverse direction survives a paired motion. -/
theorem oc_quiet (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J)
    (xy : H x y) (fx : sx_quiet Q f x) : sx_quiet Q f y := by
  intro t rt yt
  obtain ⟨v,vt⟩ := p.2.1.2.1 t
  obtain ⟨b,rb,row⟩ := (p.2.1.2.2 vt f).mpr ⟨_,rt,fun _ => Iff.rfl⟩
  exact fx b rb (sym _ _ ((row x).mpr (sym _ _ ((p.2.2 xy vt).mpr yt))))

end

/-! ## ReturnPolarityBase -/
section
variable {X : Type} {Q : X → X → Prop}
variable {o x y z : X}

/-- The additive opposite is a relation on names. Its value will
    be unique up to equality of incidence rows. -/
def po_neg (Q : X → X → Prop) (o x y : X) := IntrinsicSum Q x y o

/-- Reverse only the second argument by the intrinsic opposite. -/
def po_flip (Q : X → X → Prop) (o x y : X) :=
  ∃ z, po_neg Q o y z ∧ Q x z

/-- The conditions for changing polarity without changing the point
    names or losing the incidence information of a column. -/
def po_map (Q : X → X → Prop) (o : X) :=
  sc_pair Q (po_neg Q o) (po_neg Q o) ∧
    ∀ {x y}, po_neg Q o x y → po_neg Q o y x

end

/-! ## IntrinsicRowsAcross -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b c d h k m x y u v : X}
open NativeIncidencePlane (Same)
variable {Y : Type} {R : Y → Y → Prop} {D : X → Y → Prop}
variable {M N : X → X → Prop}
variable {a b c d : Y}

/-- A motion on names descends by using all representatives at each end. -/
def ir_push (D : X → Y → Prop) (M : X → X → Prop) (a b : Y) :=
  ∃ x y, D x a ∧ D y b ∧ M x y

theorem ir_total (g : Bridge Q R D) (m : ∀ x, ∃ y, M x y) (a : Y) :
    ∃ b, ir_push D M a b := by
  obtain ⟨x,xa⟩ := g.right a
  obtain ⟨y,xy⟩ := m x
  obtain ⟨b,yb⟩ := g.left y
  exact ⟨b,x,y,xa,yb,xy⟩

theorem ir_onto (g : Bridge Q R D) (m : ∀ y, ∃ x, M x y) (b : Y) :
    ∃ a, ir_push D M a b := by
  obtain ⟨y,yb⟩ := g.right b
  obtain ⟨x,xy⟩ := m y
  obtain ⟨a,xa⟩ := g.left x
  exact ⟨a,x,y,xa,yb,xy⟩

theorem ir_push_sym (g : Bridge Q R D) (sy : ∀ x y, Q x y → Q y x) :
    ∀ a b, R a b → R b a := by
  intro a b h
  obtain ⟨x,xa⟩ := g.right a
  obtain ⟨y,yb⟩ := g.right b
  exact (g.edge yb xa).mp (sy x y ((g.edge xa yb).mpr h))

theorem ir_same (g : Bridge Q R D) (kc : D k c) (xa : D x a) (yb : D y b) :
    Same Q k x y ↔ Same R c a b :=
  ⟨g.same kc xa yb,g.flip.same kc xa yb⟩

theorem ir_push_row (g : Bridge Q R D) (xa : D x a) (yb : D y b) :
    SameRow Q x y ↔ SameRow R a b := by
  constructor
  · intro row c
    obtain ⟨k,kc⟩ := g.right c
    exact (g.edge xa kc).symm.trans ((row k).trans (g.edge yb kc))
  intro row k
  obtain ⟨c,kc⟩ := g.left k
  exact (g.edge xa kc).trans ((row c).trans (g.edge yb kc).symm)

theorem ir_aligned (g : Bridge Q R D) (xa : D x a) (yb : D y b) :
    Aligned Q x y ↔ Aligned R a b := by
  constructor
  · rintro ⟨k,r,row⟩
    obtain ⟨c,kc,_,r'⟩ := g.ray xa r
    exact ⟨c,r',(ir_push_row g kc yb).mp row⟩
  rintro ⟨c,r,row⟩
  obtain ⟨k,kc,_,r'⟩ := g.flip.ray xa r
  exact ⟨k,r',(ir_push_row g kc yb).mpr row⟩

theorem ir_line (g : Bridge Q R D) (m : LineMotion Q M) : LineMotion R (ir_push D M) := by
  refine ⟨ir_total g m.1,ir_onto g m.2.1,?_⟩
  rintro a b ⟨x,y,xa,yb,p⟩ c
  obtain ⟨k,kc⟩ := g.right c
  exact (ir_aligned g kc xa).symm.trans ((m.2.2 p k).trans (ir_aligned g kc yb))

theorem ir_pair (g : Bridge Q R D) (m : sc_pair Q M N) :
    sc_pair R (ir_push D M) (ir_push D N) := by
  refine ⟨ir_line g m.1,ir_line g m.2.1,?_⟩
  rintro a b c d ⟨x,u,xa,uc,p⟩ ⟨y,v,yb,vd,q⟩
  exact (g.edge xa yb).symm.trans ((m.2.2 p q).trans (g.edge uc vd))

end

/-! ## SymmetryCoreProducts -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b h k l m x : X}
variable {M N : X → X → Prop}

theorem sc_double (m : sc_pair Q M N) : sc_pair Q (Chain M M) (Chain N N) := by
  have join {T} (h : LineMotion Q T) : LineMotion Q (Chain T T) := by
    refine ⟨?_,?_,fun ⟨_,r,s⟩ k => (h.2.2 r k).trans (h.2.2 s k)⟩
    · intro x
      obtain ⟨a,r⟩ := h.1 x
      obtain ⟨b,s⟩ := h.1 a
      exact ⟨_,a,r,s⟩
    intro x
    obtain ⟨a,r⟩ := h.2.1 x
    obtain ⟨b,s⟩ := h.2.1 a
    exact ⟨_,a,s,r⟩
  exact ⟨join m.1,join m.2.1,fun ⟨_,l,r⟩ ⟨_,a,b⟩ => (m.2.2 l a).trans (m.2.2 r b)⟩

end

/-! ## SymmetryCoreRun -/
section
variable {X : Type} {Q : X → X → Prop}
variable {a b c d k l m x y z : X}
variable {D : X → X → Prop}
variable {M N : X → X → Prop}

theorem sc_join {U V : (X → X → Prop)} (m : sc_pair Q M N) (n : sc_pair Q U V) :
    sc_pair Q (Chain M U) (Chain N V) := by
  have move {C D : (X → X → Prop)} (c : LineMotion Q C) (d : LineMotion Q D) :
      LineMotion Q (Chain C D) := by
    refine ⟨?_,?_,fun ⟨_,l,r⟩ k => (c.2.2 l k).trans (d.2.2 r k)⟩
    · intro x
      obtain ⟨y,l⟩ := c.1 x
      obtain ⟨z,r⟩ := d.1 y
      exact ⟨z,y,l,r⟩
    intro z
    obtain ⟨y,r⟩ := d.2.1 z
    obtain ⟨x,l⟩ := c.2.1 y
    exact ⟨x,y,l,r⟩
  exact ⟨move m.1 n.1,move m.2.1 n.2.1,
    fun ⟨_,l,r⟩ ⟨_,a,b⟩ => (m.2.2 l a).trans (n.2.2 r b)⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeTotalTransfer -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Generation
variable {X : Type} {Q : X → X → Prop}
variable {x y : X}

theorem total_aligned_flip (h : Aligned Q x y) : Aligned Q y x := by
  obtain ⟨_,r,row⟩ := h
  rcases r with rfl|n
  · exact ⟨_,.inl rfl,fun t => (row t).symm⟩
  exact ⟨_,.inr (fun ⟨t,l,k⟩ => n ⟨t,k,(row t).mpr l⟩),fun _ => Iff.rfl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Generation

/-! ## ReturnLocalWeak -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e a b d h k m x y w u v t : X}
variable {D : X → X → Prop}
variable {H J P T U : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- A contact at the reference is enough for any point meeting an
occupied probe on its axis to admit a turn. -/
theorem lc_touch (sym : ∀ x y, Q x y → Q y x)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a)
    (p : sc_pair Q P T) (et : P e t) (yt : Q y t) :
    ∃ b D, Bridge Q Q D ∧ D y b ∧ Aligned Q e b := by
  obtain ⟨x,xy⟩ := p.2.1.2.1 y
  have xe := sym _ _ ((p.2.2 et xy).mpr (sym _ _ yt))
  obtain ⟨a,D,d,xa,_,_,m,ea⟩ := loc x xe
  obtain ⟨b,yb⟩ := d.left y
  have ab := (ir_aligned d xa yb).mp (p.2.1.aligned xy)
  exact ⟨b,D,d,yb,total_aligned_flip ((m.1.2.2 ea b).mpr (total_aligned_flip ab))⟩

/-- Under full coverage a failure to turn y would exclude every
shared neighbour with e. That makes y itself radial, a contradiction. -/
theorem lc_weak (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (y : X) : ¬¬ ∃ b D, Bridge Q Q D ∧ D y b ∧ Aligned Q e b := by
  have src (x : X) (xe : Q x e) :
      ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨a,D,d,xa,ea⟩ := loc _ xe
    exact ⟨a,D,d,xa,ex_cover_axis axes ea⟩
  intro no
  apply no
  have r : Radial Q e y := by
    right
    rintro ⟨x,ex,yx⟩
    obtain ⟨a,D,d,xa,_,_,m,ea⟩ := src x (sym _ _ ex)
    obtain ⟨w,yw⟩ := d.left y
    obtain ⟨b,U,u,wb,eb⟩ := lc_touch sym src m ea ((d.edge yw xa).mp yx)
    exact no ⟨_,_,rr_compose d u,⟨w,yw,wb⟩,eb⟩
  exact ⟨y,Eq,⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,
    rfl,y,r,fun _ => Iff.rfl⟩

/-- Moving just one point onto the axis suffices to move along
that point's line by a paired symmetry. -/
theorem lc_orbit
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (al : Aligned Q x y) : ∃ P R, sc_pair Q P R ∧ P x y := by
  obtain ⟨a,_,d,xa,ea⟩ := turn
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨_,_,m,u⟩ := ex_cover_axis axes ea
  have ab := four_aligned d xa yb al
  have eb := total_aligned_flip ((m.1.2.2 u b).mpr (total_aligned_flip ab))
  obtain ⟨_,_,n,v⟩ := ex_cover_axis axes eb
  exact ⟨_,_,ir_pair d.flip (sc_join (rb_shift_back m) n),a,b,xa,yb,e,u,v⟩

theorem lc_reverse (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (h : sx_quiet Q x y) : sx_quiet Q y x := by
  intro t rt xt
  apply turn y
  intro v
  obtain ⟨_,_,m,yt⟩ := lc_orbit axes v
    (show Aligned Q y t from ⟨t,rt,fun _ => Iff.rfl⟩)
  obtain ⟨b,bx⟩ := m.2.1.2.1 x
  obtain ⟨a,ra,row⟩ := total_aligned_flip (m.2.1.aligned bx)
  exact h a ra (sym _ _ ((row y).mpr (((sc_swap sym m).2.2 bx yt).mpr xt)))

theorem lc_along (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (xy : Aligned Q x y) (kx : sx_quiet Q k x) : sx_quiet Q k y := by
  intro t r yt
  apply turn x
  intro u
  obtain ⟨_,_,p,v⟩ := lc_orbit axes u xy
  obtain ⟨b,rb,xb⟩ := (rb_contact_move (e:=k) sym p v).mpr ⟨t,r,yt⟩
  exact kx b rb xb

end

/-! ## ReturnParallelLabShift -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h k m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H P T : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

/-- The displacement carries coincident readings forward only. -/
def pmx_map (Q M : X → X → Prop) :=
  (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧
    ∀ {k x y u v}, ¬ Origin Q k → M x u → M y v →
      Same Q k x y → Same Q k u v

def pmx_step (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  pmx_map Q M ∧ M o e ∧
    ∀ x y, M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t

theorem pmx_of (m : Generation.Parallel Q M) : pmx_map Q M :=
  ⟨m.total,m.onto,fun nk u v => (m.compare nk u v).mp⟩

theorem pmx_join (p : pmx_map Q H) (m : pmx_map Q M) : pmx_map Q (Chain H M) := by
  refine ⟨?_,?_,fun nk ⟨_,a,b⟩ ⟨_,c,d⟩ h => m.2.2 nk b d (p.2.2 nk a c h)⟩
  · intro x
    obtain ⟨y,xy⟩ := p.1 x
    obtain ⟨z,yz⟩ := m.1 y
    exact ⟨z,y,xy,yz⟩
  intro z
  obtain ⟨y,yz⟩ := m.2.1 z
  obtain ⟨x,xy⟩ := p.2.1 y
  exact ⟨x,y,xy,yz⟩

theorem pmx_row (sym : ∀ x y, Q x y → Q y x) (m : pmx_map Q T)
    (ab : T x y) (cd : T z w) (h : SameRow Q x z) : SameRow Q y w := by
  intro k
  have test (nk : ¬ Origin Q k) : Q y k ↔ Q w k :=
    m.2.2 nk ab cd (fun t _ => h t) k (.inl rfl)
  exact ⟨fun g => (test (fun b => b y (sym _ _ g))).mp g,
    fun g => (test (fun b => b w (sym _ _ g))).mpr g⟩

theorem pmx_live (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M) : ¬ Origin Q e := by
  intro zero
  rcases step.2.2 _ _ step.2.1 with h|⟨t,_,h⟩
  · exact zero o (sym _ _ h)
  exact zero t h

theorem pmx_contact (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (quiet : sx_quiet Q e f) :
    (∃ b, Q b e) ∧ ∀ x y, M x y → (Q x e ↔ sx_quiet Q e y) := by
  obtain ⟨m,_,alt⟩ := step
  obtain ⟨b,bf⟩ := m.2.1 f
  have be := (alt _ _ bf).resolve_right fun ⟨_,rt,ft⟩ => quiet _ rt ft
  have ne : ¬ Origin Q e := fun z => z _ (sym _ _ be)
  refine ⟨⟨b,be⟩,?_⟩
  intro x y xy
  exact ⟨fun xe t rt yt => quiet t rt
    (((m.2.2 ne xy bf) (rb_shift_meet sym xe be) t rt).mp yt),
    fun off => (alt _ _ xy).resolve_right fun ⟨_,rt,yt⟩ => off _ rt yt⟩

theorem pmx_decide (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (quiet : sx_quiet Q e f) (y : X) :
    (∃ t, Radial Q e t ∧ Q y t) ∨ sx_quiet Q e y := by
  obtain ⟨x,xy⟩ := step.1.2.1 y
  exact (step.2.2 _ _ xy).elim (fun xe => .inr (((pmx_contact sym step quiet).2 _ _ xy).mp xe)) Or.inl

theorem pmx_intersect (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (quiet : sx_quiet Q e f) (nk : ¬ Origin Q k)
    (ind : ∀ t, Radial Q k t → ¬ Radial Q e t)
    (line : ∀ t, Radial Q k t → ∀ w, Radial Q k w → Aligned Q t w)
    (ze : Q z e) (kz : sx_quiet Q k z)
    (dis : ∀ y, sx_quiet Q e y → sx_quiet Q k y → False) : False := by
  obtain ⟨a,az⟩ := step.1.2.1 z
  have no (x : X) (xe : Q x e) (same : Same Q k x a) : False := by
    obtain ⟨y,xy⟩ := step.1.1 x
    apply dis y (((pmx_contact sym step quiet).2 _ _ xy).mp xe)
    exact fun t rt h => kz t rt (((step.1.2.2 nk xy az) same t rt).mp h)
  have off : sx_quiet Q k a := by
    intro t rt at'
    apply ind t rt
    right
    rintro ⟨x,ex,tx⟩
    apply no x (sym _ _ ex)
    intro w rw
    obtain ⟨u,ru,row⟩ := line t rt w rw
    have useRow (p : X) : Q p u ↔ Q p w :=
      ⟨fun v => sym _ _ ((row p).mp (sym _ _ v)),fun v => sym _ _ ((row p).mpr (sym _ _ v))⟩
    exact (useRow x).symm.trans ((rb_shift_meet sym (sym _ _ tx) at' _ ru).trans (useRow a))
  exact no z ze fun t rt =>
    ⟨fun h => (kz t rt h).elim,fun h => (off t rt h).elim⟩

theorem pmx_common (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (turn : ∀ x, ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (quiet : sx_quiet Q e f)
    (off : ¬ Aligned Q e k) (ze : Q z e) (kz : sx_quiet Q k z)
    (dis : ∀ y, sx_quiet Q e y → sx_quiet Q k y → False) : False := by
  apply turn k
  intro h
  have nk : ¬ Origin Q k := by
    obtain ⟨_,_,d,ka,ea⟩ := h
    obtain ⟨_,_,m,u⟩ := ex_cover_axis axes ea
    exact fun t => pmx_live sym step ((sc_origin m u).mpr ((d.origin ka).mp t))
  refine pmx_intersect sym step quiet nk ?_ ?_ ze kz dis
  · intro t kt et
    obtain ⟨_,_,p,v⟩ := axes _ et
    exact off (total_aligned_flip ((p.1.2.2 v k).mpr ⟨t,kt,fun _ => Iff.rfl⟩))
  intro t kt w kw
  obtain ⟨_,_,p,v⟩ := lc_orbit axes h (show Aligned Q k t from ⟨t,kt,fun _ => Iff.rfl⟩)
  exact total_aligned_flip ((p.1.2.2 v w).mp
    (total_aligned_flip ⟨w,kw,fun _ => Iff.rfl⟩))

end

/-! ## ReturnParallelLabEmpty -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a d h x y z w v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop}

theorem pmx_fixed (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f)
    (joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a) : ¬¬ rb_still Q e := by
  have turn := lc_weak sym axes loc
  have back := lc_reverse sym axes turn q
  have pt : ¬¬ ∃ y, sx_quiet Q e y ∧ sx_quiet Q f y := by
    intro bad
    obtain ⟨a,r,ea⟩ := (pmx_decide sym step q e).resolve_right (fun s => bad ⟨e,s,back⟩)
    have off : ¬ Aligned Q e f := fun al =>
      lc_along sym axes turn (total_aligned_flip al) q a r ea
    have fa := lc_along sym axes turn (show Aligned Q e a from ⟨a,r,fun _ => Iff.rfl⟩) back
    exact pmx_common sym step turn axes q off (sym _ _ ea) fa
      (fun y ey fy => bad ⟨y,ey,fy⟩)
  intro bad
  apply pt
  rintro ⟨y,ey,fy⟩
  have fixed : rb_still Q y := fun _ _ p _ yz =>
    joint _ _ ey fy (oc_quiet sym p yz ey) (oc_quiet sym p yz fy)
  have lift (a : X) (D : X → X → Prop) (d : Bridge Q Q D) (ya : D y a)
      (ea : Aligned Q e a) : rb_still Q e := by
    have fixedA : rb_still Q a := by
      intro H J p z az
      obtain ⟨w,wz⟩ := d.right z
      exact (ir_push_row d ya wz).mp
        (fixed _ _ (ir_pair d.flip p) w ⟨a,z,ya,wz,az⟩)
    obtain ⟨_,_,p,v⟩ := ex_cover_axis axes ea
    intro H J h z ez t
    exact (fixedA _ _ (rb_shift_back p) _ v t).symm.trans
      (fixedA _ _ (sc_join (rb_shift_back p) h) _ ⟨e,v,ez⟩ t)
  apply turn y
  rintro ⟨a,D,d,ya,ea⟩
  exact bad (lift a D d ya ea)

end

/-! ## ReturnParallelLabReflect -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {a b c d h k m x y z u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}

theorem pmx_push (g : Bridge Q Q D) (m : pmx_map Q M) :
    pmx_map Q (ir_push D M) := by
  refine ⟨ir_total g m.1,ir_onto g m.2.1,?_⟩
  rintro t a b c d nt ⟨x,u,xa,uc,p⟩ ⟨y,v,yb,vd,q⟩ h
  obtain ⟨k,kt⟩ := g.right t
  have nk : ¬ Origin Q k := fun z => nt ((g.origin kt).mp z)
  exact (ir_same g kt uc vd).mp (m.2.2 nk p q ((ir_same g kt xa yb).mpr h))

end

/-! ## ReturnRowBase -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a i j x y u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P T V : X → X → Prop}

/-- Use row agreement for the exceptional point and row distinction
    for the two readings of the fixed motion. -/
def rw_grid (Q : X → X → Prop) (e o : X) (D P : X → X → Prop) :=
  (∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j) ∧
  ∀ a, Aligned Q e a → SameRow Q a o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧
      (Q a e → Chain H H a e) ∧ op_path P (Chain H H) (Chain J J) e a

def rw_step (Q : X → X → Prop) (e f : X) (M : X → X → Prop) :=
  ∀ x u, M x u →
    (∃ t, Radial Q e t ∧ Q u t) ∨ Q x e ∧
      (Aligned Q e x ∨
        ∃ t a V, Radial Q f t ∧ Q u t ∧ Bridge Q Q V ∧ V x a ∧ Aligned Q e a)

def rw_marked (Q : X → X → Prop) (e o f : X) (M D P : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rw_step Q e f M ∧ rw_grid Q e o D P

def rw_at (Q : X → X → Prop) (e : X) :=
  ∃ o f M D P, rw_marked Q e o f M D P

theorem rw_align (r : Radial Q e a) : Aligned Q e a := ⟨a,r,fun _ => Iff.rfl⟩

end

/-! ## ReturnRowAcross -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P T V : X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E O : Y}
variable {p q r s a' x' y' u' f' : Y}

theorem rw_pair (d : Bridge Q R F) (m : pmv_pair Q H J) :
    pmv_pair R (ir_push F H) (ir_push F J) := by
  refine ⟨ir_line d m.1,ir_line d m.2.1,?_⟩
  rintro a b c w ⟨x,u,dx,du,xu⟩ ⟨y,v,dy,dv,yv⟩
  exact fun hit => (d.edge du dv).mp (m.2.2 xu yv ((d.edge dx dy).mpr hit))

theorem rw_bridge (d : Bridge Q R F) (b : Bridge Q Q D) :
    Bridge R R (ir_push F D) := by
  refine ⟨ir_total d b.left,ir_onto d b.right,?_⟩
  rintro a c u v ⟨x,y,dx,dy,xy⟩ ⟨w,z,dw,dz,wz⟩
  exact (d.edge dx dw).symm.trans ((b.edge xy wz).trans (d.edge dy dz))

theorem rw_shift (d : Bridge Q R F) (m : pmx_map Q M) : pmx_map R (ir_push F M) := by
  refine ⟨ir_total d m.1,ir_onto d m.2.1,?_⟩
  rintro k a b u v nk ⟨x,i,dx,di,xi⟩ ⟨y,j,dy,dj,yj⟩ h
  obtain ⟨t,dt⟩ := d.right k
  exact (ir_same d dt di dj).mp (m.2.2 (fun z => nk ((d.origin dt).mp z))
    xi yj ((ir_same d dt dx dy).mpr h))

theorem rw_displace (d : Bridge Q R F) (de : F e E) (df : F f f') (s : rw_step Q e f M) :
    rw_step R E f' (ir_push F M) := by
  rintro x' u' ⟨x,u,dx,du,xu⟩
  rcases s x u xu with ⟨t,r,ut⟩|⟨xe,rx|⟨t,a,V,r,ut,v,xa,ra⟩⟩
  · obtain ⟨t',dt,_,rt⟩ := d.ray de r
    exact .inl ⟨_,rt,(d.edge du dt).mp ut⟩
  · exact .inr ⟨(d.edge dx de).mp xe,.inl ((ir_aligned d de dx).mp rx)⟩
  obtain ⟨t',dt,_,rt⟩ := d.ray df r
  obtain ⟨a',da⟩ := d.left a
  exact .inr ⟨(d.edge dx de).mp xe,.inr
    ⟨_,_,_,rt,(d.edge du dt).mp ut,rw_bridge d v,⟨_,_,dx,da,xa⟩,(ir_aligned d de da).mp ra⟩⟩

theorem rw_twice (d : Bridge Q R F) (dx : F x x') (dy : F y y') (xy : Chain H H x y) :
    Chain (ir_push F H) (ir_push F H) x' y' := by
  obtain ⟨w,xw,wy⟩ := xy
  obtain ⟨w',dw⟩ := d.left w
  exact ⟨w',⟨x,w,dx,dw,xw⟩,⟨w,y,dw,dy,wy⟩⟩

theorem rw_cycle (d : Bridge Q R F) (de : F e E) (da : F a a')
    (path : op_path P (Chain H H) (Chain J J) e a) :
    op_path (ir_push F P) (Chain (ir_push F H) (ir_push F H))
      (Chain (ir_push F J) (ir_push F J)) E a' := by
  obtain ⟨b,c,k,z,be,bc,cz,ka,kz⟩ := path
  obtain ⟨_,db⟩ := d.left b
  obtain ⟨_,dc⟩ := d.left c
  obtain ⟨_,dk⟩ := d.left k
  obtain ⟨_,dz⟩ := d.left z
  exact ⟨_,_,_,_,rw_twice d db de be,⟨b,c,db,dc,bc⟩,rw_twice d dc dz cz,
    rw_twice d dk da ka,⟨k,z,dk,dz,kz⟩⟩

theorem rw_compare (d : Bridge Q R F) (de : F e E) (do' : F o O)
    (g : rw_grid Q e o D P) : rw_grid R E O (ir_push F D) (ir_push F P) := by
  obtain ⟨⟨T,i,j,t,ei,je,ne⟩,grid⟩ := g
  obtain ⟨_,di⟩ := d.left i
  obtain ⟨_,dj⟩ := d.left j
  refine ⟨⟨_,_,_,rw_pair d t,⟨e,i,de,di,ei⟩,⟨j,e,dj,de,je⟩,
    fun row => ne ((ir_push_row d di dj).mpr row)⟩,?_⟩
  intro a' ra
  obtain ⟨a,da⟩ := d.right a'
  rcases grid a ((ir_aligned d de da).mpr ra) with row|⟨H,J,k,u,v,p,ek,ka,eu,kv,uv,cy,path⟩
  · exact .inl ((ir_push_row d da do').mp row)
  obtain ⟨_,dk⟩ := d.left k
  obtain ⟨_,du⟩ := d.left u
  obtain ⟨_,dv⟩ := d.left v
  exact .inr ⟨_,_,_,_,_,rw_pair d p,⟨_,_,de,dk,ek⟩,⟨_,_,dk,da,ka⟩,⟨_,_,de,du,eu⟩,
    ⟨_,_,dk,dv,kv⟩,⟨_,_,du,dv,uv⟩,fun ae => rw_twice d da de (cy ((d.edge da de).mpr ae)),
    rw_cycle d de da path⟩

/-- Arbitrary correspondence, including many names on either side.
    All six marked witnesses, including the shared phase, move together. -/
theorem rw_across (d : Bridge Q R F) (de : F e E) (do' : F o O) (df : F f f')
    (w : rw_marked Q e o f M D P) :
    rw_marked R E O f' (ir_push F M) (ir_push F D) (ir_push F P) := by
  obtain ⟨sym,m,oe,q,b,fe,s,g⟩ := w
  exact ⟨ir_push_sym d sym,rw_shift d m,⟨_,_,do',de,oe⟩,ir_quiet d de df q,
    rw_bridge d b,⟨_,_,df,de,fe⟩,rw_displace d de df s,rw_compare d de do' g⟩

theorem rw_transfer (d : Bridge Q R F) (de : F e E) (w : rw_at Q e) : rw_at R E := by
  obtain ⟨o,f,M,D,P,h⟩ := w
  obtain ⟨_,dz⟩ := d.left o
  obtain ⟨_,df⟩ := d.left f
  exact ⟨_,_,_,_,_,rw_across d de dz df h⟩

end

/-! ## ReturnRowLiteral -/
section
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P T V : X → X → Prop}

theorem rw_line :
    (SameRow Q k x ∨ ¬ ∃ z, Q k z ∧ Q x z) ↔ Aligned Q k x := by
  constructor
  · rintro (row|off)
    · exact ⟨k,.inl rfl,row⟩
    exact rw_align (.inr off)
  rintro ⟨a,r|off,row⟩
  · subst a
    exact .inl row
  exact .inr (fun ⟨z,kz,xz⟩ => off ⟨z,kz,(row z).mpr xz⟩)

theorem rw_column (sym : ∀ x y, Q x y → Q y x) (h : SameRow Q a b) :
    Q x a ↔ Q x b :=
  ⟨fun k => sym _ _ ((h _).mp (sym _ _ k)),fun k => sym _ _ ((h _).mpr (sym _ _ k))⟩

theorem rw_same (sym : ∀ x y, Q x y → Q y x) :
    (∀ w, (SameRow Q k w ∨ ¬ ∃ z, Q k z ∧ Q w z) → (Q x w ↔ Q y w)) ↔ Same Q k x y := by
  refine ⟨fun h w r => h w (rw_line.mpr (rw_align r)),?_⟩
  intro h w r
  obtain ⟨a,ra,row⟩ := rw_line.mp r
  exact (rw_column sym row).symm.trans ((h a ra).trans (rw_column sym row))

theorem rw_pair_literal :
    ((∀ x, ∃ y, H x y) ∧ (∀ y, ∃ x, H x y) ∧ ∀ {x y}, H x y → ∀ k,
      (SameRow Q k x ∨ ¬ ∃ z, Q k z ∧ Q x z) ↔
      (SameRow Q k y ∨ ¬ ∃ z, Q k z ∧ Q y z)) ↔ LineMotion Q H :=
  and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h _ _ m k => rw_line.symm.trans ((h m k).trans rw_line),
     fun h _ _ m k => rw_line.trans ((h m k).trans rw_line.symm)⟩)

theorem rw_hit (sym : ∀ x y, Q x y → Q y x)
    (a : SameRow Q k t ∨ ¬ ∃ z, Q k z ∧ Q t z) (ut : Q u t) :
    ∃ t, Radial Q k t ∧ Q u t := by
  obtain ⟨w,r,row⟩ := rw_line.mp a
  exact ⟨w,r,(rw_column sym row).mpr ut⟩

theorem rw_literal : Concise.ContactInput.rows Q ↔ ∃ e, rw_at Q e := by
  constructor
  · rintro ⟨e,o,f,M,D,P,sym,⟨ml,mr,shift⟩,oe,q,⟨dl,dr,turn⟩,fe,split,
      ⟨T,i,j,⟨p,t,pair⟩,ei,je,ne⟩,grid⟩
    refine ⟨e,o,f,M,D,P,sym,⟨ml,mr,?_⟩,oe,fun x r => q x (rw_line.mpr (rw_align r)),
      ⟨dl,dr,turn⟩,fe,?_,⟨T,i,j,⟨rw_pair_literal.mp p,rw_pair_literal.mp t,pair⟩,ei,je,ne⟩,?_⟩
    · exact fun nk xu yv s => (rw_same sym).mp (shift nk xu yv ((rw_same sym).mpr s))
    · intro x u xu
      rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,⟨l,n,b⟩,xa,ra⟩⟩
      · exact .inl (rw_hit sym r ut)
      · exact .inr ⟨xe,.inl (rw_line.mp r)⟩
      obtain ⟨w,rw,uw⟩ := rw_hit sym r ut
      exact .inr ⟨xe,.inr ⟨_,_,V,rw,uw,⟨l,n,b⟩,xa,rw_line.mp ra⟩⟩
    intro a r
    rcases grid _ (rw_line.mpr r) with row|⟨H,J,z,u,v,⟨h,j,b⟩,rest⟩
    · exact .inl row
    exact .inr ⟨H,J,z,u,v,⟨rw_pair_literal.mp h,rw_pair_literal.mp j,b⟩,rest⟩
  rintro ⟨e,o,f,M,D,P,sym,⟨ml,mr,shift⟩,oe,q,d,fe,split,
    ⟨T,i,j,⟨p,t,pair⟩,ei,je,ne⟩,grid⟩
  refine ⟨e,o,f,M,D,P,sym,⟨ml,mr,?_⟩,oe,?_,⟨d.left,d.right,fun a b => d.edge a b⟩,
    fe,?_,⟨T,i,j,⟨rw_pair_literal.mpr p,rw_pair_literal.mpr t,pair⟩,ei,je,ne⟩,?_⟩
  · exact fun nk xu yv s => (rw_same sym).mpr (shift nk xu yv ((rw_same sym).mp s))
  · intro w r fw
    obtain ⟨_,s,h⟩ := rw_hit sym r fw
    exact q _ s h
  · intro x u xu
    rcases split _ _ xu with ⟨t,r,ut⟩|⟨xe,r|⟨t,a,V,r,ut,b,xa,ra⟩⟩
    · exact .inl ⟨t,rw_line.mpr (rw_align r),ut⟩
    · exact .inr ⟨xe,.inl (rw_line.mpr r)⟩
    exact .inr ⟨xe,.inr ⟨t,a,V,rw_line.mpr (rw_align r),ut,
      ⟨b.left,b.right,fun u v => b.edge u v⟩,xa,rw_line.mpr ra⟩⟩
  intro a r
  rcases grid _ (rw_line.mp r) with row|⟨H,J,z,u,v,⟨h,j,b⟩,rest⟩
  · exact .inl row
  exact .inr ⟨H,J,z,u,v,⟨rw_pair_literal.mpr h,rw_pair_literal.mpr j,b⟩,rest⟩

end

/-! ## ReturnRowReflect -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {H J P : X → X → Prop}

/-- A paired motion fixing the reference row fixes every row of
its first component. A possible exceptional row is handled by
alignment alone, without assuming a reverse motion. -/
theorem rw_motion_fixed (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y)
    (m : pmv_pair Q M N) (ee : M e e) (xz : M x z) : SameRow Q x z := by
  rcases pmv_spread sym m xz with row|sep
  · exact row
  have ex : Aligned Q e x := ⟨_,sep e e ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  have only (a : X) (same : ∀ y, Aligned Q y x ↔ Aligned Q y a) : SameRow Q o a := by
    apply (axes ((same _).mp ex)).resolve_right
    rintro ⟨_,_,p,ea⟩
    apply outside
    intro y
    obtain ⟨v,yv⟩ := m.1.1 y
    rcases pmv_spread sym m yv with fixed|off
    · have yx : Aligned Q y x := ⟨_,sep _ _ yv fixed,fun _ => Iff.rfl⟩
      exact total_aligned_flip ((p.1.2.2 ea y).mpr ((same _).mp yx))
    exact ⟨_,off _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  exact fun t => (only x (fun _ => Iff.rfl) t).symm.trans (only z (m.1.2.2 xz) t)

/-- Once the first component is fixed, every occupied row of
the second is fixed. An empty row lies on all directions, so both
its representatives must belong to the one exceptional row. -/
theorem rw_motion_other (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y)
    (m : pmv_pair Q M N) (ee : M e e) (yv : N y v) : SameRow Q y v := by
  obtain ⟨a,r,row⟩ := m.2.1.aligned yv
  rcases r with eq|miss
  · subst a
    exact row
  have empty : Origin Q y := by
    intro x yx
    obtain ⟨u,xu⟩ := m.1.1 x
    have fixed := rw_motion_fixed sym axes outside m ee xu
    have same := pmv_next sym m xu fixed yv (sym _ _ yx)
    exact miss ⟨x,yx,(row x).mpr ((same x).mp yx)⟩
  have every (k : X) : Aligned Q k y :=
    ⟨y,.inr (fun ⟨t,_,yt⟩ => empty t yt),fun _ => Iff.rfl⟩
  have only (b : X) (all : ∀ k, Aligned Q k b) : SameRow Q o b := by
    apply (axes (all e)).resolve_right
    rintro ⟨_,_,p,eb⟩
    exact outside (fun k => total_aligned_flip ((p.1.2.2 eb k).mpr (all k)))
  exact fun t => (only y every t).symm.trans
    (only v (fun k => (m.2.1.2.2 yv k).mp (every k)) t)

/-- A preimage of the reference has a forward return from the
reference. If neither that preimage nor its predecessor is
reached directly, both have the exceptional row. Their images
then have the same row too, by the positive comparison law. -/
theorem rw_motion_return (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y) (m : pmv_pair Q M N) (ae : M a e) :
    ∃ H J, pmv_pair Q H J ∧ H e a := by
  have ea := total_aligned_flip (m.1.aligned ae)
  rcases axes ea with oa|direct
  · obtain ⟨z,za⟩ := m.1.2.1 a
    rcases axes ((m.1.2.2 za e).mpr ea) with oz|⟨_,_,p,ez⟩
    · obtain ⟨b,r,row⟩ := ea
      rcases r with eq|miss
      · subst b
        exact pmv_replace (pmv_of (sc_refl Q)) (rfl : e=e) row
      have empty : Origin Q a := by
        intro t at'
        obtain ⟨w,tw⟩ := m.2.1.1 t
        have zt := (oz t).mp ((oa t).mpr at')
        exact miss ⟨w,m.2.2 ae tw at',(row w).mpr (m.2.2 za tw zt)⟩
      exact False.elim (outside fun k => total_aligned_flip ((m.1.2.2 ae k).mp
        ⟨a,.inr (fun ⟨t,_,h⟩ => empty t h),fun _ => Iff.rfl⟩))
    exact ⟨_,_,pmv_join p m,z,ez,za⟩
  exact direct

/-- Reflection is forced by forward reach along a single axis,
up to at most one exceptional row, and another direction.
No origin, row uniqueness, chart, products or step are used. -/
theorem rw_motion_reflect (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (outside : ¬ ∀ y, Aligned Q e y) (m : pmv_pair Q M N) : sc_pair Q M N := by
  obtain ⟨a,ae⟩ := m.1.2.1 e
  obtain ⟨H,J,p,ea⟩ := rw_motion_return axes outside m ae
  have both := pmv_join p m
  have ee : Chain H M e e := ⟨a,ea,ae⟩
  refine ⟨m.1,m.2.1,?_⟩
  intro x y u v xu yv
  refine ⟨m.2.2 xu yv,?_⟩
  intro uv
  obtain ⟨i,ix⟩ := p.1.2.1 x
  obtain ⟨j,jy⟩ := p.2.1.2.1 y
  have ri := rw_motion_fixed sym axes outside both ee (show Chain H M i u from ⟨x,ix,xu⟩)
  have rj := rw_motion_other sym axes outside both ee (show Chain J N j v from ⟨y,jy,yv⟩)
  exact p.2.2 ix jy (sym _ _ ((rj i).mpr (sym _ _ ((ri v).mpr uv))))

theorem rw_axes (g : rw_grid Q e o D P) {a : X} (al : Aligned Q e a) :
    SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  rcases g.2 _ al with row|⟨H,J,i,_,_,pair,ei,ia,_⟩
  · exact .inl (fun t => (row t).symm)
  exact .inr ⟨_,_,pmv_join pair pair,i,ei,ia⟩

theorem rw_outside (w : rw_marked Q e o f M D P) : ¬ ∀ y, Aligned Q e y := by
  obtain ⟨sym,m,oe,q,d,fe,s,_⟩ := w
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩
  exact ge_off sym (fun z => pmx_live sym step ((d.origin fe).mp z)) q

/-- Exact contact preservation follows for every positive pair on
    the raw relation, including presentations with repeated rows. -/
theorem rw_reflection (h : rw_at Q e) : ∀ H J, pmv_pair Q H J → sc_pair Q H J := by
  obtain ⟨o,f,M,D,P,w⟩ := h
  exact fun _ _ p => rw_motion_reflect w.1 (rw_axes w.2.2.2.2.2.2.2) (rw_outside w) p

end

/-! ## ReturnRowRead -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B C H J P T V : X → X → Prop}

/-- A positive contact on the reference axis determines its row.
    The two possible exceptional representatives need not be equal. -/
theorem rw_touch (g : rw_grid Q e o D P) (ax : Aligned Q e x)
    (ay : Aligned Q e y) (xt : Q x t) (yt : Q y t) : SameRow Q x y := by
  rcases rw_axes g ax with ox|⟨_,_,p,ex⟩
  · rcases rw_axes g ay with oy|⟨_,_,p,ey⟩
    · exact fun k => (ox k).symm.trans (oy k)
    exact ge_touch ((p.1.2.2 ey x).mp (total_aligned_flip ax)) xt yt
  exact ge_touch (total_aligned_flip ((p.1.2.2 ex y).mp (total_aligned_flip ay))) xt yt

theorem rw_moving (w : rw_marked Q e o f M D P) : ¬ rb_still Q e := by
  intro still
  have upgrade := rw_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩
  obtain ⟨T,i,j,p,ei,je,no⟩ := w.2.2.2.2.2.2.2.1
  have pair := upgrade _ _ p
  exact no fun k => (still _ _ pair i ei k).symm.trans
    (still _ _ (rb_shift_back (sc_swap w.1 pair)) j je k)

/-- An exceptional row cannot be the destination of any paired motion. -/
theorem rw_excluded (w : rw_marked Q e o f M D P) (p : sc_pair Q A B)
    (ea : A e a) : ¬ SameRow Q a o := by
  intro ao
  have moving := rw_moving w
  have upgrade := rw_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩
  obtain ⟨sym,m,oe,q,_,_,s,g⟩ := w
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩
  have contact := (pmx_contact sym step q).2
  have part {x u} (xu : M x u) (xe : Q x e) :=
    ((s _ _ xu).resolve_left (fun ⟨t,rt,ut⟩ => (contact _ _ xu).mp xe t rt ut)).2
  have loc : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
    intro x xe
    obtain ⟨u,xu⟩ := m.1 x
    rcases part xu xe with rx|⟨_,a,V,_,_,v,xa,ra⟩
    · exact ⟨x,Eq,⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
        by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,rx⟩
    exact ⟨a,V,v,xa,ra⟩
  have pin {x u} (xu : M x u) (eu : sx_quiet Q e u) (fu : sx_quiet Q f u) :=
    (part xu ((contact _ _ xu).mpr eu)).resolve_right
      (fun ⟨t,_,_,rt,ut,_⟩ => fu t rt ut)
  have joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
      sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
    intro x y ex fx ey fy
    obtain ⟨i,ix⟩ := m.2.1 x
    obtain ⟨j,jy⟩ := m.2.1 y
    exact pmx_row sym m ix jy (rw_touch g (pin ix ex fx) (pin jy ey fy)
      ((contact _ _ ix).mpr ex) ((contact _ _ jy).mpr ey))
  apply pmx_fixed sym step loc q joint _ moving
  intro x rx
  rcases rw_axes g (rw_align rx) with ox|⟨_,_,h,ex⟩
  · obtain ⟨H,w,hit⟩ := ge_saturate p
    exact ⟨_,_,w,hit _ _ _ ea (fun k => (ao k).trans (ox k))⟩
  exact ⟨_,_,upgrade _ _ h,ex⟩

theorem rw_pair_congr (p : sc_pair Q A B) (xu : A x u) (yv : A y v)
    (xy : SameRow Q x y) : SameRow Q u v := by
  intro t
  obtain ⟨k,kt⟩ := p.2.1.2.1 t
  exact (p.2.2 xu kt).symm.trans ((xy k).trans (p.2.2 yv kt))

/-- Agreement at the mark forces agreement on every input row, and on
    every row read backwards through the respective partner. -/
theorem rw_faithful (w : rw_marked Q e o f M D P)
    (p : sc_pair Q A B) (q : sc_pair Q H J)
    (ea : A e a) (eb : H e b) (ab : SameRow Q a b) :
    (∀ x y u v, A x u → H y v → SameRow Q x y → SameRow Q u v) ∧
    (∀ x y z, B x z → J y z → SameRow Q x y) := by
  have g := w.2.2.2.2.2.2.2
  obtain ⟨C,m,sat⟩ := ge_saturate p
  have both := pmv_of (sc_join m (rb_shift_back q))
  have ee : Chain C (fun x y => H y x) e e := ⟨b,sat _ _ _ ea ab,eb⟩
  constructor
  · intro x y u v xu yv xy
    obtain ⟨t,tu⟩ := q.1.2.1 u
    have xt := rw_motion_fixed w.1 (rw_axes g) (rw_outside w) both ee
      (show Chain C (fun x y => H y x) x t from ⟨u,sat _ _ _ xu (fun _ => Iff.rfl),tu⟩)
    exact rw_pair_congr q tu yv (fun k => (xt k).symm.trans (xy k))
  intro x y z xz yz
  exact rw_motion_other w.1 (rw_axes g) (rw_outside w) both ee
    (show Chain B (fun x y => J y x) x y from ⟨z,xz,yz⟩)

/-- One chosen path at each destination forces the cyclic reading
    for every pair, even when distinct names give the same row. -/
theorem rw_cyclic (w : rw_marked Q e o f M D P) : phl_read Q e P := by
  intro A B p
  obtain ⟨a,ea⟩ := p.1.1 e
  have upgrade := rw_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩
  obtain ⟨⟨T,_,_,pt,_⟩,grid⟩ := w.2.2.2.2.2.2.2
  obtain ⟨H,J,i,_,_,m,ei,ia,_,_,_,_,b,c,d,z,be,bc,cz,da,dz⟩ :=
    (grid a (p.1.aligned ea)).resolve_left (rw_excluded w p ea)
  have fwd := upgrade _ _ pt
  have eq := rw_faithful w (upgrade _ _ (pmv_join m m)) p ⟨i,ei,ia⟩ ea (fun _ => Iff.rfl)
  obtain ⟨b',be'⟩ := p.2.1.2.1 e
  obtain ⟨d',da'⟩ := p.2.1.2.1 a
  obtain ⟨c',bc'⟩ := fwd.1.1 b'
  obtain ⟨u,cu⟩ := p.1.1 c'
  obtain ⟨v,dv⟩ := fwd.1.1 d'
  have zu := eq.1 _ _ _ _ cz cu (rw_pair_congr fwd bc bc' (eq.2 _ _ _ be be'))
  have zv := rw_pair_congr fwd dz dv (eq.2 _ _ _ da da')
  exact ⟨u,v,⟨c',⟨b',be',bc'⟩,cu⟩,⟨a,ea,d',da',dv⟩,fun k => (zu k).symm.trans (zv k)⟩

end

/-! ## ReturnArithmeticOrigin -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h i j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B H J P V : X → X → Prop}

theorem ra_step (w : rw_marked Q e o f M D P) : pmx_step Q e o M := by
  obtain ⟨_,m,oe,_,_,_,s,_⟩ := w
  exact ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩

theorem ra_axis (w : rw_marked Q e o f M D P) (ax : Aligned Q e a) :
    SameRow Q a o ∨ ∃ H J, sc_pair Q H J ∧ H e a := by
  rcases rw_axes w.2.2.2.2.2.2.2 ax with ox|⟨H,J,p,ea⟩
  · exact .inl (fun t => (ox t).symm)
  exact .inr ⟨H,J,rw_reflection ⟨o,f,M,D,P,w⟩ _ _ p,ea⟩

theorem ra_part (w : rw_marked Q e o f M D P) (xu : M x u) (xe : Q x e) :
    Aligned Q e x ∨ ∃ t a V, Radial Q f t ∧ Q u t ∧ Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  have off := ((pmx_contact w.1 (ra_step w) w.2.2.2.1).2 _ _ xu).mp xe
  exact ((w.2.2.2.2.2.2.1 _ _ xu).resolve_left (fun ⟨t,rt,ut⟩ => off t rt ut)).2

theorem ra_local (w : rw_marked Q e o f M D P) :
    ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  intro x xe
  obtain ⟨u,xu⟩ := w.2.1.1 x
  rcases ra_part w xu xe with rx|⟨_,a,V,_,_,v,xa,ra⟩
  · exact ⟨x,Eq,⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
      by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,rx⟩
  exact ⟨a,V,v,xa,ra⟩

theorem ra_pin (w : rw_marked Q e o f M D P) (xu : M x u) (eu : sx_quiet Q e u)
    (fu : sx_quiet Q f u) : Aligned Q e x :=
  (ra_part w xu (((pmx_contact w.1 (ra_step w) w.2.2.2.1).2 _ _ xu).mpr eu)).resolve_right
    (fun ⟨t,_,_,rt,ut,_⟩ => fu t rt ut)

theorem ra_joint (w : rw_marked Q e o f M D P) :
    ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
  intro x y ex fx ey fy
  obtain ⟨i,ix⟩ := w.2.1.2.1 x
  obtain ⟨j,jy⟩ := w.2.1.2.1 y
  have contact := (pmx_contact w.1 (ra_step w) w.2.2.2.1).2
  exact pmx_row w.1 w.2.1 ix jy (rw_touch w.2.2.2.2.2.2.2
    (ra_pin w ix ex fx) (ra_pin w jy ey fy)
    ((contact _ _ ix).mpr ex) ((contact _ _ jy).mpr ey))

theorem ra_miss (w : rw_marked Q e o f M D P) : ¬ ∃ k, Q e k ∧ Q o k := by
  rintro ⟨k,ek,ok⟩
  apply pmx_fixed w.1 (ra_step w) (ra_local w) w.2.2.2.1 (ra_joint w) _ (rw_moving w)
  intro a ra
  apply (ra_axis w (rw_align ra)).resolve_left
  intro ao
  obtain rfl := ra.resolve_right fun h => h ⟨k,ek,(ao k).mpr ok⟩
  exact rw_excluded w (sc_refl Q) rfl ao

theorem ra_fixed (w : rw_marked Q e o f M D P) : rb_still Q o := by
  intro A B p z oz
  have al := (p.1.2.2 oz e).mp (rw_align (.inr (ra_miss w)))
  rcases ra_axis w al with zo|⟨_,_,h,ez⟩
  · exact fun k => (zo k).symm
  exact (rw_excluded w (sc_join h (rb_shift_back p)) ⟨z,ez,oz⟩ (fun _ => Iff.rfl)).elim

theorem ra_alone (w : rw_marked Q e o f M D P) (ox : Q o x) : SameRow Q x o := by
  have stop := rb_still_next w.1 (ra_fixed w) ox
  have rx : Radial Q e x := by
    right
    rintro ⟨k,ek,xk⟩
    exact rw_moving w (rb_still_next w.1 (rb_still_next w.1 stop xk) (w.1 _ _ ek))
  rcases ra_axis w (rw_align rx) with row|⟨_,_,p,ex⟩
  · exact row
  have row := stop _ _ (rb_shift_back p) e ex
  obtain ⟨b,be⟩ := (pmx_contact w.1 (ra_step w) w.2.2.2.1).1
  obtain rfl := rx.resolve_right fun h => h ⟨b,w.1 _ _ be,(row b).mpr (w.1 _ _ be)⟩
  exact (rw_moving w stop).elim

/-- A loop at the exception would force the forward shift to send
    neighbors of one contact into its row. This forces the transverse
    mark onto the reference axis, contradicting its quiet readings. -/
theorem ra_origin (w : rw_marked Q e o f M D P) : Origin Q o := by
  have step := ra_step w
  have q := w.2.2.2.1
  have sym := w.1
  intro r h
  have oo : Q o o := (ra_alone w h o).mp (sym _ _ h)
  have fo : ¬ SameRow Q f o := fun row => q o (.inr (ra_miss w)) ((row o).mpr oo)
  have oe : ¬ Q o e := fun hit => rw_excluded w (sc_refl Q) rfl (ra_alone w hit)
  obtain ⟨t,rt,et⟩ := (step.2.2 _ _ step.2.1).resolve_left oe
  obtain ⟨_,_,p,pt⟩ := (ra_axis w (rw_align rt)).resolve_left
    (fun row => oe ((row e).mp (sym _ _ et)))
  have out : ¬ Aligned Q e f := by
    intro ef
    obtain ⟨_,_,m,ef'⟩ := (ra_axis w ef).resolve_left fo
    exact oc_quiet sym (rb_shift_back m) ef' q t rt et
  obtain ⟨v,tv⟩ := step.1.1 t
  have vo : ¬ SameRow Q v o := fun row => ((pmx_contact sym step q).2 _ _ tv).mp (sym _ _ et)
    o (.inr (ra_miss w)) ((row o).mpr oo)
  have live {i u} (iu : M i u) (uo : SameRow Q u o) (io : SameRow Q i o) : False :=
    oe (sym _ _ ((pmx_row sym step.1 iu step.2.1 io o).mp ((uo o).mpr oo)))
  have spread {i j u v k} (iv : M i v) (vo : SameRow Q v o)
      (ju : M j u) (ik : Q i k) (jk : Q j k) : SameRow Q u o := by
    have ko : Radial Q k o := by
      right
      rintro ⟨s,ks,os⟩
      have kEq := ra_alone w ((ra_alone w os k).mp (sym _ _ ks))
      exact live iv vo (ra_alone w ((kEq i).mp (sym _ _ ik)))
    have same := step.1.2.2 (fun z => z i (sym _ _ ik)) iv ju (rb_shift_meet sym ik jk)
    exact ra_alone w (sym _ _ ((same _ ko).mp ((vo o).mpr oo)))
  obtain ⟨x,xo⟩ := step.1.2.1 o
  have idO : SameRow Q o o := fun _ => Iff.rfl
  have tx : Aligned Q t x :=
    rw_align (.inr fun ⟨k,tk,xk⟩ => vo (spread xo idO tv xk tk))
  have ex := total_aligned_flip ((p.1.2.2 pt x).mpr (total_aligned_flip tx))
  obtain ⟨_,_,l,px⟩ := (ra_axis w ex).resolve_left (live xo idO)
  obtain ⟨u,fu⟩ := step.1.1 f
  have uo : ¬ SameRow Q u o := fun row => out (total_aligned_flip ((p.1.2.2 pt f).mpr
    (rw_align (.inr fun ⟨k,fk,tk⟩ => vo (spread fu row tv fk tk)))))
  exact out (total_aligned_flip ((l.1.2.2 px f).mpr
    (rw_align (.inr fun ⟨k,fk,xk⟩ => uo (spread xo idO fu xk fk)))))

end

/-! ## ReturnArithmeticAction -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B C H J P : X → X → Prop}

theorem am_refl : SameRow Q x x := fun _ => Iff.rfl

theorem am_rev (r : SameRow Q x y) : SameRow Q y x := fun t => (r t).symm

theorem am_trans (r : SameRow Q x y) (s : SameRow Q y z) : SameRow Q x z :=
  fun t => (r t).trans (s t)

theorem am_along (r : Aligned Q e x) (s : SameRow Q x y) : Aligned Q e y := by
  obtain ⟨u,ru,h⟩ := r
  exact ⟨u,ru,am_trans h s⟩

theorem am_unit : Aligned Q e e := rw_align (.inl rfl)

theorem am_exact (w : rw_marked Q e o f M D P) (p : pmv_pair Q H J) : sc_pair Q H J :=
  rw_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩ _ _ p

theorem am_one_live (w : rw_marked Q e o f M D P) : ¬ SameRow Q e o :=
  rw_excluded w (sc_refl Q) rfl

theorem am_full (p : sc_pair Q H J) :
    ∃ A, sc_pair Q A J ∧ ∀ a b x y, H a b → SameRow Q a x → SameRow Q b y → A x y := by
  obtain ⟨B,m,s⟩ := ge_saturate p
  obtain ⟨C,n,t⟩ := ge_saturate (rb_shift_back m)
  exact ⟨_,rb_shift_back n,fun a b x y h u v => t y a x (s a b y h v) u⟩

theorem am_both (w : rw_marked Q e o f M D P)
    (p : sc_pair Q A B) (q : sc_pair Q H J) (ea : A e a) (eb : H e b)
    (ab : SameRow Q a b) :
    (∀ x y u v, A x u → H y v → (SameRow Q x y ↔ SameRow Q u v)) ∧
    (∀ x y u v, B x u → J y v → (SameRow Q x y ↔ SameRow Q u v)) := by
  have r := rw_faithful w p q ea eb ab
  constructor
  · intro x y u v xu yv
    refine ⟨r.1 _ _ _ _ xu yv,?_⟩
    intro h
    obtain ⟨t,yt⟩ := p.1.1 y
    exact (ge_rows p xu yt).mpr (am_trans h (am_rev (r.1 _ _ _ _ yt yv am_refl)))
  intro x y u v xu yv
  obtain ⟨t,tv⟩ := p.2.1.2.1 v
  have ty := r.2 _ _ _ tv yv
  exact ⟨fun xy => (ge_rows (sc_swap w.1 p) xu tv).mp (am_trans xy (am_rev ty)),
    fun uv => am_trans ((ge_rows (sc_swap w.1 p) xu tv).mpr uv) ty⟩

/-- Move the unit to the first argument and apply that action to x. -/
def am_mul (Q : X → X → Prop) (e o a x y : X) :=
  (SameRow Q a o ∧ SameRow Q y o) ∨ ∃ H J, pmv_pair Q H J ∧ H e a ∧ H x y

theorem am_of (p : sc_pair Q H J) (ea : H e a) (xy : H x y) : am_mul Q e o a x y :=
  .inr ⟨_,_,pmv_of p,ea,xy⟩

theorem am_congr (w : rw_marked Q e o f M D P) (m : am_mul Q e o a x u)
    (n : am_mul Q e o b y v) (ab : SameRow Q a b) (xy : SameRow Q x y) :
    SameRow Q u v := by
  rcases m with ⟨ao,uo⟩|⟨A,B,p,ea,xu⟩ <;> rcases n with ⟨bo,vo⟩|⟨H,J,q,eb,yv⟩
  · exact am_trans uo (am_rev vo)
  · exact (rw_excluded w (am_exact w q) eb (am_trans (am_rev ab) ao)).elim
  · exact (rw_excluded w (am_exact w p) ea (am_trans ab bo)).elim
  exact (rw_faithful w (am_exact w p) (am_exact w q) ea eb ab).1 _ _ _ _ xu yv xy

theorem am_move (w : rw_marked Q e o f M D P) (m : am_mul Q e o a x u)
    (ab : SameRow Q a b) (xy : SameRow Q x y) (uv : SameRow Q u v) :
    am_mul Q e o b y v := by
  rcases m with ⟨ao,uo⟩|⟨A,B,p,ea,xu⟩
  · exact .inl ⟨am_trans (am_rev ab) ao,am_trans (am_rev uv) uo⟩
  obtain ⟨H,h,s⟩ := am_full (am_exact w p)
  exact am_of h (s _ _ _ _ ea am_refl ab) (s _ _ _ _ xu xy uv)

theorem am_one_left : am_mul Q e o e x x := am_of (sc_refl Q) rfl rfl

theorem am_one_right (w : rw_marked Q e o f M D P) (ax : Aligned Q e a) :
    am_mul Q e o a e a := by
  rcases ra_axis w ax with z|⟨H,J,p,ea⟩
  · exact .inl ⟨z,z⟩
  exact am_of p ea ea

theorem am_zero_left : am_mul Q e o o x o := .inl ⟨am_refl,am_refl⟩

theorem am_total (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) (x : X) :
    ∃ u, am_mul Q e o a x u ∧ ∀ v, am_mul Q e o a x v → SameRow Q v u := by
  suffices ∃ u, am_mul Q e o a x u by
    obtain ⟨u,m⟩ := this
    exact ⟨u,m,fun _ n => am_congr w n m am_refl am_refl⟩
  rcases ra_axis w ra with z|⟨H,J,p,ea⟩
  · exact ⟨o,.inl ⟨z,am_refl⟩⟩
  obtain ⟨u,xu⟩ := p.1.1 x
  exact ⟨u,am_of p ea xu⟩

end

/-! ## ReturnArithmeticPeriod -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c h i j k x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B H J P : X → X → Prop}

/-- The incoming row is an axial contact. Any other axial contact has that row. -/
theorem rt_incoming (w : rw_marked Q e o f M D P) (zero : Origin Q o) (ko : M k o) :
    Aligned Q e k ∧ Q k e ∧ ∀ a, Aligned Q e a → Q a e → SameRow Q k a := by
  have s := w.2.2.2.2.2.2.1
  obtain ⟨ke,h⟩ := (s k o ko).resolve_left (fun ⟨t,_,ot⟩ => zero t ot)
  have ak := h.resolve_right (fun ⟨t,_,_,_,ot,_⟩ => zero t ot)
  exact ⟨ak,ke,fun _ aa ae => rw_touch w.2.2.2.2.2.2.2 ak aa ke ae⟩

/-- A paired motion reaching a contact at e has its square fixed on every row.
    Its two components agree on all rows, so it preserves all contacts on its own. -/
theorem rt_contact (w : rw_marked Q e o f M D P)
    (p : sc_pair Q A B) (ek : A e k) (ke : Q k e) :
    sc_pair Q A A ∧
    (∀ {x u v}, A x u → B x v → SameRow Q u v) ∧
    ∀ {x y z}, A x y → A y z → SameRow Q x z := by
  have g := w.2.2.2.2.2.2.2
  obtain ⟨H,J,i,_,_,h,ei,ik,_,_,_,close,_⟩ :=
    (g.2 k (p.1.aligned ek)).resolve_left (rw_excluded w p ek)
  have root := rw_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩ _ _ h
  have h2 := sc_double root
  have hit : Chain H H e k := ⟨i,ei,ik⟩
  have back := close ke
  have square {x y z} (xy : A x y) (yz : A y z) : SameRow Q x z := by
    obtain ⟨u,xu⟩ := h2.1.1 x
    obtain ⟨v,uv⟩ := h2.1.1 u
    have same := (rw_faithful w h2 p hit ek (fun _ => Iff.rfl)).1
    have fixed := rw_motion_fixed w.1 (rw_axes g) (rw_outside w) (pmv_of (sc_double h2))
      ⟨k,hit,back⟩ (show Chain (Chain H H) (Chain H H) x v from ⟨u,xu,uv⟩)
    exact fun t => (fixed t).trans (same _ _ _ _ uv yz (same _ _ _ _ xu xy (fun _ => Iff.rfl)) t)
  obtain ⟨v,ev⟩ := p.2.1.1 e
  obtain ⟨u,ku⟩ := p.1.1 k
  have ve := w.1 _ _ ((square ek ku v).mpr ((p.2.2 ku ev).mp ke))
  have kv := rw_touch g (p.1.aligned ek) (p.2.1.aligned ev) ke ve
  have agree {x y z} (xy : A x y) (xz : B x z) : SameRow Q y z :=
    (rw_faithful w p (sc_swap w.1 p) ek ev kv).1 _ _ _ _ xy xz (fun _ => Iff.rfl)
  refine ⟨⟨p.1,p.1,?_⟩,@agree,@square⟩
  intro x y a b xa yb
  obtain ⟨c,yc⟩ := p.2.1.1 y
  exact (p.2.2 xa yc).trans (rw_column w.1 (agree yb yc)).symm

theorem rt_return (w : rw_marked Q e o f M D P)
    (h : pmv_pair Q H J) (ei : H e i) (ik : H i k) (ke : Q k e) :
    sc_pair Q (Chain H H) (Chain H H) ∧
    (∀ {x y z}, H x y → H y z → ∀ {a b}, J x a → J a b → SameRow Q z b) ∧
    ∀ {x y u v z}, H x y → H y u → H u v → H v z → SameRow Q x z := by
  have p := rw_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩ _ _ h
  obtain ⟨pair,agree,fixed⟩ := rt_contact w (sc_double p) ⟨i,ei,ik⟩ ke
  exact ⟨pair,fun xy yz => fun xa ab => agree ⟨_,xy,yz⟩ ⟨_,xa,ab⟩,
    fun xy yu uv vz => fixed ⟨_,xy,yu⟩ ⟨_,uv,vz⟩⟩

/-- A nonidentity multiplier cannot fix even one nonexceptional row. -/
theorem rt_free (w : rw_marked Q e o f M D P) (p : sc_pair Q A B)
    (ek : A e k) (xy : A x y) (nx : ¬ SameRow Q x o) (fixed : SameRow Q x y) :
    SameRow Q e k := by
  rcases ge_spread w.1 p ek with yes|spread
  · exact yes
  have ax := total_aligned_flip (rw_align (spread _ _ xy fixed))
  obtain ⟨_,_,q,ex⟩ := (ra_axis w ax).resolve_left nx
  exfalso
  apply rw_outside w
  intro a
  obtain ⟨b,ab⟩ := p.1.1 a
  rcases ge_spread w.1 p ab with same|off
  · exact total_aligned_flip (rw_align (spread _ _ ab same))
  exact total_aligned_flip ((q.1.2.2 ex a).mpr
    (total_aligned_flip (rw_align (off _ _ xy fixed))))

theorem rt_loop (w : rw_marked Q e o f M D P) (p : sc_pair Q A B)
    (ek : A e k) (ke : Q k e) (xy : A x y) (nx : ¬ SameRow Q x o) :
    SameRow Q x y ↔ Q e e := by
  refine ⟨fun fixed => (rt_free w p ek xy nx fixed e).mpr ke,?_⟩
  intro loop
  have row := rw_touch w.2.2.2.2.2.2.2 (p.1.aligned ek) (rw_align (.inl rfl)) ke loop
  exact (rw_faithful w (sc_refl Q) p (rfl : e=e) ek (fun t => (row t).symm)).1
    x x x y rfl xy (fun _ => Iff.rfl)

/-- The four-step walk acts on every row. Its square on any
    nonexceptional row detects the polarity at the marked point. -/
theorem rt_cycle (w : rw_marked Q e o f M D P) (ko : M k o) :
    ∃ H J i j, sc_pair Q H J ∧ H e i ∧ H i k ∧ H k j ∧ H j e ∧
      sc_pair Q (Chain H H) (Chain H H) ∧
      (∀ x y z, H x y → H y z → ¬ SameRow Q x o → (SameRow Q x z ↔ Q e e)) ∧
      (∀ x y z a b, H x y → H y z → J x a → J a b → SameRow Q z b) ∧
      ∀ x y u v z, H x y → H y u → H u v → H v z → SameRow Q x z := by
  have zero := ra_origin w
  obtain ⟨ak,ke,_⟩ := rt_incoming w zero ko
  obtain ⟨H,J,i,_,_,h,ei,ik,_,_,_,close,_⟩ :=
    (w.2.2.2.2.2.2.2.2 k ak).resolve_left (fun row => zero e ((row e).mp ke))
  have p := rw_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩ _ _ h
  obtain ⟨j,kj,je⟩ := close ke
  obtain ⟨pair,agree,fixed⟩ := rt_return w h ei ik ke
  exact ⟨H,J,i,j,p,ei,ik,kj,je,pair,fun _ y _ xy yz =>
    rt_loop w pair ⟨i,ei,ik⟩ ke ⟨y,xy,yz⟩, fun _ _ _ _ _ xy yz xa ab => agree xy yz xa ab,
    fun _ _ _ _ _ xy yu uv vz => fixed xy yu uv vz⟩

theorem rt_decide (w : rw_marked Q e o f M D P) : Q e e ∨ ¬ Q e e := by
  obtain ⟨x,ex⟩ := w.2.1.1 e
  rcases (ra_step w).2.2 _ _ ex with hit|⟨t,rt,xt⟩
  · exact .inl hit
  exact .inr (fun hit => ((pmx_contact w.1 (ra_step w) w.2.2.2.1).2 _ _ ex).mp hit t rt xt)

end

/-! ## ReturnArithmeticProduct -/
section
open NativeIncidencePlane (Origin)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c h k m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B H J P : X → X → Prop}

theorem am_null (w : rw_marked Q e o f M D P) : Aligned Q e o :=
  rw_align (zero_axis (ra_origin w))

theorem am_is_zero (w : rw_marked Q e o f M D P) : Origin Q x ↔ SameRow Q x o :=
  ⟨fun h t => ⟨fun f => (h t f).elim,fun f => (ra_origin w t f).elim⟩,
   fun r t f => ra_origin w t ((r t).mp f)⟩

theorem am_fixed_zero (w : rw_marked Q e o f M D P)
    (p : sc_pair Q H J) (xy : H x y) : SameRow Q x o ↔ SameRow Q y o :=
  (am_is_zero w).symm.trans ((sc_origin p xy).trans (am_is_zero w))

theorem am_closed (w : rw_marked Q e o f M D P) (m : am_mul Q e o a x y)
    (r : Aligned Q e x) : Aligned Q e y := by
  rcases m with ⟨_,yo⟩|⟨_,_,p,_,xy⟩
  · exact am_along (am_null w) (am_rev yo)
  exact (p.1.2.2 xy e).mp r

theorem am_zero (w : rw_marked Q e o f M D P) (m : am_mul Q e o a x y) :
    SameRow Q y o ↔ SameRow Q a o ∨ SameRow Q x o := by
  rcases m with ⟨ao,yo⟩|⟨H,J,p,ea,xy⟩
  · exact ⟨fun _ => .inl ao,fun _ => yo⟩
  have h := am_exact w p
  have z := am_fixed_zero w h xy
  exact ⟨fun k => .inr (z.mpr k),fun k => z.mp (k.resolve_left (rw_excluded w h ea))⟩

theorem am_zero_right (w : rw_marked Q e o f M D P) (ax : Aligned Q e a) :
    am_mul Q e o a o o := by
  obtain ⟨u,m,_⟩ := am_total w ax o
  exact am_move w m am_refl am_refl ((am_zero w m).mpr (.inr am_refl))

theorem am_compose (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y) (ay : am_mul Q e o a y z) :
    am_mul Q e o c x z := by
  rcases ay with ⟨ao,zo⟩|⟨H,J,p,ea,yz⟩
  · exact .inl ⟨(am_zero w ab).mpr (.inl ao),zo⟩
  have h := am_exact w p
  rcases bx with ⟨bo,yo⟩|⟨A,B,q,eb,xy⟩
  · exact .inl ⟨(am_zero w ab).mpr (.inr bo),(am_fixed_zero w h yz).mp yo⟩
  obtain ⟨t,bt⟩ := h.1.1 b
  have tc := am_congr w (am_of h ea bt) ab am_refl am_refl
  have comp : am_mul Q e o t x z :=
    am_of (sc_join (am_exact w q) h) ⟨b,eb,bt⟩ ⟨y,xy,yz⟩
  exact am_move w comp tc am_refl am_refl

theorem am_assoc (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b c) (bx : am_mul Q e o b x y)
    (cx : am_mul Q e o c x u) (ay : am_mul Q e o a y v) : SameRow Q u v :=
  am_congr w cx (am_compose w ab bx ay) am_refl am_refl

theorem am_cancel (w : rw_marked Q e o f M D P) (na : ¬ SameRow Q a o)
    (m : am_mul Q e o a x u) (n : am_mul Q e o a y v) :
    SameRow Q x y ↔ SameRow Q u v := by
  obtain ⟨_,_,p,ea,xu⟩ := m.resolve_left (fun h => na h.1)
  obtain ⟨_,_,q,eb,yv⟩ := n.resolve_left (fun h => na h.1)
  exact (am_both w (am_exact w p) (am_exact w q) ea eb am_refl).1 _ _ _ _ xu yv

theorem am_reverse (w : rw_marked Q e o f M D P) (m : am_mul Q e o a b e) :
    am_mul Q e o b a e := by
  obtain ⟨H,J,p,ea,be⟩ := m.resolve_left (fun h => am_one_live w h.2)
  exact am_of (rb_shift_back (am_exact w p)) be ea

theorem am_inverse_iff (w : rw_marked Q e o f M D P) :
    ls_inverse Q e a b ↔ am_mul Q e o a b e :=
  ⟨Or.inr,fun h => h.resolve_left (fun z => am_one_live w z.2)⟩

theorem am_inverse (w : rw_marked Q e o f M D P)
    (ax : Aligned Q e a) (na : ¬ SameRow Q a o) :
    ∃ b, Aligned Q e b ∧ ¬ SameRow Q b o ∧ ls_inverse Q e a b ∧
      am_mul Q e o a b e ∧ am_mul Q e o b a e ∧
      (∀ z, am_mul Q e o a z e → SameRow Q z b) ∧
      ∀ z, am_mul Q e o z a e → SameRow Q z b := by
  obtain ⟨H,J,p,ea⟩ := (ra_axis w ax).resolve_left na
  obtain ⟨b,be⟩ := p.1.2.1 e
  have r := rb_shift_back p
  have inv : am_mul Q e o a b e := am_of p ea be
  exact ⟨b,r.1.aligned be,rw_excluded w r be,(am_inverse_iff w).mpr inv,
    inv,am_reverse w inv,fun _ h => (am_cancel w na h inv).mpr am_refl,
    fun _ h => (am_cancel w na (am_reverse w h) inv).mpr am_refl⟩

end

/-! ## ReturnArithmeticCentral -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B H J P T : X → X → Prop}

theorem az_phase (w : rw_marked Q e o f M D P) : ∃ T, sc_pair Q P T := by
  obtain ⟨T,_,_,p,_⟩ := w.2.2.2.2.2.2.2.1
  exact ⟨T,am_exact w p⟩

/-- The cyclic reading at the mark extends to all rows. A path first
    through A, then backwards through B, then through P agrees with
    the path first backwards through B, then through P and A. -/
theorem az_cross (w : rw_marked Q e o f M D P) (h : sc_pair Q A B)
    (xa : A x a) (ba : B b a) (bu : P b u) (cx : B c x) (cd : P c d) (dv : A d v) :
    SameRow Q u v := by
  obtain ⟨_,p⟩ := az_phase w
  have r := sc_join (rb_shift_back (sc_swap w.1 h)) p
  obtain ⟨i,j,ei,ej,ij⟩ := rw_cyclic w A B h
  exact (rw_faithful w (sc_join h r) (sc_join r h) ej ei (am_rev ij)).1 x x u v
    ⟨a,xa,b,ba,bu⟩ ⟨d,⟨c,cx,cd⟩,dv⟩ am_refl

/-- Apply the same cyclic reading twice. Only the first motion is
    squared, while the reversed partner is used once. -/
theorem az_outer (w : rw_marked Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (ba : B b a) (bu : P b u)
    (cx : B c x) (cd : P c d) (dv : Chain A A d v) : SameRow Q u v := by
  obtain ⟨y,xy,ya⟩ := xa
  obtain ⟨z,dz,zv⟩ := dv
  obtain ⟨_,p⟩ := az_phase w
  obtain ⟨t,ty⟩ := h.2.1.2.1 y
  obtain ⟨i,ti⟩ := p.1.1 t
  obtain ⟨j,ij⟩ := h.1.1 i
  have iz := az_cross w h xy ty ti cx cd dz
  exact am_trans (az_cross w h ya ba bu ty ti ij) (rw_pair_congr h ij zv iz)

/-- Compare with the cyclic reading of the square and cancel P and
    the reversed partner. The square commutes with the reversed partner. -/
theorem az_middle (w : rw_marked Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (ba : B b a) (cx : B c x) (cd : Chain A A c d) :
    SameRow Q b d := by
  obtain ⟨_,p⟩ := az_phase w
  obtain ⟨i,ib⟩ := h.2.1.2.1 b
  obtain ⟨u,iu⟩ := p.1.1 i
  obtain ⟨j,jc⟩ := h.2.1.2.1 c
  obtain ⟨k,jk⟩ := p.1.1 j
  obtain ⟨v,kv⟩ := (sc_join h h).1.1 k
  obtain ⟨l,ld⟩ := h.2.1.2.1 d
  obtain ⟨r,lr⟩ := p.1.1 l
  have uv := az_cross w (sc_join h h) xa ⟨b,ib,ba⟩ iu ⟨c,jc,cx⟩ jk kv
  have rv := az_outer w h cd ld lr jc jk kv
  exact (ge_rows (sc_swap w.1 h) ib ld).mp
    ((ge_rows p iu lr).mpr (am_trans uv (am_rev rv)))

/-- The distinguished phase commutes with every square. -/
theorem az_square (w : rw_marked Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (au : P a u) (xb : P x b) (bv : Chain A A b v) :
    SameRow Q u v := by
  obtain ⟨_,p⟩ := az_phase w
  obtain ⟨y,xy⟩ := h.2.1.1 x
  obtain ⟨c,yc⟩ := (sc_join h h).1.1 y
  obtain ⟨d,dc⟩ := h.2.1.2.1 c
  obtain ⟨t,dt⟩ := p.1.1 d
  have da := az_middle w h yc dc xy xa
  exact am_trans (rw_pair_congr p au dt (am_rev da)) (az_outer w h yc dc dt xy xb bv)

/-- The local square witnesses cover every motion up to agreement
    of all its values as rows. -/
theorem az_root (w : rw_marked Q e o f M D P) (h : sc_pair Q H J) :
    ∃ A B, sc_pair Q A B ∧
      ∀ x y z, H x y → Chain A A x z → SameRow Q y z := by
  obtain ⟨a,ea⟩ := h.1.1 e
  obtain ⟨A,B,i,_,_,p,ei,ia,_⟩ :=
    (w.2.2.2.2.2.2.2.2 a (h.1.aligned ea)).resolve_left (rw_excluded w h ea)
  have q := am_exact w p
  have r := rw_faithful w h (sc_join q q) ea ⟨i,ei,ia⟩ am_refl
  exact ⟨A,B,q,fun x y z xy xz => r.1 x x y z xy xz am_refl⟩

theorem az_central (w : rw_marked Q e o f M D P) (h : sc_pair Q H J)
    (xa : H x a) (au : P a u) (xb : P x b) (bv : H b v) : SameRow Q u v := by
  obtain ⟨_,p⟩ := az_phase w
  obtain ⟨A,B,q,r⟩ := az_root w h
  obtain ⟨i,xi⟩ := (sc_join q q).1.1 x
  obtain ⟨j,ij⟩ := p.1.1 i
  obtain ⟨k,bk⟩ := (sc_join q q).1.1 b
  exact am_trans (rw_pair_congr p au ij (r x a i xa xi))
    (am_trans (az_square w q xi ij xb bk) (am_rev (r b v k bv bk)))

/-- Every motion commutes up to rows with its reversed partner. -/
theorem az_normal (w : rw_marked Q e o f M D P) (h : sc_pair Q H J)
    (xa : H x a) (ua : J u a) (bx : J b x) (bv : H b v) : SameRow Q u v := by
  obtain ⟨_,p⟩ := az_phase w
  obtain ⟨i,ui⟩ := p.1.1 u
  obtain ⟨j,bj⟩ := p.1.1 b
  obtain ⟨k,jk⟩ := h.1.1 j
  obtain ⟨l,vl⟩ := p.1.1 v
  have ik := az_cross w h xa ua ui bx bj jk
  have lk := az_central w h bv vl bj jk
  exact (ge_rows p ui vl).mpr (am_trans ik (am_rev lk))

/-- At the reference point, centrality includes the exceptional row. -/
theorem az_centre (w : rw_marked Q e o f M D P) (ei : P e i)
    (ia : am_mul Q e o i a u) (ai : am_mul Q e o a i v) : SameRow Q u v := by
  obtain ⟨_,p⟩ := az_phase w
  rcases ai with ⟨ao,vo⟩|⟨H,J,h,ea,iv⟩
  · exact am_trans ((am_zero w ia).mpr (.inr ao)) (am_rev vo)
  obtain ⟨b,ab⟩ := p.1.1 a
  have ub := am_congr w ia (am_of p ei ab) am_refl am_refl
  exact am_trans ub (az_central w (am_exact w h) ea ab ei iv)

theorem az_normal_mul (w : rw_marked Q e o f M D P) (h : sc_pair Q H J)
    (ea : H e a) (be : J b e) (ab : am_mul Q e o a b u) (ba : am_mul Q e o b a v) :
    SameRow Q u v := by
  obtain ⟨i,bi⟩ := h.1.1 b
  obtain ⟨j,ja⟩ := h.2.1.2.1 a
  have ui := am_congr w ab (am_of h ea bi) am_refl am_refl
  have jv := am_congr w (am_of (rb_shift_back (sc_swap w.1 h)) be ja) ba am_refl am_refl
  exact am_trans ui (am_trans (am_rev (az_normal w h ea ja be bi)) jv)

/-- Centrality passes to the reversed partner by reading the two
    composites backwards through their partners. -/
theorem az_other (w : rw_marked Q e o f M D P) (t : sc_pair Q P T) (h : sc_pair Q H J)
    (xa : H x a) (ua : T u a) (bx : T b x) (bv : H b v) : SameRow Q u v := by
  have s := rb_shift_back (sc_swap w.1 h)
  obtain ⟨z,ez⟩ := s.1.1 e
  obtain ⟨r,zr⟩ := t.1.1 z
  obtain ⟨i,ei⟩ := t.1.1 e
  obtain ⟨k,ik⟩ := s.1.1 i
  have eq := az_central w s ez zr ei ik
  have c := (rw_faithful w (sc_join s t) (sc_join t s) ⟨z,ez,zr⟩ ⟨i,ei,ik⟩ eq).2
  exact am_rev (c v u x ⟨b,bv,bx⟩ ⟨a,ua,xa⟩)

theorem az_other_centre (w : rw_marked Q e o f M D P) (t : sc_pair Q P T) (je : T j e)
    (ja : am_mul Q e o j a u) (aj : am_mul Q e o a j v) : SameRow Q u v := by
  rcases aj with ⟨ao,vo⟩|⟨H,J,h,ea,jv⟩
  · exact am_trans ((am_zero w ja).mpr (.inr ao)) (am_rev vo)
  obtain ⟨b,ba⟩ := t.2.1.2.1 a
  have ub := am_congr w ja (am_of (rb_shift_back (sc_swap w.1 t)) je ba) am_refl am_refl
  exact am_trans ub (az_other w t (am_exact w h) ea ba je jv)

/-- A single distinguishing phase separates the two products at every
    nonzero scalar. The dichotomy on the axis comes from the grid. -/
theorem az_separate (w : rw_marked Q e o f M D P) (t : sc_pair Q P T)
    (ei : P e i) (je : T j e) (ne : ¬ SameRow Q i j) (ax : Aligned Q e a)
    (ia : am_mul Q e o i a u) (ja : am_mul Q e o j a v) :
    SameRow Q u v ↔ SameRow Q a o := by
  constructor
  · intro r
    rcases ra_axis w ax with ao|⟨H,J,h,ea⟩
    · exact ao
    obtain ⟨b,ib⟩ := h.1.1 i
    obtain ⟨c,jc⟩ := h.1.1 j
    have ub := az_centre w ei ia (am_of h ea ib)
    have vc := az_other_centre w t je ja (am_of h ea jc)
    exact (ne ((ge_rows h ib jc).mpr (am_trans (am_rev ub) (am_trans r vc)))).elim
  intro ao
  exact am_trans ((am_zero w ia).mpr (.inr ao)) (am_rev ((am_zero w ja).mpr (.inr ao)))

end

/-! ## ReturnArithmeticShift -/
section
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {G H J P T V : X → X → Prop}

theorem rs_step (w : rw_marked Q e o f M D P) : pmx_step Q e o M := by
  obtain ⟨_,m,oe,_,_,_,s,_⟩ := w
  exact ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩

theorem rs_active (w : rw_marked Q e o f M D P) (z : Origin Q o) (ax : Aligned Q e a)
    (na : ¬ Origin Q a) : ∃ H J, sc_pair Q H J ∧ H e a := by
  rcases rw_axes w.2.2.2.2.2.2.2 ax with r|⟨H,J,p,ea⟩
  · exact (na (fun k hk => z k ((r k).mpr hk))).elim
  exact ⟨H,J,rw_reflection ⟨o,f,M,D,P,w⟩ H J p,ea⟩

theorem rs_back (w : rw_marked Q e o f M D P) (z : Origin Q o) : sx_quiet Q f e := by
  have sym := w.1
  have quiet := w.2.2.2.1
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  intro t rt et
  obtain ⟨a,ta,_,ra⟩ := d.ray fe rt
  obtain ⟨b,eb⟩ := d.left e
  obtain ⟨_,_,m,ea⟩ := rs_active w z (rw_align ra)
    (fun za => za b ((d.edge ta eb).mp (sym _ _ et)))
  have u := ir_pair d.flip m
  have ft : ir_push (fun x y => D y x) _ f t := ⟨e,a,fe,ta,ea⟩
  obtain ⟨v,ve⟩ := u.2.1.2.1 e
  obtain ⟨r,rr,row⟩ := total_aligned_flip (u.2.1.aligned ve)
  exact quiet _ rr (sym _ _ ((row f).mpr (((sc_swap sym u).2.2 ve ft).mpr et)))

theorem rs_line (w : rw_marked Q e o f M D P) (z : Origin Q o) (x : X) :
    sx_quiet Q f x ↔ Aligned Q e x := by
  have step := rs_step w
  have back := rs_back w z
  have act {a : X} (al : Aligned Q e a) (na : ¬ Origin Q a) := rs_active w z al na
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
  have nf : ¬ Origin Q f := fun h => pmx_live sym step ((d.origin fe).mp h)
  have contact := (pmx_contact sym step q).2
  have silent {i j} (ij : M i j) (fi : sx_quiet Q f i) : sx_quiet Q f j := by
    have sm := m.2.2 nf ij oe (fun w rw =>
      ⟨fun u => (fi w rw u).elim,fun u => (z w u).elim⟩)
    exact fun w rw h => back w rw ((sm w rw).mp h)
  have pin {i j} (ij : M i j) (ie : Q i e) (fj : sx_quiet Q f j) :=
    ((s _ _ ij).resolve_left (fun ⟨t,rt,jt⟩ => (contact _ _ ij).mp ie t rt jt)).2.resolve_right
      (fun ⟨t,_,_,rt,jt,_⟩ => fj t rt jt)
  constructor
  · intro fx
    rcases pmx_decide sym step q x with ⟨t,rt,xt⟩|ex
    · obtain ⟨_,_,p,et⟩ := act (rw_align rt) (fun h => h x (sym _ _ xt))
      obtain ⟨b,bx⟩ := p.2.1.2.1 x
      have be := sym _ _ ((p.2.2 et bx).mpr (sym _ _ xt))
      have fb := oc_quiet sym (rb_shift_back (sc_swap sym p)) bx fx
      obtain ⟨v,bv⟩ := m.1 b
      exact (p.2.1.2.2 bx e).mp (pin bv be (silent bv fb))
    obtain ⟨i,ix⟩ := m.2.1 x
    obtain ⟨j,jo⟩ := m.2.1 o
    have ie := (contact _ _ ix).mpr ex
    have je := (contact _ _ jo).mpr (fun t _ => z t)
    have ij := rw_touch g (pin ix ie fx) (pin jo je (fun t _ => z t)) ie je
    exact ⟨o,zero_axis z,fun t => (pmx_row sym m ix jo ij t).symm⟩
  intro ex
  rcases rw_axes g ex with r|⟨_,_,p,ex'⟩
  · exact fun t _ h => z t ((r t).mpr h)
  exact oc_quiet sym (rw_motion_reflect sym (rw_axes g)
    (ge_off sym nf q) p) ex' back

theorem rs_turns (w : rw_marked Q e o f M D P) (z : Origin Q o) (x : X) :
    ∃ b V, Bridge Q Q V ∧ V x b ∧ Aligned Q e b := by
  have sym := w.1
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  have ident : Bridge Q Q Eq := ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
    by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  have src (y : X) (ye : Q y e) :
      ∃ a V, Bridge Q Q V ∧ V y a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨u,yu⟩ := w.2.1.1 y
    have silent := ((pmx_contact sym (rs_step w) w.2.2.2.1).2 _ _ yu).mp ye
    rcases ((w.2.2.2.2.2.2.1 _ _ yu).resolve_left
      (fun ⟨t,rt,ut⟩ => silent _ rt ut)).2 with al|⟨_,a,V,_,_,v,ya,ea⟩
    · exact ⟨y,_,ident,rfl,rs_active w z al (fun h => h e ye)⟩
    exact ⟨a,V,v,ya,rs_active w z ea (fun h => (v.origin ya).mpr h e ye)⟩
  obtain ⟨y,xy⟩ := d.left x
  rcases pmx_decide sym (rs_step w) w.2.2.2.1 y with ⟨t,rt,yt⟩|ey
  · obtain ⟨_,_,p,et⟩ := rs_active w z (rw_align rt) (fun h => h y (sym _ _ yt))
    obtain ⟨b,V,v,yb,eb⟩ := lc_touch sym src p et yt
    exact ⟨b,_,rr_compose d v,⟨y,xy,yb⟩,eb⟩
  exact ⟨x,_,ident,rfl,(rs_line w z x).mp (rr_quiet d.flip fe xy ey)⟩

theorem rs_same (Q : X → X → Prop) : pmx_map Q (SameRow Q) :=
  ⟨fun x => ⟨x,fun _ => Iff.rfl⟩,fun x => ⟨x,fun _ => Iff.rfl⟩,
    fun _ xu yv s t r => (xu t).symm.trans ((s t r).trans (yv t))⟩

theorem rs_pair (w : rw_marked Q e o f M D P) (z : Origin Q o) (p : sc_pair Q H J) :
    pmx_map Q H := by
  have s := sx_graph w.1 z (pmx_live w.1 (rs_step w))
  exact pmx_of (parallel_under s.reverse (sc_link w.1 s p).parallel)

theorem rs_move (w : rw_marked Q e o f M D P) (z : Origin Q o)
    (x : X) : ∃ H, pmx_map Q H ∧ H o x := by
  obtain ⟨a,V,d,xa,ea⟩ := rs_turns w z x
  rcases rw_axes w.2.2.2.2.2.2.2 ea with r|⟨H,J,p,pa⟩
  · have zx := (d.origin xa).mpr (fun k h => z k ((r k).mpr h))
    exact ⟨_,rs_same Q,fun k => ⟨fun h => (z k h).elim,fun h => (zx k h).elim⟩⟩
  have h := rs_pair w z (rw_reflection ⟨o,f,M,D,P,w⟩ H J p)
  obtain ⟨u,ou⟩ := d.left o
  have zu := (d.origin ou).mp z
  have uo : SameRow Q u o := fun k => ⟨fun h => (zu k h).elim,fun h => (z k h).elim⟩
  exact ⟨_,pmx_push d.flip (pmx_join (rs_same Q) (pmx_join w.2.1 h)),u,a,ou,xa,
    o,uo,e,w.2.2.1,pa⟩

theorem rs_aligned (w : rw_marked Q e o f M D P) (z : Origin Q o) (m : pmx_map Q N)
    (oo : N o o) (xy : N x y) : Aligned Q x y := by
  have nf : ¬ Origin Q f := fun h => pmx_live w.1 (rs_step w) ((w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp h)
  obtain ⟨a,V,d,xa,ea⟩ := rs_turns w z x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨k,kf⟩ := d.right f
  have nk : ¬ Origin Q k := fun zh => nf ((d.origin kf).mp zh)
  have kx := rr_quiet d.flip kf xa ((rs_line w z _).mpr ea)
  have ky : sx_quiet Q k y := by
    have se := m.2.2 nk xy oo (fun t rt =>
      ⟨fun u => (kx t rt u).elim,fun u => (z t u).elim⟩)
    exact fun t rt yt => z t ((se t rt).mp yt)
  have eb := (rs_line w z _).mp (rr_quiet d kf yb ky)
  apply (ir_aligned d xa yb).mpr
  rcases rw_axes w.2.2.2.2.2.2.2 ea with r|⟨_,_,p,pa⟩
  · exact total_aligned_flip ⟨o,zero_axis z,r⟩
  exact total_aligned_flip ((p.1.2.2 pa b).mp (total_aligned_flip eb))

/-- A changed row cannot share a positive comparison with any
fixed row. No reflection is used here. -/
theorem rs_spread (w : rw_marked Q e o f M D P) (z : Origin Q o) (m : pmx_map Q N) (oo : N o o)
    (xy : N x y) :
    SameRow Q x y ∨ ∀ a b, N a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨u,r,row⟩ := rs_aligned w z m oo xy
  rcases r with eq|miss
  · subst u
    exact .inl row
  right
  intro a b ab fixed
  right
  rintro ⟨t,ha,xt⟩
  have nt : ¬ Origin Q t := fun h => h x (w.1 _ _ xt)
  have sm := m.2.2 nt ab xy (rb_shift_meet w.1 ha xt)
  exact miss ⟨t,xt,(row t).mpr ((sm t (.inl rfl)).mp ((fixed t).mp ha))⟩

/-- Fixing two marks suffices for a forward displacement to fix
every row. -/
theorem rs_rigid (w : rw_marked Q e o f M D P) (z : Origin Q o) (m : pmx_map Q N) (oo : N o o)
    (ee : N e e) (xy : N x y) : SameRow Q x y := by
  rcases rs_spread w z m oo xy with row|off
  · exact row
  have ex : Aligned Q e x := ⟨x,off _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  rcases rw_axes w.2.2.2.2.2.2.2 ex with r|⟨_,_,p,px⟩
  · exact fun k => (r k).symm.trans (pmx_row w.1 m oo xy r k)
  apply False.elim
  apply rw_outside w
  intro a
  obtain ⟨b,ab⟩ := m.1 a
  rcases rs_spread w z m oo ab with fixed|sep
  · exact total_aligned_flip ((p.1.2.2 px a).mpr
      ⟨x,off _ _ ab fixed,fun _ => Iff.rfl⟩)
  exact ⟨a,sep _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩

theorem rs_normal (w : rw_marked Q e o f M D P) (z : Origin Q o) (p : pmx_map Q N) :
    ∃ H, pmx_map Q H ∧ ∀ x y, Chain H N x y → SameRow Q x y := by
  obtain ⟨a,ao⟩ := p.2.1 o
  obtain ⟨T,t,oa⟩ := rs_move w z a
  have n := pmx_join t p
  have oo : Chain T N o o := ⟨a,oa,ao⟩
  obtain ⟨b,be⟩ := n.2.1 e
  have eb := total_aligned_flip (rs_aligned w z n oo be)
  rcases rw_axes w.2.2.2.2.2.2.2 eb with r|⟨H,J,h,hb⟩
  · have row := pmx_row w.1 n oo be r
    exact False.elim (pmx_live w.1 (rs_step w) fun v ev => z v ((row v).mpr ev))
  have pair := rw_reflection ⟨o,f,M,D,P,w⟩ H J h
  obtain ⟨u,ou⟩ := pair.1.1 o
  have zu := (sc_origin pair ou).mp z
  obtain ⟨G,g,sat⟩ := ge_saturate pair
  have l := rs_pair w z g
  have hold : G o o := sat _ _ _ ou (fun k =>
    ⟨fun h => (zu k h).elim,fun h => (z k h).elim⟩)
  have gb : G e b := sat _ _ _ hb (fun _ => Iff.rfl)
  refine ⟨_,pmx_join l t,?_⟩
  rintro x y ⟨c,⟨i,xi,ic⟩,cy⟩
  exact rs_rigid w z (pmx_join l n) ⟨o,hold,oo⟩ ⟨b,gb,be⟩ ⟨i,xi,c,ic,cy⟩

theorem rs_reflect (w : rw_marked Q e o f M D P) (z : Origin Q o) (p : pmx_map Q N) :
    Generation.Parallel Q N := by
  obtain ⟨H,h,fix⟩ := rs_normal w z p
  refine ⟨p.1,p.2.1,?_⟩
  intro k x y u v nk xu yv
  refine ⟨p.2.2 nk xu yv,?_⟩
  intro same
  obtain ⟨a,ax⟩ := h.2.1 x
  obtain ⟨b,by'⟩ := h.2.1 y
  have au := fix a u ⟨x,ax,xu⟩
  have bv := fix b v ⟨y,by',yv⟩
  exact h.2.2 nk ax by' (fun t rt => (au t).trans ((same t rt).trans (bv t).symm))

end

/-! ## ReturnArithmeticFour -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d h i j k l m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P V : X → X → Prop}

/-- Any two live directions on the same line occur in one paired orbit. -/
theorem af_orbit (w : rw_marked Q e o f M D P)
    (na : ¬ Origin Q a) (nb : ¬ Origin Q b) (al : Aligned Q a b) :
    ∃ H J, sc_pair Q H J ∧ H a b := by
  have z := ra_origin w
  obtain ⟨u,V,d,au,eu⟩ := rs_turns w z a
  obtain ⟨v,bv⟩ := d.left b
  obtain ⟨_,_,p,x⟩ := rs_active w z eu (fun h => na ((d.origin au).mpr h))
  have ev := total_aligned_flip ((p.1.2.2 x v).mpr
    (total_aligned_flip ((ir_aligned d au bv).mp al)))
  obtain ⟨_,_,q,y⟩ := rs_active w z ev (fun h => nb ((d.origin bv).mpr h))
  exact ⟨_,_,ir_pair d.flip (sc_join (rb_shift_back p) q),u,v,au,bv,e,x,y⟩

/-- Reading along a live direction depends only on its line. -/
theorem af_change (w : rw_marked Q e o f M D P) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (al : Aligned Q a b) (x y : X) : Same Q b x y ↔ Same Q a x y := by
  obtain ⟨_,_,p,ab⟩ := af_orbit w na nb al
  constructor
  · intro s t rt
    obtain ⟨v,rv,tv⟩ := total_aligned_flip
      ((p.1.2.2 ab t).mp (total_aligned_flip (rw_align rt)))
    exact (rw_column w.1 tv).symm.trans ((s v rv).trans (rw_column w.1 tv))
  intro s t rt
  obtain ⟨v,rv,tv⟩ := total_aligned_flip
    ((p.1.2.2 ab t).mpr (total_aligned_flip (rw_align rt)))
  exact (rw_column w.1 tv).symm.trans ((s v rv).trans (rw_column w.1 tv))

theorem af_back (w : rw_marked Q e o f M D P) (nb : ¬ Origin Q b)
    (ab : sx_quiet Q a b) : sx_quiet Q b a := by
  intro t rt at'
  obtain ⟨_,_,p,bt⟩ := af_orbit w nb (fun h => h a (w.1 _ _ at')) (rw_align rt)
  obtain ⟨u,ua⟩ := p.2.1.2.1 a
  obtain ⟨v,rv,row⟩ := total_aligned_flip (p.2.1.aligned ua)
  exact ab v rv (w.1 _ _ ((row b).mpr (((sc_swap w.1 p).2.2 ua bt).mpr at')))

/-- Pull the common quiet row to the reference axis, then pull its
    two quiet directions back along the transverse turn. Both pulled
    directions are now on the reference axis itself. -/
theorem af_shorten (w : rw_marked Q e o f M D P) (na : ¬ Origin Q a)
    (nu : ¬ Origin Q u) (ua : sx_quiet Q u a) (ub : sx_quiet Q u b) :
    Aligned Q a b := by
  have z := ra_origin w
  have ne := pmx_live w.1 (ra_step w)
  obtain ⟨k,V,d,uk,ek⟩ := rs_turns w z u
  have nk : ¬ Origin Q k := fun h => nu ((d.origin uk).mpr h)
  have turn := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  have shift {x y i} (xy : V x y) (iy : D i y) (ux : sx_quiet Q u x) :
      Aligned Q e i := by
    have ky := rr_quiet d uk xy ux
    have s : Same Q k o y :=
      fun t rt => ⟨fun h => (z t h).elim,fun h => (ky t rt h).elim⟩
    have ey : sx_quiet Q e y :=
      fun t rt h => z t (((af_change w ne nk ek o y).mp s t rt).mpr h)
    exact (rs_line w z i).mp (rr_quiet turn.flip fe iy ey)
  obtain ⟨x,ax⟩ := d.left a
  obtain ⟨y,by'⟩ := d.left b
  obtain ⟨i,ix⟩ := turn.right x
  obtain ⟨j,jy⟩ := turn.right y
  obtain ⟨_,_,p,ei⟩ := rs_active w z (shift ax ix ua)
    (fun h => na ((d.origin ax).mpr ((turn.origin ix).mp h)))
  have ij := total_aligned_flip ((p.1.2.2 ei j).mp (total_aligned_flip (shift by' jy ub)))
  exact (ir_aligned d ax by').mpr ((ir_aligned turn ix jy).mp ij)

theorem af_separate (w : rw_marked Q e o f M D P) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (off : ¬ Aligned Q a b) : Generation.Separates Q a b := by
  have z := ra_origin w
  have detect : Detects Q a b := by
    intro u low t ut
    have nu : ¬ Origin Q u := fun h => h t ut
    have au : sx_quiet Q a u := fun v r => low v (.inl r)
    have bu : sx_quiet Q b u := fun v r => low v (.inr r)
    exact off (af_shorten w na nu (af_back w nu au) (af_back w nu bu))
  intro u v h k
  obtain ⟨_,p,ou⟩ := rs_move w z u
  exact detects_row detect w.1 z na nb (rs_reflect w z p) ou h k

/-- A mate of the motion e ↦ b carries a known contact of e to an
    axis representative of the projection of any row touching b. -/
theorem af_foot (w : rw_marked Q e o f M D P) (x : X) :
    ∃ v, Same Q f o v ∧ Same Q e x v := by
  have z := ra_origin w
  have step := ra_step w
  have q := w.2.2.2.1
  have ne := pmx_live w.1 step
  have hit := (pmx_decide w.1 step q e).resolve_right (fun quiet =>
    z e (((pmx_contact w.1 step q).2 _ _ step.2.1).mpr quiet))
  rcases pmx_decide w.1 step q x with ⟨b,rb,xb⟩|quiet
  · have nb : ¬ Origin Q b := fun h => h x (w.1 _ _ xb)
    obtain ⟨_,_,p,eb⟩ := rs_active w z (rw_align rb) nb
    obtain ⟨t,rt,et⟩ := hit
    obtain ⟨v,tv⟩ := p.2.1.1 t
    have fv := (rs_line w z v).mpr ((p.2.1.2.2 tv e).mp (rw_align rt))
    have vb := w.1 _ _ ((p.2.2 eb tv).mp et)
    exact ⟨v,fun r rr => ⟨fun h => (z r h).elim,fun h => (fv r rr h).elim⟩,
      (af_change w ne nb (rw_align rb) x v).mp (rb_shift_meet w.1 xb vb)⟩
  exact ⟨o,fun _ _ => Iff.rfl,
    fun r rr => ⟨fun h => (quiet r rr h).elim,fun h => (z r h).elim⟩⟩

theorem af_live (w : rw_marked Q e o f M D P) : ¬ Origin Q f :=
  fun h => pmx_live w.1 (ra_step w) ((w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp h)

theorem af_cross (w : rw_marked Q e o f M D P) : Generation.Crossing Q e f := by
  intro x y
  have z := ra_origin w
  obtain ⟨_,m,oy⟩ := rs_move w z y
  have p := rs_reflect w z m
  obtain ⟨u,ux⟩ := p.onto x
  obtain ⟨a,fa,ua⟩ := af_foot w u
  obtain ⟨v,av⟩ := p.total a
  exact ⟨v,(p.compare (pmx_live w.1 (ra_step w)) ux av).mp ua,
    flip ((p.compare (af_live w) oy av).mp fa)⟩

theorem af_partner (w : rw_marked Q e o f M D P) (nk : ¬ Origin Q k) :
    ∃ l, ¬ Origin Q l ∧ Generation.Crossing Q k l ∧ sx_quiet Q k l := by
  have z := ra_origin w
  have ne := pmx_live w.1 (ra_step w)
  obtain ⟨a,V,d,ka,ea⟩ := rs_turns w z k
  have na : ¬ Origin Q a := fun h => nk ((d.origin ka).mpr h)
  obtain ⟨l,lf⟩ := d.right f
  refine ⟨l,fun h => af_live w ((d.origin lf).mp h),?_,?_⟩
  · intro x y
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨v,yv⟩ := d.left y
    obtain ⟨j,uj,jv⟩ := af_cross w u v
    obtain ⟨i,ij⟩ := d.right j
    exact ⟨i,d.flip.same ka xu ij ((af_change w ne na ea _ _).mpr uj),
      d.flip.same lf ij yv jv⟩
  have ez : Same Q e o f :=
    fun t rt => ⟨fun h => (z t h).elim,fun h => (w.2.2.2.1 t rt h).elim⟩
  have az := (af_change w ne na ea o f).mpr ez
  exact rr_quiet d.flip ka lf (fun t r h => z t ((az t r).mpr h))

/-- Two occupied projections supply an oblique direction. Its transverse
    partner gives the second crossing and all four separation tests. -/
theorem ra_four (w : rw_marked Q e o f M D P) : Generation.Four Q := by
  have z := ra_origin w
  have ne := pmx_live w.1 (ra_step w)
  have nf := af_live w
  have ef := w.2.2.2.1
  have turn := w.2.2.2.2.1
  have cross := af_cross w
  obtain ⟨x,xe⟩ := (pmx_contact w.1 (ra_step w) ef).1
  obtain ⟨y,yx⟩ := turn.right x
  have yf := (turn.edge yx w.2.2.2.2.2.1).mpr xe
  obtain ⟨k,xk,ky⟩ := cross x y
  have ke := (xk e (.inl rfl)).mp xe
  have kf := (ky f (.inl rfl)).mpr yf
  have nk : ¬ Origin Q k := fun h => h e ke
  obtain ⟨l,nl,cut,kl⟩ := af_partner w nk
  have first {a b : X} (q : sx_quiet Q a b) (hit : Q k b) : ¬ Aligned Q a k := by
    rintro ⟨t,r,row⟩
    exact q t r (w.1 _ _ ((row b).mpr hit))
  have last {a : X} (na : ¬ Origin Q a) (hit : Q k a) : ¬ Aligned Q a l := by
    intro al
    have lk := af_back w nl kl
    have same : Same Q l o k :=
      fun t r => ⟨fun h => (z t h).elim,fun h => (lk t r h).elim⟩
    exact z a (((af_change w na nl al o k).mp same a (.inl rfl)).mpr hit)
  exact ⟨e,f,k,l,ne,nf,nk,nl,cross,cut,
    af_separate w ne nk (first ef kf),af_separate w ne nl (last ne ke),
    af_separate w nf nk (first (af_back w nf ef) ke),af_separate w nf nl (last nf kf)⟩

end

/-! ## ReturnArithmeticSlides -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k m x y z w u v t : X}
open NativeIncidencePlane (Same)
variable {D : X → X → Prop}
variable {M N : X → X → Prop}
variable {A H J P T U V : X → X → Prop}

theorem rsl_nf (w : rw_marked Q e o f M D P) : ¬ Origin Q f :=
  fun h => pmx_live w.1 (ra_step w) ((w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp h)

theorem rsl_orbit (w : rw_marked Q e o f M D P) (nx : ¬ Origin Q x)
    (ny : ¬ Origin Q y) (al : Aligned Q x y) : ∃ U V, sc_pair Q U V ∧ U x y := by
  obtain ⟨a,_,d,xa,ea⟩ := rs_turns w (ra_origin w) x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨_,_,m,u⟩ := rs_active w (ra_origin w) ea (fun z => nx ((d.origin xa).mpr z))
  have ab := (ir_aligned d xa yb).mp al
  have eb := total_aligned_flip ((m.1.2.2 u b).mpr (total_aligned_flip ab))
  obtain ⟨_,_,n,v⟩ := rs_active w (ra_origin w) eb (fun z => ny ((d.origin yb).mpr z))
  exact ⟨_,_,ir_pair d.flip (sc_join (rb_shift_back m) n),a,b,xa,yb,e,u,v⟩

theorem rsl_read (sym : ∀ i j, Q i j → Q j i) (p : sc_pair Q H J)
    (ab : H a b) (s : Same Q a x y) : Same Q b x y := by
  intro t rt
  obtain ⟨k,rk,row⟩ := total_aligned_flip ((p.1.2.2 ab t).mpr (total_aligned_flip (rw_align rt)))
  exact (rw_column sym row).symm.trans ((s k rk).trans (rw_column sym row))

theorem rsl_reverse (w : rw_marked Q e o f M D P) (ny : ¬ Origin Q y) (h : sx_quiet Q x y) :
    sx_quiet Q y x := by
  intro t rt xt
  obtain ⟨_,_,m,yt⟩ := rsl_orbit w ny (fun z => z x (w.1 _ _ xt)) (rw_align rt)
  obtain ⟨b,bx⟩ := m.2.1.2.1 x
  obtain ⟨a,ra,row⟩ := total_aligned_flip (m.2.1.aligned bx)
  exact h a ra (w.1 _ _ ((row y).mpr (((sc_swap w.1 m).2.2 bx yt).mpr xt)))

theorem rsl_perp (w : rw_marked Q e o f M D P) (x : X) :
    ∃ k, ¬ Origin Q k ∧ sx_quiet Q k x := by
  obtain ⟨a,_,d,xa,ea⟩ := rs_turns w (ra_origin w) x
  obtain ⟨k,kf⟩ := d.right f
  exact ⟨k,fun z => rsl_nf w ((d.origin kf).mp z),
    rr_quiet d.flip kf xa ((rs_line w (ra_origin w) a).mpr ea)⟩

theorem rsl_test (w : rw_marked Q e o f M D P) (nk : ¬ Origin Q k) (x : X) :
    (∃ t, Radial Q k t ∧ Q x t) ∨ sx_quiet Q k x := by
  obtain ⟨a,_,d,ka,ea⟩ := rs_turns w (ra_origin w) k
  obtain ⟨y,xy⟩ := d.left x
  obtain ⟨H,J,p,ha⟩ := rs_active w (ra_origin w) ea (fun z => nk ((d.origin ka).mpr z))
  rcases pmx_decide w.1 (ra_step w) w.2.2.2.1 y with ⟨t,rt,yt⟩|ey
  · have at' := total_aligned_flip ((p.1.2.2 ha t).mp (total_aligned_flip (rw_align rt)))
    obtain ⟨v,tv⟩ := d.right t
    exact .inl (rw_hit w.1 (rw_line.mpr ((ir_aligned d ka tv).mpr at')) ((d.edge xy tv).mpr yt))
  right
  apply rr_quiet d.flip ka xy
  intro t rt yt
  obtain ⟨u,ru,r⟩ := total_aligned_flip ((p.1.2.2 ha t).mpr (total_aligned_flip (rw_align rt)))
  exact ey u ru ((rw_column w.1 r).mpr yt)

theorem rsl_move (w : rw_marked Q e o f M D P) (x : X) :
    ∃ T, Generation.Parallel Q T ∧ T o x := by
  obtain ⟨_,m,ox⟩ := rs_move w (ra_origin w) x
  exact ⟨_,rs_reflect w (ra_origin w) m,ox⟩

theorem rsl_join (w : rw_marked Q e o f M D P) (x y : X) :
    ∃ k, ¬ Origin Q k ∧ Same Q k x y := by
  obtain ⟨_,m,ox⟩ := rsl_move w x
  obtain ⟨z,zy⟩ := m.onto y
  obtain ⟨k,nk,kz⟩ := rsl_perp w z
  exact ⟨k,nk,(m.compare nk ox zy).mp
    (fun c rc => ⟨fun h => (ra_origin w c h).elim,fun h => (kz c rc h).elim⟩)⟩

theorem rsl_reverse_line (w : rw_marked Q e o f M D P) (x : X) :
    sx_quiet Q e x ↔ Aligned Q f x := by
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  obtain ⟨a,ea⟩ := d.left e
  have na : ¬ Origin Q a := fun z => pmx_live w.1 (ra_step w) ((d.origin ea).mpr z)
  have read (y : X) : sx_quiet Q e y ↔ Aligned Q a y := by
    obtain ⟨b,by'⟩ := d.right y
    apply Iff.trans _ ((rs_line w (ra_origin w) b).trans (ir_aligned d ea by'))
    exact ⟨rr_quiet d.flip fe by',rr_quiet d fe by'⟩
  obtain ⟨_,_,p,af⟩ := rsl_orbit w na (rsl_nf w) ((read f).mp w.2.2.2.1)
  apply (read x).trans
  exact ⟨fun h => total_aligned_flip ((p.1.2.2 af x).mp (total_aligned_flip h)),
    fun h => total_aligned_flip ((p.1.2.2 af x).mpr (total_aligned_flip h))⟩

theorem rsl_detect (w : rw_marked Q e o f M D P)
    (hit : ∃ t, Radial Q e t ∧ Q k t) : Detects Q f k := by
  intro a off b ab
  have fa : sx_quiet Q f a := fun t r => off t (.inl r)
  have ka : sx_quiet Q k a := fun t r => off t (.inr r)
  obtain ⟨_,_,p,ea⟩ := rs_active w (ra_origin w) ((rs_line w (ra_origin w) a).mp fa)
    (fun z => z b ab)
  obtain ⟨t,rt,kt⟩ := hit
  have ak := rsl_reverse w (fun z => z b ab) ka
  have sk := rsl_read w.1 (rb_shift_back p) ea (show Same Q a o k from
    fun t r => ⟨fun h => (ra_origin w t h).elim,fun h => (ak t r h).elim⟩)
  exact ra_origin w t ((sk t rt).mpr kt)

theorem rsl_meet (w : rw_marked Q e o f M D P)
    (nk : ¬ Origin Q k) (hit : ∃ t, Radial Q e t ∧ Q k t) (uf : Q u f) (x : X) :
    ∃ b, Q b f ∧ Same Q k x b := by
  have ho := ra_origin w
  obtain ⟨T,q,ou⟩ := rsl_move w u
  obtain ⟨y,yx⟩ := q.onto x
  have finish {a : X} (fa : sx_quiet Q f a) (ya : Same Q k y a) :
      ∃ b, Q b f ∧ Same Q k x b := by
    obtain ⟨b,ab⟩ := q.total a
    have ub := (q.compare (rsl_nf w) ou ab).mp
      (fun t r => ⟨fun h => (ho t h).elim,fun h => (fa t r h).elim⟩)
    exact ⟨b,(ub f (.inl rfl)).mp uf,(q.compare nk yx ab).mp ya⟩
  rcases rsl_test w nk y with ⟨b,rb,yb⟩|quiet
  · obtain ⟨t,rt,kt⟩ := hit
    obtain ⟨_,_,m,kb⟩ := rsl_orbit w nk (fun h => h _ (w.1 _ _ yb)) (rw_align rb)
    obtain ⟨v,tv⟩ := m.2.1.1 t
    have ev := (m.2.1.2.2 tv e).mp (rw_align rt)
    have vb := w.1 _ _ ((m.2.2 kb tv).mp kt)
    exact finish ((rs_line w ho v).mpr ev)
      (rsl_read w.1 (rb_shift_back m) kb (rb_shift_meet w.1 yb vb))
  exact finish (fun t _ => ho t)
    (fun t r => ⟨fun h => (quiet t r h).elim,fun h => (ho t h).elim⟩)

theorem rsl_fixed (w : rw_marked Q e o f M D P)
    (p : Generation.Parallel Q N) (oe : N o e) (xf : Q x f) (xy : N x y)
    (same : SameRow Q x y) : False := by
  obtain ⟨k,nk,kx⟩ := rsl_perp w x
  have low : Same Q k o x := fun t r =>
    ⟨fun h => (ra_origin w t h).elim,fun h => (kx t r h).elim⟩
  have high := (p.compare nk oe xy).mp low
  have ke : sx_quiet Q k e :=
    fun t r et => kx t r ((same t).mpr ((high t r).mp et))
  have ek := rsl_reverse w (pmx_live w.1 (ra_step w)) ke
  obtain ⟨_,_,h,fk⟩ := rsl_orbit w (rsl_nf w) nk ((rsl_reverse_line w _).mp ek)
  have sk := rsl_read w.1 (rb_shift_back h) fk low
  exact ra_origin w f ((sk f (.inl rfl)).mpr xf)

theorem rsl_slide (w : rw_marked Q e o f M D P)
    (p : Generation.Parallel Q N) (oe : N o e)
    (uv : N u v) (uf : Q u f) (vf : Q v f) : Slide Q f N := by
  have nf := rsl_nf w
  refine ⟨p,?_⟩
  intro x y xy
  obtain ⟨k,nk,s⟩ := rsl_join w x y
  rcases pmx_decide w.1 (ra_step w) w.2.2.2.1 k with hit|quiet
  · obtain ⟨b,bf,r⟩ := rsl_meet w nk hit uf x
    obtain ⟨z,bz⟩ := p.total b
    have low := (p.compare nk xy bz).mp r
    have bk : Same Q k b z := link (flip r) (link s low)
    have zf := (rb_shift_row w.1 p (fun _ => ⟨u,v,uv,uf,vf⟩) bz).mp bf
    have high := rb_shift_meet w.1 bf zf
    obtain ⟨_,move,mb⟩ := rsl_move w b
    have same := detects_row (rsl_detect w hit)
      w.1 (ra_origin w) nf nk move mb high bk
    exact (rsl_fixed w p oe bf bz same).elim
  obtain ⟨_,_,m,fk⟩ := rsl_orbit w nf nk ((rsl_reverse_line w _).mp quiet)
  exact rsl_read w.1 (rb_shift_back m) fk s

theorem rsl_unit (w : rw_marked Q e o f M D P) :
    ∃ N, Slide Q f N ∧ N o e := by
  have ho := ra_origin w
  have nf := rsl_nf w
  have p := rs_reflect w ho w.2.1
  have oe := w.2.2.1
  obtain ⟨a,ae⟩ := (pmx_contact w.1 (ra_step w) w.2.2.2.1).1
  obtain ⟨x,xa⟩ := w.2.2.2.2.1.right a
  have xf := (w.2.2.2.2.1.edge xa w.2.2.2.2.2.1).mpr ae
  obtain ⟨b,bx⟩ := p.onto x
  have pos : ¬ sx_quiet Q f b := by
    intro q
    have s : Same Q f o b := fun t r => ⟨fun h => (ho t h).elim,fun h => (q t r h).elim⟩
    exact rs_back w ho f (.inl rfl) (((p.compare nf oe bx).mp s f (.inl rfl)).mpr xf)
  obtain ⟨t,r,bt⟩ := (rsl_test w nf b).resolve_right pos
  obtain ⟨V,U,d,ft⟩ := rsl_orbit w nf (fun h => h _ (w.1 _ _ bt)) (rw_align r)
  obtain ⟨z,xz⟩ := d.2.1.1 x
  obtain ⟨y,zy⟩ := p.total z
  have du := sc_swap w.1 d
  have zt := (du.2.2 xz ft).mp xf
  have bz := rsl_read w.1 (rb_shift_back d) ft (rb_shift_meet w.1 bt zt)
  obtain ⟨i,oi⟩ := du.1.1 o
  have hi := (sc_origin du oi).mp ho
  obtain ⟨N,m,sat⟩ := ge_saturate du
  have oo := sat _ _ _ oi (show SameRow Q i o from
    fun k => ⟨fun h => (hi k h).elim,fun h => (ho k h).elim⟩)
  have slide := chain_parallel (rs_reflect w ho (rs_pair w ho m)) p
  have ue : Chain N M o e := ⟨o,oo,oe⟩
  have xy : Chain N M x y := ⟨z,sat _ _ _ xz am_refl,zy⟩
  exact ⟨_,rsl_slide w slide ue xy xf (((p.compare nf bx zy).mp bz f (.inl rfl)).mp xf),ue⟩

theorem rsl_axis (w : rw_marked Q e o f M D P) (nk : ¬ Origin Q k)
    (al : Aligned Q e a) (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  have ho := ra_origin w
  rcases ra_axis w al with r|⟨U,V,d,ea⟩
  · exact ⟨_,⟨rs_reflect w ho (rs_same Q),fun h t _ => h t⟩,am_rev r⟩
  have na := fun h => pmx_live w.1 (ra_step w) ((sc_origin d ea).mpr h)
  have ak := rsl_reverse w na (x:=k) (fun t rt h => ho t ((ka t rt).mpr h))
  have ek : sx_quiet Q e k := by
    intro t rt kt
    obtain ⟨v,rv,row⟩ := total_aligned_flip ((d.1.2.2 ea t).mp
      (total_aligned_flip (rw_align rt)))
    exact ak v rv (w.1 _ _ ((row k).mpr (w.1 _ _ kt)))
  obtain ⟨_,_,p,fk⟩ := rsl_orbit w (rsl_nf w) nk ((rsl_reverse_line w k).mp ek)
  obtain ⟨T,s,oe⟩ := rsl_unit w
  have sk : Slide Q k T :=
    ⟨s.toParallel,fun h => rsl_read w.1 p fk (s.along h)⟩
  obtain ⟨i,oi⟩ := d.1.1 o
  have hi := (sc_origin d oi).mp ho
  obtain ⟨N,m,sat⟩ := ge_saturate d
  have oo := sat _ _ _ oi (show SameRow Q i o from
    fun t => ⟨fun h => (hi t h).elim,fun h => (ho t h).elim⟩)
  have q := rs_reflect w ho (rs_pair w ho m)
  exact ⟨_,via_motion (parallel_reverse q) nk sk,o,e,oo,oe,sat _ _ _ ea am_refl⟩

theorem rsl_begin (w : rw_marked Q e o f M D P) (nk : ¬ Origin Q k)
    (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  have ho := ra_origin w
  obtain ⟨b,V,d,ab,al⟩ := rs_turns w ho a
  obtain ⟨j,kj⟩ := d.left k
  obtain ⟨t,ot⟩ := d.left o
  have h := (d.origin ot).mp ho
  have same : SameRow Q t o := fun i => ⟨fun u => (h i u).elim,fun u => (ho i u).elim⟩
  have jb : Same Q j o b := fun i r => (same i).symm.trans (d.same kj ot ab ka i r)
  obtain ⟨T,s,ob⟩ := rsl_axis w (fun h => nk ((d.origin kj).mpr h)) al jb
  have sl : Slide Q j (Chain (SameRow Q) T) := by
    refine ⟨chain_parallel (rs_reflect w ho (rs_same Q)) s.toParallel,?_⟩
    rintro _ _ ⟨_,r,t⟩ i ri
    exact (r i).trans (s.along t i ri)
  exact ⟨_,via_slide d kj sl,t,b,ot,⟨o,same,ob⟩,ab⟩

/-- Every comparison class is swept out by slides even when names repeat. -/
theorem ra_slides (w : rw_marked Q e o f M D P) : Generation.Slides Q := by
  intro k nk x y s
  obtain ⟨T,t,ox⟩ := rsl_move w x
  obtain ⟨a,ay⟩ := t.onto y
  obtain ⟨A,sl,oa⟩ := rsl_begin w nk ((t.compare nk ox ay).mpr s)
  exact ⟨_,via_motion (parallel_reverse t) nk sl,o,a,ox,oa,ay⟩

end

/-! ## ReturnArithmeticStar -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c h j m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B H J P : X → X → Prop}

/-- The adjoint reads the inverse partner of the multiplier.
    The zero row is its own adjoint. -/
def am_star (Q : X → X → Prop) (e o a b : X) :=
  (SameRow Q a o ∧ SameRow Q b o) ∨ ∃ H J, pmv_pair Q H J ∧ H e a ∧ J b e

theorem am_star_one : am_star Q e o e e :=
  .inr ⟨_,_,pmv_of (sc_refl Q),rfl,rfl⟩

theorem am_star_zero : am_star Q e o o o := .inl ⟨am_refl,am_refl⟩

theorem am_star_rev (w : rw_marked Q e o f M D P) (s : am_star Q e o a b) :
    am_star Q e o b a := by
  rcases s with ⟨ao,bo⟩|⟨H,J,p,ea,be⟩
  · exact .inl ⟨bo,ao⟩
  exact .inr ⟨_,_,pmv_of (rb_shift_back (sc_swap w.1 (am_exact w p))),be,ea⟩

theorem am_star_axis (w : rw_marked Q e o f M D P) (s : am_star Q e o a b) :
    Aligned Q e a := by
  rcases s with ⟨ao,_⟩|⟨_,_,p,ea,_⟩
  · exact am_along (am_null w) (am_rev ao)
  exact p.1.aligned ea

theorem am_star_congr (w : rw_marked Q e o f M D P) (s : am_star Q e o a x)
    (t : am_star Q e o b y) (ab : SameRow Q a b) : SameRow Q x y := by
  rcases s with ⟨ao,xo⟩|⟨A,B,p,ea,xe⟩ <;> rcases t with ⟨bo,yo⟩|⟨H,J,q,eb,ye⟩
  · exact am_trans xo (am_rev yo)
  · exact (rw_excluded w (am_exact w q) eb (am_trans (am_rev ab) ao)).elim
  · exact (rw_excluded w (am_exact w p) ea (am_trans ab bo)).elim
  exact (rw_faithful w (am_exact w p) (am_exact w q) ea eb ab).2 _ _ _ xe ye

theorem am_star_total (w : rw_marked Q e o f M D P) (ax : Aligned Q e a) :
    ∃ b, Aligned Q e b ∧ am_star Q e o a b ∧ am_star Q e o b a ∧
      ∀ c, am_star Q e o a c → SameRow Q c b := by
  suffices ∃ b, am_star Q e o a b by
    obtain ⟨b,s⟩ := this
    have r := am_star_rev w s
    exact ⟨b,am_star_axis w r,s,r,fun _ h => am_star_congr w h s am_refl⟩
  rcases ra_axis w ax with ao|⟨H,J,p,ea⟩
  · exact ⟨o,.inl ⟨ao,am_refl⟩⟩
  obtain ⟨b,be⟩ := p.2.1.2.1 e
  exact ⟨b,.inr ⟨H,J,pmv_of p,ea,be⟩⟩

theorem am_star_move (w : rw_marked Q e o f M D P) (s : am_star Q e o a b)
    (ax : SameRow Q a x) (by' : SameRow Q b y) : am_star Q e o x y := by
  rcases s with ⟨ao,bo⟩|⟨A,B,p,ea,be⟩
  · exact .inl ⟨am_trans (am_rev ax) ao,am_trans (am_rev by') bo⟩
  obtain ⟨H,h,u⟩ := am_full (am_exact w p)
  obtain ⟨J,j,v⟩ := am_full (sc_swap w.1 h)
  exact .inr ⟨H,J,pmv_of (sc_swap w.1 j),u _ _ _ _ ea am_refl ax,v _ _ _ _ be by' am_refl⟩

/-- The adjoint can be moved to the other side of every comparison. -/
theorem am_adjoint (w : rw_marked Q e o f M D P) (s : am_star Q e o a b)
    (ax : am_mul Q e o a x u) (by' : am_mul Q e o b y v) : Q u y ↔ Q x v := by
  rcases s with ⟨ao,bo⟩|⟨A,B,p,ea,be⟩
  · have zu := (am_is_zero w).mpr ((am_zero w ax).mpr (.inl ao))
    have zv := (am_is_zero w).mpr ((am_zero w by').mpr (.inl bo))
    exact ⟨fun h => (zu _ h).elim,fun h => (zv _ (w.1 _ _ h)).elim⟩
  have h := am_exact w p
  obtain ⟨r,xr⟩ := h.1.1 x
  obtain ⟨t,ty⟩ := h.2.1.2.1 y
  have ur := am_congr w ax (am_of h ea xr) am_refl am_refl
  have vt := am_congr w by' (am_of (rb_shift_back (sc_swap w.1 h)) be ty) am_refl am_refl
  exact (ur y).trans ((h.2.2 xr ty).symm.trans (rw_column w.1 vt).symm)

theorem am_character (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    am_star Q e o a b ↔ ∀ x u, am_mul Q e o a x u → (Q u e ↔ Q x b) := by
  constructor
  · exact fun s _ _ m => am_adjoint w s m (am_one_right w (am_star_axis w (am_star_rev w s)))
  intro test
  obtain ⟨c,rc,s,_⟩ := am_star_total w ra
  apply am_star_move w s am_refl
  intro x
  obtain ⟨u,m,_⟩ := am_total w ra x
  have cb := (am_adjoint w s m (am_one_right w rc)).symm.trans (test x u m)
  exact ⟨fun h => w.1 _ _ (cb.mp (w.1 _ _ h)),fun h => w.1 _ _ (cb.mpr (w.1 _ _ h))⟩

theorem am_anti (w : rw_marked Q e o f M D P) (sa : am_star Q e o a u)
    (sb : am_star Q e o b v) (ab : am_mul Q e o a b c) (vu : am_mul Q e o v u t) :
    am_star Q e o c t := by
  have rb := am_star_axis w sb
  apply (am_character w (am_closed w ab rb)).mpr
  intro x z m
  obtain ⟨y,bx,_⟩ := am_total w rb x
  obtain ⟨r,ay,_⟩ := am_total w (am_star_axis w sa) y
  have zr := am_congr w m (am_compose w ab bx ay) am_refl am_refl
  exact (zr e).trans (((am_character w (am_star_axis w sa)).mp sa y r ay).trans
    (am_adjoint w sb bx vu))

end

/-! ## InterLive -/
section
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h i j k l m x y z w u v t : X}
variable {M : X → X → Prop}
variable {A B H J P T V : X → X → Prop}
variable {p q r s g : X}

/-- A free reference and a transverse contact symmetry. No relation between the turn and paired motions is specified. -/
def dc_grid (Q : X → X → Prop) (e o : X) (P : X → X → Prop) :=
  (∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j) ∧
  ∀ a, Aligned Q e a → SameRow Q a o ∨
    ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      op_path P (Chain H H) (Chain J J) e a

theorem dc_axes (g : dc_grid Q e o P) {a : X} (al : Aligned Q e a) :
    SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  rcases g.2 _ al with row|⟨H,J,i,pair,ei,ia,_⟩
  · exact .inl (fun t => (row t).symm)
  exact .inr ⟨_,_,pmv_join pair pair,i,ei,ia⟩

/-- A positive contact on the reference axis determines its row.
    The two possible exceptional representatives need not be equal. -/
theorem dc_touch (g : dc_grid Q e o P) (ax : Aligned Q e x)
    (ay : Aligned Q e y) (xt : Q x t) (yt : Q y t) : SameRow Q x y := by
  rcases dc_axes g ax with ox|⟨_,_,p,ex⟩
  · rcases dc_axes g ay with oy|⟨_,_,p,ey⟩
    · exact fun k => (ox k).symm.trans (oy k)
    exact ge_touch ((p.1.2.2 ey x).mp (total_aligned_flip ax)) xt yt
  exact ge_touch (total_aligned_flip ((p.1.2.2 ex y).mp (total_aligned_flip ay))) xt yt

def il_raw (Q : X → X → Prop) (e o f : X) (M P : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ (¬ Origin Q f) ∧ rw_step Q e f M ∧ dc_grid Q e o P

def il_at (Q : X → X → Prop) (e : X) :=
  ∃ o f M P, il_raw Q e o f M P

theorem il_outside (w : il_raw Q e o f M P) : ¬ ∀ y, Aligned Q e y := by
  exact ge_off w.1 w.2.2.2.2.1 w.2.2.2.1

/-- Exact contact preservation follows for every positive pair on
    the raw relation, including presentations with repeated rows. -/
theorem il_reflection (h : il_at Q e) : ∀ H J, pmv_pair Q H J → sc_pair Q H J := by
  obtain ⟨o,f,M,P,w⟩ := h
  exact fun _ _ p => rw_motion_reflect w.1 (dc_axes w.2.2.2.2.2.2) (il_outside w) p

theorem il_moving (w : il_raw Q e o f M P) : ¬ rb_still Q e := by
  intro still
  have upgrade := il_reflection (Q := Q) (e := e) ⟨o,f,M,P,w⟩
  obtain ⟨T,i,j,p,ei,je,no⟩ := w.2.2.2.2.2.2.1
  have pair := upgrade _ _ p
  exact no fun k => (still _ _ pair i ei k).symm.trans
    (still _ _ (rb_shift_back (sc_swap w.1 pair)) j je k)

/-- An exceptional row cannot be the destination of any paired motion. -/
theorem il_excluded (w : il_raw Q e o f M P) (p : sc_pair Q A B)
    (ea : A e a) : ¬ SameRow Q a o := by
  intro ao
  have moving := il_moving w
  have upgrade := il_reflection (Q := Q) (e := e) ⟨o,f,M,P,w⟩
  obtain ⟨sym,m,oe,q,_,s,g⟩ := w
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩
  have contact := (pmx_contact sym step q).2
  have part {x u} (xu : M x u) (xe : Q x e) :=
    ((s _ _ xu).resolve_left (fun ⟨t,rt,ut⟩ => (contact _ _ xu).mp xe t rt ut)).2
  have loc : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
    intro x xe
    obtain ⟨u,xu⟩ := m.1 x
    rcases part xu xe with rx|⟨_,a,V,_,_,v,xa,ra⟩
    · exact ⟨x,Eq,⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
        by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,rx⟩
    exact ⟨a,V,v,xa,ra⟩
  have pin {x u} (xu : M x u) (eu : sx_quiet Q e u) (fu : sx_quiet Q f u) :=
    (part xu ((contact _ _ xu).mpr eu)).resolve_right
      (fun ⟨t,_,_,rt,ut,_⟩ => fu t rt ut)
  have joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x →
      sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
    intro x y ex fx ey fy
    obtain ⟨i,ix⟩ := m.2.1 x
    obtain ⟨j,jy⟩ := m.2.1 y
    exact pmx_row sym m ix jy (dc_touch g (pin ix ex fx) (pin jy ey fy)
      ((contact _ _ ix).mpr ex) ((contact _ _ jy).mpr ey))
  apply pmx_fixed sym step loc q joint _ moving
  intro x rx
  rcases dc_axes g (rw_align rx) with ox|⟨_,_,h,ex⟩
  · obtain ⟨H,w,hit⟩ := ge_saturate p
    exact ⟨_,_,w,hit _ _ _ ea (fun k => (ao k).trans (ox k))⟩
  exact ⟨_,_,upgrade _ _ h,ex⟩

theorem il_raw_exact (w : il_raw Q e o f M P) (p : pmv_pair Q H J) : sc_pair Q H J :=
  il_reflection (Q := Q) (e := e) ⟨o,f,M,P,w⟩ _ _ p

theorem il_step (w : il_raw Q e o f M P) : pmx_step Q e o M := by
  obtain ⟨_,m,oe,_,_,s,_⟩ := w
  exact ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩

theorem il_raw_axis (w : il_raw Q e o f M P) (ax : Aligned Q e a) :
    SameRow Q a o ∨ ∃ H J, sc_pair Q H J ∧ H e a := by
  rcases dc_axes w.2.2.2.2.2.2 ax with ox|⟨H,J,p,ea⟩
  · exact .inl (fun t => (ox t).symm)
  exact .inr ⟨H,J,il_reflection ⟨o,f,M,P,w⟩ _ _ p,ea⟩

theorem il_raw_part (w : il_raw Q e o f M P) (xu : M x u) (xe : Q x e) :
    Aligned Q e x ∨ ∃ t a V, Radial Q f t ∧ Q u t ∧ Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  have off := ((pmx_contact w.1 (il_step w) w.2.2.2.1).2 _ _ xu).mp xe
  exact ((w.2.2.2.2.2.1 _ _ xu).resolve_left (fun ⟨t,rt,ut⟩ => off t rt ut)).2

theorem il_raw_local (w : il_raw Q e o f M P) :
    ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  intro x xe
  obtain ⟨u,xu⟩ := w.2.1.1 x
  rcases il_raw_part w xu xe with rx|⟨_,a,V,_,_,v,xa,ra⟩
  · exact ⟨x,Eq,⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
      by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,rx⟩
  exact ⟨a,V,v,xa,ra⟩

theorem il_pin (w : il_raw Q e o f M P) (xu : M x u) (eu : sx_quiet Q e u)
    (fu : sx_quiet Q f u) : Aligned Q e x :=
  (il_raw_part w xu (((pmx_contact w.1 (il_step w) w.2.2.2.1).2 _ _ xu).mpr eu)).resolve_right
    (fun ⟨t,_,_,rt,ut,_⟩ => fu t rt ut)

theorem il_joint (w : il_raw Q e o f M P) :
    ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y := by
  intro x y ex fx ey fy
  obtain ⟨i,ix⟩ := w.2.1.2.1 x
  obtain ⟨j,jy⟩ := w.2.1.2.1 y
  have contact := (pmx_contact w.1 (il_step w) w.2.2.2.1).2
  exact pmx_row w.1 w.2.1 ix jy (dc_touch w.2.2.2.2.2.2
    (il_pin w ix ex fx) (il_pin w jy ey fy)
    ((contact _ _ ix).mpr ex) ((contact _ _ jy).mpr ey))

theorem il_miss (w : il_raw Q e o f M P) : ¬ ∃ k, Q e k ∧ Q o k := by
  rintro ⟨k,ek,ok⟩
  apply pmx_fixed w.1 (il_step w) (il_raw_local w) w.2.2.2.1 (il_joint w) _ (il_moving w)
  intro a ra
  apply (il_raw_axis w (rw_align ra)).resolve_left
  intro ao
  obtain rfl := ra.resolve_right fun h => h ⟨k,ek,(ao k).mpr ok⟩
  exact il_excluded w (sc_refl Q) rfl ao

theorem il_fixed (w : il_raw Q e o f M P) : rb_still Q o := by
  intro A B p z oz
  have al := (p.1.2.2 oz e).mp (rw_align (.inr (il_miss w)))
  rcases il_raw_axis w al with zo|⟨_,_,h,ez⟩
  · exact fun k => (zo k).symm
  exact (il_excluded w (sc_join h (rb_shift_back p)) ⟨z,ez,oz⟩ (fun _ => Iff.rfl)).elim

theorem il_alone (w : il_raw Q e o f M P) (ox : Q o x) : SameRow Q x o := by
  have stop := rb_still_next w.1 (il_fixed w) ox
  have rx : Radial Q e x := by
    right
    rintro ⟨k,ek,xk⟩
    exact il_moving w (rb_still_next w.1 (rb_still_next w.1 stop xk) (w.1 _ _ ek))
  rcases il_raw_axis w (rw_align rx) with row|⟨_,_,p,ex⟩
  · exact row
  have row := stop _ _ (rb_shift_back p) e ex
  obtain ⟨b,be⟩ := (pmx_contact w.1 (il_step w) w.2.2.2.1).1
  obtain rfl := rx.resolve_right fun h => h ⟨b,w.1 _ _ be,(row b).mpr (w.1 _ _ be)⟩
  exact (il_moving w stop).elim

/-- A loop at the exception would force the forward shift to send
    neighbors of one contact into its row. This forces the transverse
    mark onto the reference axis, contradicting its quiet readings. -/
theorem il_origin (w : il_raw Q e o f M P) : Origin Q o := by
  have step := il_step w
  have q := w.2.2.2.1
  have sym := w.1
  intro r h
  have oo : Q o o := (il_alone w h o).mp (sym _ _ h)
  have fo : ¬ SameRow Q f o := fun row => q o (.inr (il_miss w)) ((row o).mpr oo)
  have oe : ¬ Q o e := fun hit => il_excluded w (sc_refl Q) rfl (il_alone w hit)
  obtain ⟨t,rt,et⟩ := (step.2.2 _ _ step.2.1).resolve_left oe
  obtain ⟨_,_,p,pt⟩ := (il_raw_axis w (rw_align rt)).resolve_left
    (fun row => oe ((row e).mp (sym _ _ et)))
  have out : ¬ Aligned Q e f := by
    intro ef
    obtain ⟨_,_,m,ef'⟩ := (il_raw_axis w ef).resolve_left fo
    exact oc_quiet sym (rb_shift_back m) ef' q t rt et
  obtain ⟨v,tv⟩ := step.1.1 t
  have vo : ¬ SameRow Q v o := fun row => ((pmx_contact sym step q).2 _ _ tv).mp (sym _ _ et)
    o (.inr (il_miss w)) ((row o).mpr oo)
  have live {i u} (iu : M i u) (uo : SameRow Q u o) (io : SameRow Q i o) : False :=
    oe (sym _ _ ((pmx_row sym step.1 iu step.2.1 io o).mp ((uo o).mpr oo)))
  have spread {i j u v k} (iv : M i v) (vo : SameRow Q v o)
      (ju : M j u) (ik : Q i k) (jk : Q j k) : SameRow Q u o := by
    have ko : Radial Q k o := by
      right
      rintro ⟨s,ks,os⟩
      have kEq := il_alone w ((il_alone w os k).mp (sym _ _ ks))
      exact live iv vo (il_alone w ((kEq i).mp (sym _ _ ik)))
    have same := step.1.2.2 (fun z => z i (sym _ _ ik)) iv ju (rb_shift_meet sym ik jk)
    exact il_alone w (sym _ _ ((same _ ko).mp ((vo o).mpr oo)))
  obtain ⟨x,xo⟩ := step.1.2.1 o
  have idO : SameRow Q o o := fun _ => Iff.rfl
  have tx : Aligned Q t x :=
    rw_align (.inr fun ⟨k,tk,xk⟩ => vo (spread xo idO tv xk tk))
  have ex := total_aligned_flip ((p.1.2.2 pt x).mpr (total_aligned_flip tx))
  obtain ⟨_,_,l,px⟩ := (il_raw_axis w ex).resolve_left (live xo idO)
  obtain ⟨u,fu⟩ := step.1.1 f
  have uo : ¬ SameRow Q u o := fun row => out (total_aligned_flip ((p.1.2.2 pt f).mpr
    (rw_align (.inr fun ⟨k,fk,tk⟩ => vo (spread fu row tv fk tk)))))
  exact out (total_aligned_flip ((l.1.2.2 px f).mpr
    (rw_align (.inr fun ⟨k,fk,xk⟩ => uo (spread xo idO fu xk fk)))))

end

/-! ## InterCore -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {A B C H J P T U : X → X → Prop}
variable {p q r s g : X}

def dc_raw (Q : X → X → Prop) (e o f : X) (M D P : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rw_step Q e f M ∧ dc_grid Q e o P

def dc_at (Q : X → X → Prop) (e : X) :=
  ∃ o f M D P, dc_raw Q e o f M D P

/-- Criterion at the recovered unit. -/
def dc_closed (Q : X → X → Prop) (e o : X) (P : X → X → Prop) :=
  (∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j) ∧
  ∀ a, Aligned Q e a → SameRow Q a o ∨
    ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a ∧
      (Q a e → Chain H H a e) ∧ op_path P (Chain H H) (Chain J J) e a

def dc_marked (Q : X → X → Prop) (e o f : X) (M D P : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rw_step Q e f M ∧ dc_closed Q e o P

/-- A turn carrying f to the live reference guarantees that f is live.
    The earlier reflection and origin proofs apply verbatim. -/
theorem dc_live (w : dc_raw Q e o f M D P) : il_raw Q e o f M P := by
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩
  exact ⟨sym,m,oe,q,fun z => pmx_live sym step ((d.origin fe).mp z),s,g⟩

theorem dc_reflection (h : dc_at Q e) : ∀ H J, pmv_pair Q H J → sc_pair Q H J := by
  obtain ⟨o,f,M,D,P,w⟩ := h
  exact il_reflection (Q := Q) (e := e) ⟨o,f,M,P,dc_live w⟩

theorem dc_outside (w : dc_raw Q e o f M D P) : ¬ ∀ y, Aligned Q e y :=
  il_outside (dc_live w)

theorem dc_excluded (w : dc_raw Q e o f M D P) (p : sc_pair Q A B)
    (ea : A e a) : ¬ SameRow Q a o :=
  il_excluded (dc_live w) p ea

theorem dc_step (w : dc_raw Q e o f M D P) : pmx_step Q e o M :=
  il_step (dc_live w)

theorem dc_raw_axis (w : dc_raw Q e o f M D P) (ax : Aligned Q e a) :
    SameRow Q a o ∨ ∃ H J, sc_pair Q H J ∧ H e a :=
  il_raw_axis (dc_live w) ax

theorem dc_origin (w : dc_raw Q e o f M D P) : Origin Q o :=
  il_origin (dc_live w)

/-- Agreement at the mark forces agreement on every input row, and on
    every row read backwards through the respective partner. -/
theorem dc_faithful (w : dc_raw Q e o f M D P)
    (p : sc_pair Q A B) (q : sc_pair Q H J)
    (ea : A e a) (eb : H e b) (ab : SameRow Q a b) :
    (∀ x y u v, A x u → H y v → SameRow Q x y → SameRow Q u v) ∧
    (∀ x y z, B x z → J y z → SameRow Q x y) := by
  have g := w.2.2.2.2.2.2.2
  obtain ⟨C,m,sat⟩ := ge_saturate p
  have both := pmv_of (sc_join m (rb_shift_back q))
  have ee : Chain C (fun x y => H y x) e e := ⟨b,sat _ _ _ ea ab,eb⟩
  constructor
  · intro x y u v xu yv xy
    obtain ⟨t,tu⟩ := q.1.2.1 u
    have xt := rw_motion_fixed w.1 (dc_axes g) (dc_outside w) both ee
      (show Chain C (fun x y => H y x) x t from ⟨u,sat _ _ _ xu (fun _ => Iff.rfl),tu⟩)
    exact rw_pair_congr q tu yv (fun k => (xt k).symm.trans (xy k))
  intro x y z xz yz
  exact rw_motion_other w.1 (dc_axes g) (dc_outside w) both ee
    (show Chain B (fun x y => J y x) x y from ⟨z,xz,yz⟩)

/-- One chosen path at each destination forces the cyclic reading
    for every pair, even when distinct names give the same row. -/
theorem dc_cyclic (w : dc_raw Q e o f M D P) : phl_read Q e P := by
  intro A B p
  obtain ⟨a,ea⟩ := p.1.1 e
  have upgrade := dc_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩
  obtain ⟨⟨T,_,_,pt,_⟩,grid⟩ := w.2.2.2.2.2.2.2
  obtain ⟨H,J,i,m,ei,ia,b,c,d,z,be,bc,cz,da,dz⟩ :=
    (grid a (p.1.aligned ea)).resolve_left (dc_excluded w p ea)
  have fwd := upgrade _ _ pt
  have eq := dc_faithful w (upgrade _ _ (pmv_join m m)) p ⟨i,ei,ia⟩ ea (fun _ => Iff.rfl)
  obtain ⟨b',be'⟩ := p.2.1.2.1 e
  obtain ⟨d',da'⟩ := p.2.1.2.1 a
  obtain ⟨c',bc'⟩ := fwd.1.1 b'
  obtain ⟨u,cu⟩ := p.1.1 c'
  obtain ⟨v,dv⟩ := fwd.1.1 d'
  have zu := eq.1 _ _ _ _ cz cu (rw_pair_congr fwd bc bc' (eq.2 _ _ _ be be'))
  have zv := rw_pair_congr fwd dz dv (eq.2 _ _ _ da da')
  exact ⟨u,v,⟨c',⟨b',be',bc'⟩,cu⟩,⟨a,ea,d',da',dv⟩,fun k => (zu k).symm.trans (zv k)⟩

theorem dc_raw_exact (w : dc_raw Q e o f M D P) (p : pmv_pair Q H J) : sc_pair Q H J :=
  dc_reflection (Q := Q) (e := e) ⟨o,f,M,D,P,w⟩ _ _ p

theorem dc_raw_phase (w : dc_raw Q e o f M D P) : ∃ T, sc_pair Q P T := by
  obtain ⟨T,_,_,p,_⟩ := w.2.2.2.2.2.2.2.1
  exact ⟨T,dc_raw_exact w p⟩

/-- The cyclic reading at the mark extends to all rows. A path first
    through A, then backwards through B, then through P agrees with
    the path first backwards through B, then through P and A. -/
theorem dc_cross (w : dc_raw Q e o f M D P) (h : sc_pair Q A B)
    (xa : A x a) (ba : B b a) (bu : P b u) (cx : B c x) (cd : P c d) (dv : A d v) :
    SameRow Q u v := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  have r := sc_join (rb_shift_back (sc_swap w.1 h)) p
  obtain ⟨i,j,ei,ej,ij⟩ := dc_cyclic w A B h
  exact (dc_faithful w (sc_join h r) (sc_join r h) ej ei (am_rev ij)).1 x x u v
    ⟨a,xa,b,ba,bu⟩ ⟨d,⟨c,cx,cd⟩,dv⟩ am_refl

/-- Apply the same cyclic reading twice. Only the first motion is
    squared, while the reversed partner is used once. -/
theorem dc_outer (w : dc_raw Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (ba : B b a) (bu : P b u)
    (cx : B c x) (cd : P c d) (dv : Chain A A d v) : SameRow Q u v := by
  obtain ⟨y,xy,ya⟩ := xa
  obtain ⟨z,dz,zv⟩ := dv
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨t,ty⟩ := h.2.1.2.1 y
  obtain ⟨i,ti⟩ := p.1.1 t
  obtain ⟨j,ij⟩ := h.1.1 i
  have iz := dc_cross w h xy ty ti cx cd dz
  exact am_trans (dc_cross w h ya ba bu ty ti ij) (rw_pair_congr h ij zv iz)

/-- Compare with the cyclic reading of the square and cancel P and
    the reversed partner. The square commutes with the reversed partner. -/
theorem dc_middle (w : dc_raw Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (ba : B b a) (cx : B c x) (cd : Chain A A c d) :
    SameRow Q b d := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨i,ib⟩ := h.2.1.2.1 b
  obtain ⟨u,iu⟩ := p.1.1 i
  obtain ⟨j,jc⟩ := h.2.1.2.1 c
  obtain ⟨k,jk⟩ := p.1.1 j
  obtain ⟨v,kv⟩ := (sc_join h h).1.1 k
  obtain ⟨l,ld⟩ := h.2.1.2.1 d
  obtain ⟨r,lr⟩ := p.1.1 l
  have uv := dc_cross w (sc_join h h) xa ⟨b,ib,ba⟩ iu ⟨c,jc,cx⟩ jk kv
  have rv := dc_outer w h cd ld lr jc jk kv
  exact (ge_rows (sc_swap w.1 h) ib ld).mp
    ((ge_rows p iu lr).mpr (am_trans uv (am_rev rv)))

/-- The distinguished phase commutes with every square. -/
theorem dc_square (w : dc_raw Q e o f M D P) (h : sc_pair Q A B)
    (xa : Chain A A x a) (au : P a u) (xb : P x b) (bv : Chain A A b v) :
    SameRow Q u v := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨y,xy⟩ := h.2.1.1 x
  obtain ⟨c,yc⟩ := (sc_join h h).1.1 y
  obtain ⟨d,dc⟩ := h.2.1.2.1 c
  obtain ⟨t,dt⟩ := p.1.1 d
  have da := dc_middle w h yc dc xy xa
  exact am_trans (rw_pair_congr p au dt (am_rev da)) (dc_outer w h yc dc dt xy xb bv)

/-- The local square witnesses cover every motion up to agreement
    of all its values as rows. -/
theorem dc_raw_root (w : dc_raw Q e o f M D P) (h : sc_pair Q H J) :
    ∃ A B, sc_pair Q A B ∧
      ∀ x y z, H x y → Chain A A x z → SameRow Q y z := by
  obtain ⟨a,ea⟩ := h.1.1 e
  obtain ⟨A,B,i,p,ei,ia,_⟩ :=
    (w.2.2.2.2.2.2.2.2 a (h.1.aligned ea)).resolve_left (dc_excluded w h ea)
  have q := dc_raw_exact w p
  have r := dc_faithful w h (sc_join q q) ea ⟨i,ei,ia⟩ am_refl
  exact ⟨A,B,q,fun x y z xy xz => r.1 x x y z xy xz am_refl⟩

theorem dc_central (w : dc_raw Q e o f M D P) (h : sc_pair Q H J)
    (xa : H x a) (au : P a u) (xb : P x b) (bv : H b v) : SameRow Q u v := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨A,B,q,r⟩ := dc_raw_root w h
  obtain ⟨i,xi⟩ := (sc_join q q).1.1 x
  obtain ⟨j,ij⟩ := p.1.1 i
  obtain ⟨k,bk⟩ := (sc_join q q).1.1 b
  exact am_trans (rw_pair_congr p au ij (r x a i xa xi))
    (am_trans (dc_square w q xi ij xb bk) (am_rev (r b v k bv bk)))

/-- Every motion commutes up to rows with its reversed partner. -/
theorem dc_normal (w : dc_raw Q e o f M D P) (h : sc_pair Q H J)
    (xa : H x a) (ua : J u a) (bx : J b x) (bv : H b v) : SameRow Q u v := by
  obtain ⟨_,p⟩ := dc_raw_phase w
  obtain ⟨i,ui⟩ := p.1.1 u
  obtain ⟨j,bj⟩ := p.1.1 b
  obtain ⟨k,jk⟩ := h.1.1 j
  obtain ⟨l,vl⟩ := p.1.1 v
  have ik := dc_cross w h xa ua ui bx bj jk
  have lk := dc_central w h bv vl bj jk
  exact (ge_rows p ui vl).mpr (am_trans ik (am_rev lk))

/-- Incoming contact and its two-step motion, before choosing a unit. -/
theorem dc_incoming (w : dc_raw Q e o f M D P) :
    ∃ H J i k, sc_pair Q H J ∧ H e i ∧ H i k ∧ Q k e := by
  obtain ⟨k,ko⟩ := w.2.1.2.1 o
  have zero := dc_origin w
  obtain ⟨ke,h⟩ := (w.2.2.2.2.2.2.1 k o ko).resolve_left (fun ⟨t,_,ot⟩ => zero t ot)
  have ak := h.resolve_right (fun ⟨t,_,_,_,ot,_⟩ => zero t ot)
  obtain ⟨H,J,i,p,ei,ik,_⟩ :=
    (w.2.2.2.2.2.2.2.2 k ak).resolve_left (fun r => zero e ((r e).mp ke))
  exact ⟨H,J,i,k,dc_raw_exact w p,ei,ik,ke⟩

theorem dc_other (w : dc_raw Q e o f M D P) (t : sc_pair Q P T) (h : sc_pair Q H J)
    (xa : H x a) (ua : T u a) (bx : T b x) (bv : H b v) : SameRow Q u v := by
  have s := rb_shift_back (sc_swap w.1 h)
  obtain ⟨z,ez⟩ := s.1.1 e
  obtain ⟨r,zr⟩ := t.1.1 z
  obtain ⟨i,ei⟩ := t.1.1 e
  obtain ⟨k,ik⟩ := s.1.1 i
  have eq := dc_central w s ez zr ei ik
  have c := (dc_faithful w (sc_join s t) (sc_join t s) ⟨z,ez,zr⟩ ⟨i,ei,ik⟩ eq).2
  exact am_rev (c v u x ⟨b,bv,bx⟩ ⟨a,ua,xa⟩)

/-- A single enlargement by equal output rows serves every cyclic
    path and every new mark on the same orbit. -/
theorem dc_paths (w : dc_raw Q e o f M D P) (p : sc_pair Q H J) (ei : H e i) :
    ∃ U, (∃ T a b, pmv_pair Q U T ∧ U i a ∧ T b i ∧ ¬ SameRow Q a b) ∧
      ∀ A B a, sc_pair Q A B → A i a → op_path U A B i a := by
  obtain ⟨T,x,y,m,ex,ye,ne⟩ := w.2.2.2.2.2.2.2.1
  have t := dc_raw_exact w m
  obtain ⟨U,q,inc⟩ := ge_saturate t
  obtain ⟨a,ia⟩ := t.1.1 i
  obtain ⟨b,bi⟩ := t.2.1.2.1 i
  obtain ⟨c,xc⟩ := p.1.1 x
  obtain ⟨d,yd⟩ := p.1.1 y
  have ac := dc_central w p ei ia ex xc
  have bd := dc_other w t p ei bi ye yd
  refine ⟨U,⟨T,a,b,pmv_of q,inc _ _ _ ia am_refl,bi,fun row =>
    ne ((ge_rows p xc yd).mpr (am_trans (am_rev ac) (am_trans row bd)))⟩,?_⟩
  intro A B a s ia
  obtain ⟨l,li⟩ := s.2.1.2.1 i
  obtain ⟨r,lr⟩ := t.1.1 l
  obtain ⟨v,rv⟩ := s.1.1 r
  obtain ⟨k,ka⟩ := s.2.1.2.1 a
  obtain ⟨z,kz⟩ := t.1.1 k
  exact ⟨l,r,k,v,li,inc _ _ _ lr am_refl,rv,ka,inc _ _ _ kz (dc_cross w s ia ka kz li lr rv)⟩

/-- A two-step move from e to an axial contact determines its own
    intermediate mark. The companion moves the contact twice back
    to the original row. Commutation with the reversed companion
    then forces the period at the intermediate mark. -/
theorem dc_period (w : dc_raw Q e o f M D P)
    (p : sc_pair Q H J) (ei : H e i) (ik : H i k) (ke : Q k e)
    (t : sc_pair Q A B) (ia : A i a) (ai : Q a i) (ab : A a b) :
    SameRow Q b i := by
  have grid := w.2.2.2.2.2.2.2
  have q := sc_swap w.1 p
  obtain ⟨z,kz⟩ := q.1.1 k
  obtain ⟨u,zu⟩ := q.1.1 z
  have zi := (q.2.2 kz ei).mp ke
  have uk := (q.2.2 zu ik).mp zi
  have ek := w.1 _ _ ke
  have ri := p.1.aligned ei
  have rk := (p.1.2.2 ik e).mp ri
  have rz := (q.1.2.2 kz e).mp rk
  have ru := (q.1.2.2 zu e).mp rz
  have az := dc_touch grid ((t.1.2.2 ia e).mp ri) rz ai zi
  have ue := dc_touch grid ru (rw_align (.inl rfl)) uk ek
  obtain ⟨v,uv⟩ := p.1.1 u
  obtain ⟨r,rv⟩ := q.1.2.1 v
  obtain ⟨s,zs⟩ := p.1.1 z
  obtain ⟨l,sl⟩ := q.1.1 s
  have rs := dc_normal w p uv rv zu zs
  have vl := (ge_rows q rv sl).mp rs
  have vi := (ge_rows p uv ei).mp ue
  obtain ⟨x,xa⟩ := p.1.2.1 a
  obtain ⟨y,yz⟩ := p.1.2.1 z
  have same := (dc_faithful w (sc_join p t) (sc_join p (sc_join p q))
    ⟨i,ei,ia⟩ ⟨i,ei,k,ik,kz⟩ az).1
  have bl := same x y b l ⟨a,xa,ab⟩ ⟨z,yz,s,zs,sl⟩ ((ge_rows p xa yz).mpr az)
  exact fun d => (bl d).trans ((vl d).symm.trans (vi d))

end

/-! ## ReturnOrderBase -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e o a b x : X}

/-- A square taken inside the fixed part of the involution. -/
def ro_real_square (Q : X → X → Prop) (e o a : X) :=
  ∃ x, am_star Q e o x x ∧ am_mul Q e o x x a

/-- Strict comparison on the fixed axis will use nonzero squares. -/
def ro_positive (Q : X → X → Prop) (e o a : X) :=
  ro_real_square Q e o a ∧ ¬ SameRow Q a o

def ro_less (Q : X → X → Prop) (e o a b : X) :=
  ∃ x, ro_positive Q e o x ∧ IntrinsicSum Q a x b

end

/-! ## UnitCore -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a i j x y u v : X}
variable {D : X → X → Prop}
variable {M : X → X → Prop}
variable {H J P T : X → X → Prop}

/-- Delete the period test. All subsequent arguments in this module
    use only this weaker hypothesis. These are the period-independent
    steps of the earlier row reflection and centrality arguments. -/
def un_grid (Q : X → X → Prop) (e o : X) (D P : X → X → Prop) :=
  (∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j) ∧
  ∀ a, Aligned Q e a → SameRow Q a o ∨
    ∃ H J i u v, pmv_pair Q H J ∧ H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧
      op_path P (Chain H H) (Chain J J) e a

def un_marked (Q : X → X → Prop) (e o f : X) (M D P : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_map Q M ∧ M o e ∧
    sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rw_step Q e f M ∧ un_grid Q e o D P

def un_at (Q : X → X → Prop) (e : X) :=
  ∃ o f M D P, un_marked Q e o f M D P

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

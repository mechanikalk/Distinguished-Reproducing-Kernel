import NativeSeedCubeEquivalent

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## ReturnPolarityMove -/
section
variable {X : Type} {Q : X → X → Prop}
variable {b d h x y t : X}
variable {D : X → X → Prop}
variable {R : X → X → Prop}

theorem po_move_quiet (d : Equivalent Q R) : sx_quiet Q x y ↔ sx_quiet R x y :=
  ⟨fun h t rt yt => h t ((d.radial _ _).mpr rt) ((d _ _).mpr yt),
    fun h t rt yt => h t ((d.radial _ _).mp rt) ((d _ _).mp yt)⟩

theorem po_move_bridge (d : Equivalent Q R) (b : Bridge Q Q D) : Bridge R R D :=
  ⟨b.left,b.right,fun xy uv => (d _ _).symm.trans ((b.edge xy uv).trans (d _ _))⟩

end

/-! ## SymmetryTrackEdges -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {e o a b h k x y z w u v : X}

/-- A two-label auxiliary relation. The only recorded facts are
    incidence and the absence of an entire row. -/
def sx_edges (Q : X → X → Prop) (e o x y z : X) :=
  (Q x y ∧ z=o) ∨ (Origin Q x ∧ z=e)

theorem sx_graph (sym : ∀ x y, Q x y → Q y x) (ho : Origin Q o)
    (ne : ¬ Origin Q e) : Equivalent Q (Links (sx_edges Q e o)) := by
  have step {a b : X} (ed : KernelEdges (sx_edges Q e o) a b) : Q a b := by
    obtain ⟨z,w,h,k⟩ := ed
    rcases h with ⟨hit,_⟩|⟨_,rfl⟩
    · exact hit
    rcases k o with ⟨off,_⟩|⟨bad,_⟩
    · exact (ho _ (sym _ _ off)).elim
    exact (ne bad).elim
  intro x y
  exact ⟨fun hit => .inl ⟨o,e,.inl ⟨hit,rfl⟩,fun _ => .inr ⟨ho,rfl⟩⟩,
    fun edge => edge.elim step (fun h => sym _ _ (step h))⟩

theorem sx_rows (edge : Q x y ↔ Q u v) (zero : Origin Q x ↔ Origin Q u) (z : X) :
    sx_edges Q e o x y z ↔ sx_edges Q e o u v z :=
  or_congr (and_congr edge Iff.rfl) (and_congr zero Iff.rfl)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeSeedLinesGrid -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop} {T : X → X → X → Prop}
variable {k x y z u v t : X}

/-- A translation may be undone at the level of the probe tests.
No associativity or group law is specified. -/
structure Reversible (Q : X → X → Prop) (T : X → X → X → Prop) : Prop extends ProbeSum Q T where
  onto : ∀ x z, ∃ y, T x y z
  back : ∀ {k x y z u v}, ¬ Origin Q k → T x y z → T x u v → Same Q k z v → Same Q k y u

theorem flip (h : Same Q k x y) : Same Q k y x := fun t ht => (h t ht).symm

theorem link (h : Same Q k x y) (g : Same Q k y z) : Same Q k x z :=
  fun t ht => (h t ht).trans (g t ht)

theorem ident : Same Q k x x := fun _ _ => Iff.rfl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## NativeStateSymmetryCalculate -/
section
variable {X : Type} {Q P D : X → X → Prop} {A : X → X → X → Prop}
variable {o x y z u v w : X}

theorem push_probe (d : Bridge Q P D) (h : ProbeSum Q A) :
    ProbeSum P (fun u v w => ∃ x y z, D x u ∧ D y v ∧ D z w ∧ A x y z) := by
  constructor
  · intro u v
    obtain ⟨x,dx⟩ := d.right u
    obtain ⟨y,dy⟩ := d.right v
    obtain ⟨z,k⟩ := h.total x y
    obtain ⟨w,dz⟩ := d.left z
    exact ⟨w,x,y,z,dx,dy,dz,k⟩
  · intro a ha u
    obtain ⟨o,m⟩ := d.right a
    obtain ⟨x,k⟩ := d.right u
    obtain ⟨l,r⟩ := h.zero ((d.origin m).mpr ha) x
    exact ⟨⟨o,x,x,m,k,k,l⟩,x,o,x,k,m,k,r⟩
  · rintro k _ _ _ _ _ _ nk s t ⟨_,_,_,dx,dy,dz,l⟩ ⟨_,_,_,du,dv,dw,r⟩
    obtain ⟨_,a⟩ := d.right k
    exact d.same a dz dw (h.compatible (fun ho => nk ((d.origin a).mp ho))
      (d.flip.same a dx du s) (d.flip.same a dy dv t) l r)

theorem push_sum (d : Bridge Q P D) (dx : D x u) (dy : D y v) (dz : D z w)
    (h : IntrinsicSum Q x y z) : IntrinsicSum P u v w := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,push_probe d a,x,y,z,dx,dy,dz,b⟩

end

/-! ## NativeStateSymmetryOrbit -/
section
open Seed
variable {X : Type} {Q P : X → X → Prop}
variable {k x y z b c t l : X}
variable {U : X → X → Prop}
variable {M D : X → X → Prop}

theorem compose_bridge (d : Bridge Q P D) (c : Bridge P U M) :
    Bridge Q U (fun x z => ∃ y, D x y ∧ M y z) := by
  constructor
  · intro x
    obtain ⟨y,t⟩ := d.left x
    obtain ⟨z,k⟩ := c.left y
    exact ⟨z,y,t,k⟩
  · intro z
    obtain ⟨y,t⟩ := c.right z
    obtain ⟨x,k⟩ := d.right y
    exact ⟨x,y,k,t⟩
  · rintro _ _ _ _ ⟨_,t,k⟩ ⟨_,l,b⟩
    exact (d.edge t l).trans (c.edge k b)

end

/-! ## NativeStateSymmetryGroup -/
section
variable {X : Type} {Q P U D M : X → X → Prop}
variable {x y z : X}

def Chain (D M : X → X → Prop) (x z : X) := ∃ y, D x y ∧ M y z

theorem bridge_chain (d : Bridge Q P D) (m : Bridge P U M) : Bridge Q U (Chain D M) :=
  compose_bridge d m

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed

/-! ## NativeGenerationProbesCore -/
section
variable {X : Type} {Q D : X → X → Prop}
variable {x y t : X}

def ProbeHit (Q D : X → X → Prop) (x y : X) := ∃ t, D y t ∧ Q x t

end

/-! ## NativeGenerationShiftCore -/
section
open NativeIncidencePlane (Origin Same)
variable {X : Type} {Q M N A B : X → X → Prop}
variable {o a b c d x y z k l u v w : X}

structure Parallel (Q M : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, M x y
  onto : ∀ y, ∃ x, M x y
  compare : ∀ {k x y u v}, ¬ Origin Q k → M x u → M y v →
    (Same Q k x y ↔ Same Q k u v)

structure Slide (Q : X → X → Prop) (k : X) (M : X → X → Prop) : Prop
    extends Parallel Q M where
  along : ∀ {x y}, M x y → Same Q k x y

def Slides (Q : X → X → Prop) :=
  ∀ k, ¬ Origin Q k → ∀ x y, Same Q k x y → ∃ M, Slide Q k M ∧ M x y

def Separates (Q : X → X → Prop) (k l : X) :=
  ∀ {x y}, Same Q k x y → Same Q l x y → SameRow Q x y

def Crossing (Q : X → X → Prop) (k l : X) :=
  ∀ x y, ∃ z, Same Q k x z ∧ Same Q l z y

def Four (Q : X → X → Prop) :=
  ∃ a b c d, ¬ Origin Q a ∧ ¬ Origin Q b ∧ ¬ Origin Q c ∧ ¬ Origin Q d ∧
    Crossing Q a b ∧ Crossing Q c d ∧
    Separates Q a c ∧ Separates Q a d ∧ Separates Q b c ∧ Separates Q b d

private def Chain (M N : X → X → Prop) (x y : X) := ∃ z, M x z ∧ N z y

private theorem parallel_chain (m : Parallel Q M) (n : Parallel Q N) :
    Parallel Q (Chain M N) := by
  constructor
  · intro x
    obtain ⟨y,my⟩ := m.total x
    obtain ⟨z,nz⟩ := n.total y
    exact ⟨z,y,my,nz⟩
  · intro z
    obtain ⟨y,ny⟩ := n.onto z
    obtain ⟨x,mx⟩ := m.onto y
    exact ⟨x,y,mx,ny⟩
  · rintro k x y u v nk ⟨a,ma,na⟩ ⟨b,mb,nb⟩
    exact (m.compare nk ma mb).trans (n.compare nk na nb)

private def Commutes (Q M N : X → X → Prop) :=
  ∀ {k x y z u v}, ¬ Origin Q k → M x y → N x z → N y u → M z v → Same Q k u v

private theorem commute (m : Slide Q a M) (n : Slide Q b N)
    (ha : ¬ Origin Q a) (hb : ¬ Origin Q b) (s : Separates Q a b) : Commutes Q M N := by
  intro k x y z u v _ xy xz yu zv
  have h := (n.compare ha xz yu).mp (m.along xy)
  have g := (m.compare hb xy zv).mp (n.along xz)
  exact fun t _ => s (link (flip h) (m.along zv)) (link (flip (n.along yu)) g) t

private theorem swap (c : Commutes Q M N) : Commutes Q N M :=
  fun nk xy xz yu zv => flip (c nk xz xy zv yu)

private theorem combine (n : Parallel Q N) (p : Parallel Q A)
    (g : Commutes Q M A) (h : Commutes Q N A) : Commutes Q (Chain M N) A := by
  rintro k x y z u v nk ⟨t,mt,nt⟩ az au ⟨w,mw,nw⟩
  obtain ⟨r,ar⟩ := p.total t
  obtain ⟨s,ns⟩ := n.total r
  exact link (h nk nt ar au ns) ((n.compare nk ns nw).mp (g nk mt az ar mw))

private def Route (Q : X → X → Prop) (a b : X) (M : X → X → Prop) :=
  ∃ A B, Slide Q a A ∧ Slide Q b B ∧ M = Chain A B

private theorem route_parallel (m : Route Q a b M) : Parallel Q M := by
  obtain ⟨_,_,p,q,rfl⟩ := m
  exact parallel_chain p.toParallel q.toParallel

private theorem route_id (Q : X → X → Prop) (a b : X) :
    ∃ M, Route Q a b M ∧ ∀ x, M x x := by
  have g (k : X) : Slide Q k Eq := by
    refine ⟨⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩,?_⟩
    · rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl
    · rintro _ _ rfl
      exact ident
  exact ⟨_,⟨Eq,Eq,g a,g b,rfl⟩,fun x => ⟨x,rfl,rfl⟩⟩

private theorem route_exists (s : Slides Q) (ha : ¬ Origin Q a)
    (hb : ¬ Origin Q b) (p : Crossing Q a b) (x y : X) : ∃ M, Route Q a b M ∧ M x y := by
  obtain ⟨z,ax,by'⟩ := p x y
  obtain ⟨A,sa,ma⟩ := s a ha _ _ ax
  obtain ⟨B,sb,mb⟩ := s b hb _ _ by'
  exact ⟨_,⟨A,B,sa,sb,rfl⟩,z,ma,mb⟩

private theorem route_commute (ha : ¬ Origin Q a) (hb : ¬ Origin Q b)
    (hc : ¬ Origin Q c) (hd : ¬ Origin Q d)
    (ac : Separates Q a c) (ad : Separates Q a d) (bc : Separates Q b c)
    (bd : Separates Q b d) (m : Route Q a b M) (n : Route Q c d N) : Commutes Q M N := by
  have p := route_parallel m
  obtain ⟨_,_,u,v,rfl⟩ := m
  obtain ⟨_,_,w,t,rfl⟩ := n
  intro k x y z u₁ v₁
  exact swap (combine t.toParallel p
    (swap (combine v.toParallel w.toParallel (commute u w ha hc ac) (commute v w hb hc bc)))
    (swap (combine v.toParallel t.toParallel (commute u t ha hd ad) (commute v t hb hd bd))))

/-- The left input calibrates a two-step motion at an origin.
The right input is moved by the same correspondence. -/
def ShiftSum (Q : X → X → Prop) (a b x y z : X) :=
  ∃ o M, Origin Q o ∧ Route Q a b M ∧ M o x ∧ M y z

private theorem generated (s : Slides Q) (ho : Origin Q o)
    (ha : ¬ Origin Q a) (hb : ¬ Origin Q b) (hc : ¬ Origin Q c) (hd : ¬ Origin Q d)
    (ab : Crossing Q a b) (cd : Crossing Q c d)
    (ac : Separates Q a c) (ad : Separates Q a d) (bc : Separates Q b c)
    (bd : Separates Q b d) : Reversible Q (ShiftSum Q a b) := by
  have route := route_exists s ha hb ab
  have compatible {k x u y v z w} (nk : ¬ Origin Q k)
      (sx : Same Q k x u) (sy : Same Q k y v)
      (hz : ShiftSum Q a b x y z) (hw : ShiftSum Q a b u v w) : Same Q k z w := by
    obtain ⟨j,M,hj,m,mx,mz⟩ := hz
    obtain ⟨l,A,hl,r,ru,rw⟩ := hw
    obtain ⟨N,n,nv⟩ := route_exists s hc hd cd j v
    obtain ⟨t,mt⟩ := (route_parallel m).total v
    obtain ⟨p,np⟩ := (route_parallel n).total x
    obtain ⟨q,nq⟩ := (route_parallel n).total u
    obtain ⟨v',nv'⟩ := (route_parallel n).total l
    obtain ⟨w',rw'⟩ := (route_parallel r).total v'
    have jl : Same Q k j l :=
      fun a _ => ⟨fun hit => False.elim (hj a hit),fun hit => False.elim (hl a hit)⟩
    have ww := ((route_parallel r).compare nk rw rw').mp
      (((route_parallel n).compare nk nv nv').mp jl)
    exact link (((route_parallel m).compare nk mz mt).mp sy)
      (link (flip (route_commute ha hb hc hd ac ad bc bd m n nk mx nv np mt))
       (link (((route_parallel n).compare nk np nq).mp sx)
        (link (route_commute ha hb hc hd ac ad bc bd r n nk ru nv' nq rw') (flip ww))))
  refine ⟨⟨?_,?_,compatible⟩,?_,?_⟩
  · intro x y
    obtain ⟨M,m,mx⟩ := route o x
    obtain ⟨z,mz⟩ := (route_parallel m).total y
    exact ⟨z,o,M,ho,m,mx,mz⟩
  · intro u hu x
    obtain ⟨M,m,mx⟩ := route u x
    obtain ⟨N,n,id'⟩ := route_id Q a b
    exact ⟨⟨u,N,hu,n,id' _,id' _⟩,u,M,hu,m,mx,mx⟩
  · intro x z
    obtain ⟨M,m,mx⟩ := route o x
    obtain ⟨y,my⟩ := (route_parallel m).onto z
    exact ⟨y,o,M,ho,m,mx,my⟩
  · rintro k x y z u v nk ⟨j,M,hj,m,mx,mz⟩ hv same
    obtain ⟨w,mw⟩ := (route_parallel m).total u
    exact ((route_parallel m).compare nk mz mw).mpr
      (link same (compatible nk ident ident hv ⟨j,M,hj,m,mx,mw⟩))

theorem reversible_of_origin (p : ∃ o, Origin Q o) (slides : Slides Q) (four : Four Q) :
    ∃ T, Reversible Q T := by
  obtain ⟨o,ho⟩ := p
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,cd,ac,ad,bc,bd⟩ := four
  exact ⟨_,generated slides ho ha hb hc hd ab cd ac ad bc bd⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation

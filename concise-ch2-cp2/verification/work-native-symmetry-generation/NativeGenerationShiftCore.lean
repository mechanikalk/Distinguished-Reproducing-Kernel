import NativeDirectionDual

/-! Separate motions along comparison classes suffice to generate a sum.
Two independent probes force their motions to commute up to incidence rows.
No comparison of motions is postulated. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same AddPoint)
variable {X : Type} {Q M N A B : X → X → Prop}
variable {e f o a b c d x y z k l u v w : X}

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

theorem reversible (p : Seed.Incidence Q e f) (slides : Slides Q) (four : Four Q) :
    ∃ T, Reversible Q T :=
  reversible_of_origin p.origin slides four

theorem movements (p : Seed.Incidence Q e f) (slides : Slides Q) (four : Four Q)
    (dilations : ∀ a, Radial Q e a → ∃ D, Dilation Q D ∧ D e a) : Movements Q e :=
  ⟨reversible p slides four,dilations⟩

#print axioms Slides
#print axioms Four
#print axioms reversible_of_origin
#print axioms reversible
#print axioms movements
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation

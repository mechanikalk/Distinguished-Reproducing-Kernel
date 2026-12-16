import ReturnLocalBase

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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- Pull every radial test back along the same correspondence. -/
theorem lm_push_pair (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (p : lm_pair Q M N) :
    lm_pair R (ir_push T M) (ir_push T N) := by
  refine ⟨⟨ir_total d p.1.1,ir_onto d p.1.2⟩,⟨ir_total d p.2.1.1,ir_onto d p.2.1.2⟩,?_⟩
  rintro _ _ _ _ ⟨x,u,xa,uc,m⟩ ⟨y,v,yb,vd,n⟩ U V r
  have s := ir_push_sym d sy
  exact (ir_hit d.flip s r xa yb).trans
    ((p.2.2 m n _ _ (ir_pair d.flip r)).trans (ir_hit d.flip s r uc vd).symm)

/-- Every image in the relation gives the same alignment test. -/
theorem lm_carry_aligned (p : lm_pair Q M N) (mx : M x u) (fix : pj_fixes Q M x) :
    Aligned Q x u := by
  obtain ⟨v,mv,w,r,wv⟩ := fix
  refine ⟨w,r,?_⟩
  intro t
  obtain ⟨y,ny⟩ := p.2.1.2 t
  have test {i} (mi : M x i) : Q x y ↔ Q i t :=
    (identity_probe _ _).symm.trans ((p.2.2 mi ny _ _ (sc_refl Q)).trans (identity_probe _ _))
  exact (wv t).trans ((test mv).symm.trans (test mx))

theorem lm_carry_fix (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (p : lm_pair Q M N)
    (xx : T x x') : pj_fixes Q M x ↔ pj_fixes R (ir_push T M) x' := by
  obtain ⟨u,m⟩ := p.1.1 x
  obtain ⟨u',uu⟩ := d.left u
  have r : ir_push T M x' u' := ⟨x,u,xx,uu,m⟩
  exact ⟨fun f => ⟨u',r,(ir_aligned d xx uu).mp (lm_carry_aligned p m f)⟩,
    fun f => ⟨u,m,(ir_aligned d xx uu).mpr (lm_carry_aligned (lm_push_pair d sy p) r f)⟩⟩

theorem lm_carry_moves (d : Bridge Q R T) (p : lm_moves Q M) : lm_moves R (ir_push T M) := by
  obtain ⟨x,y,m,n⟩ := p
  obtain ⟨x',xx⟩ := d.left x
  obtain ⟨y',yy⟩ := d.left y
  exact ⟨x',y',⟨x,y,xx,yy,m⟩,fun a => n ((ir_aligned d xx yy).mpr a)⟩

theorem lm_carry_support (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (ee : T e E)
    (h : lm_support Q e) : lm_support R E := by
  obtain ⟨M,N,p,fix,mv,keep⟩ := h
  refine ⟨_,_,lm_push_pair d sy p,(lm_carry_fix d sy p ee).mp fix,lm_carry_moves d mv,?_⟩
  intro x' q
  obtain ⟨x,xx⟩ := d.right x'
  exact (lm_carry_fix d sy p xx).mp (keep x (ir_quiet d.flip ee xx q))

theorem lm_support_map (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (ee : T e E) :
    lm_support Q e ↔ lm_support R E :=
  ⟨lm_carry_support d sy ee,lm_carry_support d.flip (ir_push_sym d sy) ee⟩

theorem lm_carry_bound (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (ee : T e E)
    (h : lm_bound Q e) : lm_bound R E := by
  intro M N p fix mv x' y' fx fy nx ny
  obtain ⟨x,xx⟩ := d.right x'
  obtain ⟨y,yy⟩ := d.right y'
  have s := ir_push_sym d sy
  apply (ir_aligned d xx yy).mp
  exact h _ _ (lm_push_pair d.flip s p) ((lm_carry_fix d.flip s p ee).mp fix)
    (lm_carry_moves d.flip mv) x y ((lm_carry_fix d.flip s p xx).mp fx)
    ((lm_carry_fix d.flip s p yy).mp fy) (fun a => nx ((ir_aligned d ee xx).mp a))
    (fun a => ny ((ir_aligned d ee yy).mp a))

theorem lm_bound_map (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (ee : T e E) :
    lm_bound Q e ↔ lm_bound R E :=
  ⟨lm_carry_bound d sy ee,lm_carry_bound d.flip (ir_push_sym d sy) ee⟩

theorem lm_carry_mobile (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (ee : T e E)
    (h : lm_mobile Q e) : lm_mobile R E := by
  intro M N p no
  have s := ir_push_sym d sy
  obtain ⟨x,y,nx,⟨a,b,ax,bv,m⟩,r⟩ := h _ _ (lm_push_pair d.flip s p)
    (fun f => no ((lm_carry_fix d.flip s p ee).mpr f))
  exact ⟨a,b,fun z => nx ((d.origin ax).mpr z),m,(ir_aligned d ax bv).mp r⟩

theorem lm_mobile_map (d : Bridge Q R T) (sy : ∀ x y, Q x y → Q y x) (ee : T e E) :
    lm_mobile Q e ↔ lm_mobile R E :=
  ⟨lm_carry_mobile d sy ee,lm_carry_mobile d.flip (ir_push_sym d sy) ee⟩

/-- The target must separate labels only on its reference axis. -/
theorem lm_carry_axis (d : Bridge Q R T) (ee : T e E) (oo : T o O)
    (p : DistinctAxis R E) (a : pj_axis Q e o) : pj_axis R E O := by
  intro t r
  obtain ⟨x,xt,_,rx⟩ := d.flip.ray ee r
  rcases a x rx with eq|⟨⟨M,N,m,u⟩,_⟩
  · subst x
    exact .inl (p r (d.same_row oo xt)).symm
  exact .inr ⟨⟨_,_,ir_pair d m,e,x,ee,xt,u⟩,fun b row => p r (fun k => (row k).symm)⟩

theorem lm_carry_step (d : Bridge Q R T) (ee : T e E) (oo : T o O) (m : tr_step Q e o M) :
    tr_step R E O (ir_push T M) := by
  obtain ⟨p,u,⟨f,x,y,q,xy,xf,yf⟩,test⟩ := m
  obtain ⟨f',ff⟩ := d.left f
  obtain ⟨x',xx⟩ := d.left x
  obtain ⟨y',yy⟩ := d.left y
  refine ⟨ir_parallel d p,⟨o,e,oo,ee,u⟩,⟨f',x',y',ir_quiet d ee ff q,⟨x,y,xx,yy,xy⟩,
    (d.edge xx ff).mp xf,(d.edge yy ff).mp yf⟩,?_⟩
  rintro _ _ ⟨a,b,aa,bb,v⟩
  rcases test a b v with h|⟨t,rt,bt⟩
  · exact .inl ((d.edge aa ee).mp h)
  obtain ⟨t',tt,_,r⟩ := d.ray ee rt
  exact .inr ⟨t',r,(d.edge bb tt).mp bt⟩

theorem lm_carry_base (d : Bridge Q R T) (ee : T e E) (oo : T o O)
    (p : DistinctAxis R E) (h : lm_base Q e o) : lm_base R E O := by
  obtain ⟨sy,z,⟨_,m⟩,turn,ax⟩ := h
  exact ⟨ir_push_sym d sy,(d.origin oo).mp z,⟨_,lm_carry_step d ee oo m⟩,
    ir_orientation d sy ee turn,lm_carry_axis d ee oo p ax⟩

theorem lm_carry_law (d : Bridge Q R T) (ee : T e E) (oo : T o O)
    (p : DistinctAxis R E) (h : lm_law Q e o) : lm_law R E O :=
  ⟨lm_carry_base d ee oo p h.1,(lm_support_map d h.1.1 ee).mp h.2.1,
    (lm_bound_map d h.1.1 ee).mp h.2.2.1,(lm_mobile_map d h.1.1 ee).mp h.2.2.2⟩

#print axioms lm_push_pair
#print axioms lm_carry_aligned
#print axioms lm_carry_fix
#print axioms lm_carry_moves
#print axioms lm_carry_support
#print axioms lm_support_map
#print axioms lm_carry_bound
#print axioms lm_bound_map
#print axioms lm_carry_mobile
#print axioms lm_mobile_map
#print axioms lm_carry_axis
#print axioms lm_carry_step
#print axioms lm_carry_base
#print axioms lm_carry_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

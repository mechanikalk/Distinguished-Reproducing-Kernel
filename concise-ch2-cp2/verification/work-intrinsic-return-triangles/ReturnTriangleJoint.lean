import ReturnTriangleRadius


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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

theorem tg_reverse (s : Start Q e f o) (b : Bool)
    (a : Projective.form Q e b x y z) (k : Projective.star Q e z w) :
    Projective.form Q e b y x w := by
  have p := s.1.spine
  obtain ⟨_,_,r,_⟩ := form_value p b y x
  exact (adjoint_unique p (form_hermitian p a r)
    ((conjugate_iff p s.from_contact).mp ((projective_star_iff p).mp k))) ▸ r

theorem tg_product (s : Start Q e f o) (b : Bool)
    (l : tg_side Q e true o x o u) (r : tg_side Q e true o y o v)
    (same : tg_side Q e b x y u v) :
    ∃ a b₁ c d t, Projective.form Q e b x y a ∧ Projective.form Q e b y x b₁ ∧
      Projective.form Q e b u v c ∧ Projective.form Q e b v u d ∧
      Times Q e f a b₁ t ∧ Times Q e f c d t := by
  have p := s.1.spine
  obtain ⟨w,⟨_,d,dn,j,inv,a,fx,b₁,star,t,mul,last,_⟩,
    ⟨_,d₁,dn₁,j₁,inv₁,c,fu,d₂,star₁,t₁,mul₁,last₁,_⟩⟩ := same
  obtain ⟨_,_,_,onlyOne⟩ := denom_value p b u v
  have eq := (onlyOne _ ((tg_same_denom s b l r _).mp dn)).trans (onlyOne _ dn₁).symm
  subst d₁
  have times := p.incidence.projective_times p.moves
  have nz := live_factors p inv p.unit
  have ij := p.cancel_right nz.1 (cx_ab s ((times _ _ _).mp inv))
    (cx_ab s ((times _ _ _).mp inv₁))
  subst j₁
  have et := p.cancel_right nz.2 ((times _ _ _).mp last) ((times _ _ _).mp last₁)
  subst t₁
  exact ⟨a,b₁,c,d₂,t,fx,tg_reverse s b fx star,fu,tg_reverse s b fu star₁,
    (times _ _ _).mp mul,(times _ _ _).mp mul₁⟩

/-- Two compact radii and the two signed edge measurements
    determine the ordered pairing up to one common reversal. -/
theorem tg_joint (s : Start Q e f o)
    (l : tg_side Q e true o x o u) (r : tg_side Q e true o y o v)
    (pos : tg_side Q e true x y u v) (neg : tg_side Q e false x y u v)
    (xy : Projective.pairing Q e x y a) (yx : Projective.pairing Q e y x b)
    (uv : Projective.pairing Q e u v c) (vu : Projective.pairing Q e v u d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have p := s.1.spine
  obtain ⟨_,_,_,_,_,fa,fb,fc,fd,pp,qq⟩ := tg_product s true l r pos
  obtain ⟨_,_,_,_,_,ga,gb,gc,gd,mm,nn⟩ := tg_product s false l r neg
  exact nx_resolve p (cx_ab s) pp mm qq nn (nx_plus p xy fa) (nx_plus p yx fb)
    (nx_minus p xy ga) (nx_minus p yx gb) (nx_plus p uv fc) (nx_plus p vu fd)
    (nx_minus p uv gc) (nx_minus p vu gd)

theorem tg_labels (h : rf_law Q e o) (obs : rf_observe Q e K L)
    (l : tg_side Q e true o x o u) (r : tg_side Q e true o y o v)
    (pos : tg_side Q e true x y u v) (neg : tg_side Q e false x y u v) :
    ((∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z)) ∨
    ((∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z)) := by
  obtain ⟨_,s⟩ := ev_forward (rf_forward h).1
  have p := s.1.spine
  obtain ⟨k,m⟩ := (rf_seen (rf_forward h).1).mp obs
  obtain ⟨_,_,xy,_⟩ := pair_value p x y
  obtain ⟨_,_,yx,_⟩ := pair_value p y x
  obtain ⟨_,_,uv,_⟩ := pair_value p u v
  obtain ⟨_,_,vu,_⟩ := pair_value p v u
  rcases tg_joint s l r pos neg xy yx uv vu with g|g
  · have hit := (probe_equal p xy uv).mpr g.1
    exact .inl ⟨dual_probes p true k _ _ _ _ hit,dual_probes p false m _ _ _ _ hit⟩
  have hit := (probe_equal p xy vu).mpr g.1
  exact .inr ⟨dual_probes p true k _ _ _ _ hit,dual_probes p false m _ _ _ _ hit⟩

#print axioms tg_reverse
#print axioms tg_product
#print axioms tg_joint
#print axioms tg_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

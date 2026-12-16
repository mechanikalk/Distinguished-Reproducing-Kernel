import ReturnFrameFlip
import ReturnFrameSquare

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

/-- Replacing incidence by a pointwise equivalent predicate transports
the same step, trial bridges, walks and isolating columns. -/
theorem cf_move_turns (r : Equivalent Q P) (t : co_turns Q e o) : co_turns P e o := by
  obtain ⟨turn,f,D,q,d,fe,trial⟩ := t
  refine ⟨?_,f,D,(po_move_quiet r).mp q,po_move_bridge r d,fe,?_⟩
  · intro x
    obtain ⟨y,A,h,xy,ey⟩ := turn x
    exact ⟨y,A,po_move_bridge r h,xy,(aligned_change r _ _).mp ey⟩
  intro a ra
  rcases trial a ((r.radial _ _).mpr ra) with eq|⟨H,J,S,k,h,w,sa,ak,pin,c⟩
  · exact .inl eq
  obtain ⟨T,b,eq⟩ := po_move_walk r w
  obtain ⟨x,y,z,u,l,v,yu,zu⟩ := c
  exact .inr ⟨H,J,T,k,po_move_pair r h,b,(eq _).mp sa,(r _ _).mp ak,
    fun i bi ik => pin i ((eq i).mpr bi) ((r _ _).mpr ik),x,y,z,u,l,v,(r _ _).mp yu,(r _ _).mp zu⟩

theorem cf_move_step (r : Equivalent Q P) (s : ex_shift Q e o M) :
    ex_shift P e o M := by
  refine ⟨parallel_under r s.1,s.2.1,?_⟩
  intro x y xy
  exact (s.2.2 _ _ xy).imp (r _ _).mp fun ⟨a,ra,ya⟩ => ⟨a,(r.radial _ _).mp ra,(r _ _).mp ya⟩

theorem cf_move_base (r : Equivalent Q P) (h : uc_base Q e o M) : uc_base P e o M :=
  ⟨fun _ _ p => (r _ _).mp (h.1 _ _ ((r _ _).mpr p)),cf_move_step r h.2.1,
    fun _ rx => h.2.2.1 _ ((r.radial _ _).mpr rx),cf_move_turns r h.2.2.2⟩

theorem cf_of_base (h : uc_base Q e o M) : cf_seed Q e o M :=
  cf_seed_of h.1 h.2.1 (uc_stage h).2.1 h.2.2.2

/-- At a calibrated reference, the old displacement is the translation
defined by the recovered addition. -/
theorem cf_translation (h : uc_base Q e o M) (xy : M x y) (xz : IntrinsicSum Q e x z) :
    SameRow Q y z := by
  have g := cf_of_base h
  have law := cf_addition g
  have live := ex_live_e h.1 h.2.1
  obtain ⟨p,oe,_⟩ := cf_translate g live
  obtain ⟨_,_,⟨f,u,v,q,uv,uf,vf⟩,_⟩ := uc_step h
  obtain ⟨w,wv⟩ := p.onto v
  have nf : ¬ Origin Q f := fun z => z _ (h.1 _ _ uf)
  have quiet := co_reverse (uc_stage h) nf q
  have zero : Same Q f o e :=
    fun t rt => ⟨fun a => (law.origin t a).elim,fun a => (quiet t rt a).elim⟩
  have wf := (law.reversible.compatible nf zero ident
    (law.reversible.zero law.origin w).1 wv f (.inl rfl)).mpr vf
  exact cf_rigid_contact g h.2.1.1 p h.2.1.2.1 oe uv wv uf wf xy xz

theorem cf_calibrated (h : uc_base Q e o M) : po_flip Q o e e := by
  have g := cf_of_base h
  obtain ⟨a,ea⟩ := (cf_neg_parallel g).1.total e
  obtain ⟨z,az⟩ := h.2.1.1.total a
  have row := cf_translation h az ea
  have ae := (h.2.1.2.2 _ _ az).resolve_right
    (fun ⟨t,_,zt⟩ => (cf_empty g).1 _ ((row _).mp zt))
  exact ⟨a,ea,h.1 _ _ ae⟩

/-- An involutive line symmetry either fixes all rows or realizes
the derived additive inverse on all rows. -/
theorem cf_sign (g : cf_seed Q e o M) (d : sc_pair Q D U)
    (sq : ∀ x y z, D x y → D y z → SameRow Q x z) :
    (∀ {x y}, D x y → SameRow Q x y) ∨
    (∀ {x y}, D x y → po_neg Q o x y) := by
  have law := cf_addition g
  have live := ex_live_e g.1 g.2.1
  obtain ⟨p,oo⟩ := cf_pair g d
  obtain ⟨a,ea⟩ := p.total e
  obtain ⟨b,ab⟩ := p.total a
  have be : b=e := ((g.2.2.1.2 e (.inl rfl)).resolve_left
    (fun eq => live (eq.symm ▸ law.origin))).2 b (sq _ _ _ ea ab)
  subst b
  obtain ⟨s,t⟩ := law.reversible.total e a
  rcases (cf_classify g s).2 with eq|⟨k,sk⟩
  · subst s
    right
    intro x y xy
    obtain ⟨z,xz⟩ := (cf_neg_parallel g).1.total x
    obtain ⟨k,ek⟩ := ((cf_classify g e).2).resolve_left (fun eq => live (eq.symm ▸ law.origin))
    have same := cf_rigid_contact g p (cf_neg_parallel g).1 oo (cf_neg_parallel g).2
      ea (show po_neg Q o e a from t) ek ek xy xz
    obtain ⟨w,xw⟩ := law.reversible.total x y
    have wz : Origin Q w := by
      intro i wi
      have ni : ¬ Origin Q i := fun h => h _ (g.1 _ _ wi)
      have row := law.reversible.compatible ni ident (fun j _ => same j) xw xz
      exact law.origin i ((row i (.inl rfl)).mp wi)
    exact ((cf_empty g).2 w |>.mp wz) ▸ xw
  obtain ⟨u,su⟩ := p.total s
  have row := law.comm t (cf_linear g d ea ab su t)
  exact .inl fun xy => cf_centred g p oo (fun z => z k sk) su row xy

#print axioms cf_move_turns
#print axioms cf_move_step
#print axioms cf_move_base
#print axioms cf_of_base
#print axioms cf_translation
#print axioms cf_calibrated
#print axioms cf_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ExtendScale

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

open NativeIncidenceDiagram (IntegerTerm PointNear)

/- The sample for test n has denominator 32(n+1). The public test
   compares its squared norm with 1/(n+1), giving room for three
   displacements, each with squared norm at most 1/(32(n+1)). -/
def refined (n : Nat) :=
  let twice := fun k : Nat => k.succ+k
  twice (twice (twice (twice (twice n))))

theorem threshold (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i) (g : Basis.Run Q e i U x)
    {C : Nat → GaussianCode} (ind : Flow.Indexed Q e f i C U)
    {n : Nat} (num : Numeral Q e f n k) (rad : Radius Q e k a) :
    let check := PointNear Q e f (C (refined n)) ⟨0,0,0⟩ n
    (check → ∃ u v, Ball Q e o u a ∧ Ball Q e u v a ∧ Ball Q e v x a) ∧
    (¬check → ∃ b, Positive Q e b ∧ ¬Bound Q e f x b) := by
  intro check
  have mk := (Basis.mark_iff_numeral h _).mpr ⟨_,num⟩
  have pa := radius_positive m mk rad
  obtain ⟨j,step,inv⟩ := rad
  have nj : Numeral Q e f n.succ j := ⟨k,num,(m.panel.plus_iff _ _ _).mp step⟩
  obtain ⟨_,_,mn,ph,ha,ih⟩ := double_mark h p m nj pa ((m.panel.inverse_iff _ _).mp inv)
  obtain ⟨_,_,pn,pq,qh,iq⟩ := double_mark h p m mn ph ih
  obtain ⟨_,_,rn,pr,rq,ir⟩ := double_mark h p m pn pq iq
  obtain ⟨_,_,sn,ps,sr,is'⟩ := double_mark h p m rn pr ir
  obtain ⟨l,t,tn,pt,ts,it⟩ := double_mark h p m sn ps is'
  change Numeral Q e f (refined n).succ l at tn
  obtain ⟨w,nw,wl⟩ := tn
  have mw := (Basis.mark_iff_numeral h _).mpr ⟨_,nw⟩
  have rt : Radius Q e w t :=
    ⟨_,(m.panel.plus_iff _ _ _).mpr wl,(m.panel.inverse_iff _ _).mpr it⟩
  obtain ⟨u,wu⟩ := map_live_term g.2 mw
  obtain ⟨b,v,rb,uv,vx⟩ := intersection_of_end m g.1.2.1 g.2 g.1.2.2 w mw u wu
  obtain rfl := radius_unique m mw rt rb
  have chk : check ↔ Flow.Near Q e u o j :=
    Basis.view_near h (Basis.sound h ((ind nw _).mp wu))
      (Basis.sound h (Basis.Encoding.zero h p.origin)) nj
  constructor
  · intro small
    have widen {y z : X} (a₁ : Ball Q e y z t) : Ball Q e y z a :=
      radius_extend m (pos_rep m ph) ha (radius_extend m (pos_rep m pq) qh
        (radius_extend m (pos_rep m pr) rq (radius_extend m (pos_rep m ps) sr
          (radius_extend m (pos_rep m pt) ts a₁))))
    exact ⟨u,v,ball_reverse m pa (radius_near m mk step inv (chk.mp small)),widen uv,widen vx⟩
  intro large
  refine ⟨_,pt,fun bx => large (chk.mpr ?_)⟩
  obtain ⟨_,_,_,_,out⟩ := g.1.1
  obtain ⟨_,_,val⟩ := (out w u).mp wu
  have pair := site_ratio_pair m h.turning (site_iff_expr.mpr ⟨_,val⟩)
  exact near_zero h p anc m pair (sixteen_step m pt ts sr rq qh bx uv vx)
    ph ha ((m.panel.inverse_iff _ _).mp inv)

/- One stream of Boolean tests is obtained uniformly from the existing
   printout. There is no selection of a sequence of witnesses. -/
theorem visit_bits (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i) (sep : Continuity.Separated Q e f)
    (visit : Basis.Visits Q e i x) :
    ∃ bits : Nat → Bool, ((∀ n, bits n=false) ↔ Origin Q x) ∧
      ((∃ n, bits n=true) ↔ ∃ b, Positive Q e b ∧ ¬ Bound Q e f x b) := by
  obtain ⟨U,run⟩ := visit
  obtain ⟨C,ind⟩ := Basis.stream_of_trace h run.1.1
  obtain ⟨bits,test⟩ := decidable_thresholds h (fun n => C (refined n))
  have close {n k a} (num : Numeral Q e f n k) (rad : Radius Q e k a) (v : bits n=false) :=
    (threshold h p anc m run ind num rad).1 ((test n).mp v)
  have far {n} (v : bits n=true) : ∃ b, Positive Q e b ∧ ¬ Bound Q e f x b := by
    obtain ⟨k,num⟩ := h.number n
    obtain ⟨_,rad,_⟩ := radius_exists m ((Basis.mark_iff_numeral h _).mpr ⟨_,num⟩)
    exact (threshold h p anc m run ind num rad).2 fun u =>
      Bool.noConfusion (v.symm.trans ((test n).mpr u))
  refine ⟨bits,⟨?_,?_⟩,⟨fun ⟨_,v⟩ => far v,?_⟩⟩
  · intro all
    apply sep
    intro b pb
    obtain ⟨_,pt,chain⟩ := close_three m pb
    obtain ⟨k,a,mk,rad,inside⟩ := radius_cofinal m pt
    obtain ⟨n,num⟩ := (Basis.mark_iff_numeral h _).mp mk
    obtain ⟨_,_,ou,uv,vx⟩ := close num rad (all n)
    exact (still_ball m p.origin pb).mp (chain (zero_axis p.origin) (inside ou) (inside uv) (inside vx))
  · intro zero n
    cases v : bits n with
    | false => rfl
    | true =>
      obtain ⟨_,pb,bad⟩ := far v
      exact False.elim (bad (bound_zero m zero pb))
  rintro ⟨_,pb,bad⟩
  obtain ⟨_,pt,chain⟩ := close_three m pb
  obtain ⟨k,a,mk,rad,inside⟩ := radius_cofinal m pt
  obtain ⟨n,num⟩ := (Basis.mark_iff_numeral h _).mp mk
  refine ⟨n,?_⟩
  cases v : bits n with
  | true => rfl
  | false =>
    obtain ⟨_,_,ou,uv,vx⟩ := close num rad v
    exact False.elim (bad ((still_ball m p.origin pb).mp
      (chain (zero_axis p.origin) (inside ou) (inside uv) (inside vx))))

#print axioms refined
#print axioms threshold
#print axioms visit_bits
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

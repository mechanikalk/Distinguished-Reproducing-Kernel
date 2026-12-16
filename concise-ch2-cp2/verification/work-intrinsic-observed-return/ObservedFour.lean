import ObservedOperators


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

local notation "Rc" => polar_code_carrier (Links K) e
local notation "V" => (Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "eqc" => polar_code_eq
local notation "neg" => polar_code_neg

local notation "W" => (Rc × Rc × Rc)

/-- Reading the last spatial column as zero gives zero in the
    other order too. This is the only off-diagonal transfer needed. -/
theorem ob_last (r : ReturnsAt K e f o) (d : W)
    (h : eqc d.2.2 (Z r.spine)) :
    eqc (joint_positive r.spine (Z r.spine,Z r.spine,E) d) (Z r.spine) := by
  let p := r.spine
  let R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,add0,_⟩ := polar_code_laws r
  have zs := R.trans (polar_code_conj p h) (joint_zeros p).1
  have tail := R.trans (polar_code_prod p (R.refl E) zs) (joint_mul_zero p E).1
  have mid := R.trans (polar_code_sum p (joint_mul_zero p (polar_code_star p d.2.1)).2 tail)
    (add0 (Z p))
  exact R.trans (polar_code_sum p (joint_mul_zero p (polar_code_star p d.1)).2 mid) (add0 (Z p))

/-- A positive-form comparison determines the output coordinate
    against any already identified column. -/
theorem ob_compare (r : ReturnsAt K e f o) (c : Bool) {x a y b : W} {v : V}
    (pos : eqc (joint_positive r.spine a y)
      (cond c (neg r.spine (joint_positive r.spine x b)) (joint_positive r.spine x b)))
    (same : ordered_eq3 b (joint_generator r.spine c v y)) :
    eqc (joint_positive r.spine a y)
      (joint_positive r.spine (joint_generator r.spine c v x) y) := by
  have R := polar_code_equivalence (Links K) e
  have eq := (joint_congr r.spine ((ordered_triple (Links K) e).refl x) same).1
  refine R.trans pos (R.trans ?_ (R.symm (joint_realize r c v x y).1))
  cases c
  · exact eq
  · exact polar_code_opposite r.spine eq

/-- Only four readings of the indefinite form are needed. The
    remaining tests use the positive form at three fixed columns.
    There is no linearity, totality or functionality assumption. -/
theorem ob_four (r : ReturnsAt K e f o) (c : Bool) {D : W → W → Prop} {b d j : W}
    (base : D (E,Z r.spine,Z r.spine) b)
    (left : D (Z r.spine,E,Z r.spine) d)
    (right : D (Z r.spine,Z r.spine,E) j) :
    let p := r.spine
    let z := Z p
    let T := (E,z,z)
    let U := (z,E,z)
    let F := (z,z,E)
    let P := joint_positive p
    let N := joint_negative p
    let pos := fun x a y w => eqc (P a y) (cond c (neg p (P x w)) (P x w))
    let hyp := fun x a y w => eqc (N a y) (cond c (N x w) (neg p (N x w)))
    ((∀ x a, D x a → pos x a T b ∧ pos x a U d ∧ pos x a F j) ∧
      hyp T b T b ∧ hyp U d U d ∧ hyp U d F j ∧ hyp F j F j) ↔
    (∀ x a, D x a → ordered_eq3 a (joint_generator p c b.2 x)) ∧
      ∀ x a y w, D x a → D y w → joint_read p c x a y w := by
  intro p z T U F P N pos hyp
  constructor
  · rintro ⟨read,tt,uu,uf,ff⟩
    have R := polar_code_equivalence (Links K) e
    have A := ordered_pair (Links K) e
    have W3 := ordered_triple (Links K) e
    let G := joint_generator p c b.2
    have t0 := joint_clash r (c:=c) (x:=T) (a:=b) (y:=T) (b:=b)
      ⟨(read _ _ base).1,tt⟩ (.inl (joint_time r b))
    have nz : ordered_eq3 b (z,b.2) := ⟨R.trans (R.symm (joint_axes r b).1) t0,A.refl b.2⟩
    have pin : ordered_eq3 b (G T) := W3.trans nz (W3.symm (joint_at_base r c b.2))
    have top (x a : W) (xa : D x a) : eqc a.1 (G x).1 :=
      R.trans (R.symm (joint_axes r a).1)
        (R.trans (ob_compare r c (x:=x) (a:=a) (y:=T) (b:=b) (v:=b.2)
          (read _ _ xa).1 pin) (joint_axes r (G x)).1)
    have diag (u v : V) (a g : W) (hp : pos (z,u) a (z,v) g)
        (hn : hyp (z,u) a (z,v) g) : eqc (P a (z,v)) z :=
      joint_clash r (c:=c) (x:=(z,u)) (y:=(z,v)) (a:=a) (b:=g) ⟨hp,hn⟩
        (.inr ⟨(joint_spatial r a v).1,(joint_spatial r g u).2⟩)
    have dl := diag (E,z) (E,z) d d (read _ _ left).2.1 uu
    have dr := diag (E,z) (z,E) d j (read _ _ left).2.2 uf
    have jr := diag (z,E) (z,E) j j (read _ _ right).2.2 ff
    have u0 := R.trans (R.symm (joint_axes r d).2.1) dl
    have f0 := R.trans (R.symm (joint_axes r d).2.2) dr
    have jl : eqc (P j U) z := by
      have flip := ob_last r d f0
      refine R.trans (read _ _ right).2.1 ?_
      cases c
      · exact flip
      · exact R.trans (polar_code_opposite p flip) (joint_zeros p).2.1
    have first : ordered_eq3 d (G U) :=
      ⟨top _ _ left,A.trans ⟨u0,f0⟩ (A.symm (joint_at_space r c b.2 (E,z)))⟩
    have last : ordered_eq3 j (G F) := ⟨top _ _ right,A.trans
      ⟨R.trans (R.symm (joint_axes r j).2.1) jl,R.trans (R.symm (joint_axes r j).2.2) jr⟩
      (A.symm (joint_at_space r c b.2 (z,E)))⟩
    have graph (x a : W) (xa : D x a) : ordered_eq3 a (G x) := by
      have u := ob_compare r c (x:=x) (a:=a) (y:=U) (b:=d) (v:=b.2) (read _ _ xa).2.1 first
      have v := ob_compare r c (x:=x) (a:=a) (y:=F) (b:=j) (v:=b.2) (read _ _ xa).2.2 last
      obtain ⟨_,s,t⟩ := joint_axes r a
      obtain ⟨_,i,k⟩ := joint_axes r (G x)
      exact ⟨top _ _ xa,R.trans (R.symm s) (R.trans u i),R.trans (R.symm t) (R.trans v k)⟩
    exact ⟨graph,fun _ _ _ _ xa yw => joint_all_pairs r (c:=c) (v:=b.2) graph xa yw⟩
  rintro ⟨_,all⟩
  exact ⟨fun _ _ xa => ⟨(all _ _ _ _ xa base).1,(all _ _ _ _ xa left).1,
      (all _ _ _ _ xa right).1⟩,(all _ _ _ _ base base).2,(all _ _ _ _ left left).2,
      (all _ _ _ _ left right).2,(all _ _ _ _ right right).2⟩

#print axioms ob_last
#print axioms ob_compare
#print axioms ob_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

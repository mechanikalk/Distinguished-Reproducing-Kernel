import PolarCodeBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw Rows
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

variable {A B C T U V : polar_code_carrier Q e}

/-- The original intercept, now a function to the scalar carrier.
    The two geometric point inputs need no scalar representation. -/
def polar_code_cut (p : Spine Q e f o) (x y : X) (T B : polar_code_carrier Q e) : polar_code_carrier Q e :=
  ⟨fun d => ∃ t b, T.val t ∧ B.val b ∧ Intercept Q e f o x y t b d,by
    obtain ⟨t,rt,tt,onlyT⟩ := T.property
    obtain ⟨b,rb,bb,onlyB⟩ := B.property
    obtain ⟨d,rd,hit,one⟩ := rows_cut_total p x y rt rb
    refine ⟨d,rd,⟨t,b,tt,bb,hit⟩,?_⟩
    rintro u ⟨v,w,tv,bw,get⟩
    obtain rfl := onlyT v tv
    obtain rfl := onlyB w bw
    exact one u get⟩

theorem polar_code_cut_read (p : Spine Q e f o) (x y : X) (tt : T.val t) (bb : B.val b) :
    (polar_code_cut p x y T B).val d ↔ Intercept Q e f o x y t b d := by
  refine ⟨?_,fun h => ⟨t,b,tt,bb,h⟩⟩
  rintro ⟨v,w,tv,bw,get⟩
  obtain rfl := polar_code_unique tt tv
  obtain rfl := polar_code_unique bb bw
  exact get

/-- The same operation with all arguments coded. -/
def polar_code_gate (p : Spine Q e f o) (U V T B : polar_code_carrier Q e) : polar_code_carrier Q e :=
  polar_code_bind U (fun x => polar_code_bind V (fun y => polar_code_cut p x y T B))

theorem polar_code_gate_read (p : Spine Q e f o)
    (ux : U.val x) (vy : V.val y) (tt : T.val t) (bb : B.val b) :
    (polar_code_gate p U V T B).val d ↔ Intercept Q e f o x y t b d := by
  exact (polar_code_bind_read ux (fun r => polar_code_bind V (fun s => polar_code_cut p r s T B))).trans
    ((polar_code_bind_read vy (fun s => polar_code_cut p x s T B)).trans
      (polar_code_cut_read p x y tt bb))

theorem polar_code_gate_respects (p : Spine Q e f o) {U' V' T' B' : polar_code_carrier Q e}
    (eu : polar_code_eq U U') (ev : polar_code_eq V V')
    (et : polar_code_eq T T') (eb : polar_code_eq B B') :
    polar_code_eq (polar_code_gate p U V T B) (polar_code_gate p U' V' T' B') := by
  obtain ⟨_,u1,u2⟩ := eu
  obtain ⟨_,v1,v2⟩ := ev
  obtain ⟨_,t1,t2⟩ := et
  obtain ⟨_,b1,b2⟩ := eb
  exact polar_code_ext.mpr (fun _ => (polar_code_gate_read p u1 v1 t1 b1).trans
    (polar_code_gate_read p u2 v2 t2 b2).symm)

def polar_code_zero (p : Spine Q e f o) : polar_code_carrier Q e := polar_code_of o (zero_axis p.origin)

def polar_code_one (Q : X → X → Prop) (e : X) : polar_code_carrier Q e := polar_code_of e (.inl rfl)

theorem polar_code_zero_read (p : Spine Q e f o) : (polar_code_zero p).val o := rfl

theorem polar_code_one_read (Q : X → X → Prop) (e : X) : (polar_code_one Q e).val e := rfl

def polar_code_gram (p : Spine Q e f o) (x y : X) : polar_code_carrier Q e :=
  polar_code_cut p x y (polar_code_zero p) (polar_code_one Q e)

theorem polar_code_gram_read (p : Spine Q e f o) (x y : X) :
    (polar_code_gram p x y).val d ↔ Projective.pairing Q e x y d :=
  (polar_code_cut_read p x y (polar_code_zero_read p) (polar_code_one_read Q e)).trans (rows_cut_pair p)

#print axioms polar_code_cut
#print axioms polar_code_cut_read
#print axioms polar_code_gate
#print axioms polar_code_gate_read
#print axioms polar_code_gate_respects
#print axioms polar_code_zero
#print axioms polar_code_one
#print axioms polar_code_zero_read
#print axioms polar_code_one_read
#print axioms polar_code_gram
#print axioms polar_code_gram_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode

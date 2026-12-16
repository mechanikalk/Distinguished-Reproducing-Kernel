import ScriptOrder

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Concise.NativeIncidenceDiagram
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Numeral Plus Times Difference Opposite Conjugate)
open _root_.Concise.NativeIncidenceDiagram.PencilMoves (zero_axis product_axis)
open Seed Flow
variable {X : Type} {Q : X → X → Prop} {e f i : X}

/- The bounds and the interleaved root construction of NativeFlow
   apply to printed codes before imposing any selected point streams. -/
open Seed.Root Flow.Bounds
variable {c d : GaussianCode} {n k : Nat}

theorem near_pair (h : Basis.Basic Q e f i) (c d : GaussianCode) (n : Nat) :
    PointNear Q e f c d n ↔
    let p := offset c.re d.re c.den.succ d.den.succ
    let q := offset c.im d.im c.den.succ d.den.succ
    let t := c.den.succ*d.den.succ
    (direct p+direct q)*n.succ < t*t + (crossed p+crossed q)*n.succ := by
  let s := IntegerTerm.mul (.denominator c) (.denominator d)
  have ds : integer_pair s=(c.den.succ*d.den.succ,0) :=
    read_product (u:=c.den.succ) (v:=d.den.succ) rfl rfl
  have sq := read_product ds ds
  have lhs := weighted (offset_pair c.re d.re c d) (offset_pair c.im d.im c d) n
  unfold PointNear
  dsimp only
  have compare {u : IntegerTerm} {a b : Nat} (left : integer_pair u = (a,b)) :
      (integer_pair (.sub (.mul s s) u)).2 < (integer_pair (.sub (.mul s s) u)).1 ↔
      a < (c.den.succ*d.den.succ)*(c.den.succ*d.den.succ)+b := by
    change (integer_pair (.mul s s)).2+(integer_pair u).1 <
      (integer_pair (.mul s s)).1+(integer_pair u).2 ↔ _
    rw [sq,left]
    change 0+a < _ ↔ _
    rw [Nat.zero_add]
  exact (basic_less h _ _).trans (compare lhs)

theorem star_near (h : Basis.Basic Q e f i) (a : PointNear Q e f c d n) :
    PointNear Q e f (starCode c) (starCode d) n := by
  have r := (near_pair h _ _ _).mp a
  apply (near_pair h _ _ _).mpr
  have pd (z : Nat × Nat) : direct (z.2,z.1) = direct z := Nat.add_comm _ _
  have pc (z : Nat × Nat) : crossed (z.2,z.1) = crossed z := Nat.add_comm _ _
  dsimp only [starCode]
  rw [Bounds.flip,pd,pc]
  exact r

theorem axial_speed (h : Basis.Basic Q e f i) (a : PointNear Q e f c d n) (k : Nat)
    (speed : k*k ≤ n.succ) :
    Close (mag c.re) c.den.succ (mag d.re) d.den.succ k ∧
    Close (mag c.im) c.den.succ (mag d.im) d.den.succ k := by
  have pos := Nat.mul_pos (Nat.succ_pos c.den) (Nat.succ_pos d.den)
  have g := (near_pair h c d n).mp a
  dsimp only at g
  refine ⟨Bounds.unsigned pos (Bounds.restrict g) speed,?_⟩
  rw [Nat.add_comm,Nat.add_comm (Bounds.crossed _)] at g
  exact Bounds.unsigned pos (Bounds.restrict g) speed

theorem code_bounded (h : Basis.Basic Q e f i) {C : Nat → GaussianCode} (rapid : RapidCode Q e f C)
    (r : Nat) : Bounded (C r) (cap (C 0)) := by
  have both := axial_speed h (rapid 0 r 0 (Nat.zero_le _) (Nat.zero_le _)) 1 (Nat.le_refl _)
  have pos := Nat.succ_pos (C 0).den
  exact ⟨axis_cap pos both.1 (Nat.add_le_add_left (Nat.le_add_right _ _) _),
    axis_cap pos both.2 (Nat.add_le_add_left (Nat.le_add_left _ _) _)⟩

theorem norm_close (h : Basis.Basic Q e f i) {M : Nat} (bc : Bounded c M) (bd : Bounded d M)
    (a : PointNear Q e f c d n) (speed : precision M k * precision M k ≤ n.succ) :
    Close (size c) (den c) (size d) (den d) k := by
  obtain ⟨x,y⟩ := axial_speed h a _ speed
  have pc := Nat.succ_pos c.den
  have pd := Nat.succ_pos d.den
  have first := coordinate pc pd bc.1 bd.1 x
  have second := coordinate pc pd bc.2 bd.2 y
  unfold Close size den
  rw [distribute,distribute (mag d.re*mag d.re)]
  exact together first second

theorem norm_speed (h : Basis.Basic Q e f i) {C : Nat → GaussianCode} (rapid : RapidCode Q e f C) :
    ∃ F, Modulus (fun n => size (C n)) (fun n => den (C n)) F := by
  let speed := Bounds.precision (Bounds.cap (C 0))
  refine ⟨fun k => speed k * speed k, ?_⟩
  intro k r s hr hs
  exact norm_close h (code_bounded h rapid r) (code_bounded h rapid s)
    (rapid _ r s hr hs) (Nat.le_succ _)

theorem read_less (h : Basis.Basic Q e f i) {s t : IntegerTerm} {u v q : Nat}
    (hs : integer_pair s=(u,v)) (ht : integer_pair t=(q,0))
    (l : u < q+v) : IntegerTerm.Less Q e f s t := by
  apply (basic_less h s t).mpr
  change (integer_pair t).2+(integer_pair s).1 < (integer_pair t).1+(integer_pair s).2
  rw [hs,ht]
  change 0+u < q+v
  rw [Nat.zero_add]
  exact l

theorem near_real (h : Basis.Basic Q e f i) {a b d u n : Nat}
    (pd : 0 < d) (pu : 0 < u)
    (ab : a*u*n.succ < d*u + b*d*n.succ)
    (ba : b*d*n.succ < d*u + a*u*n.succ) :
    PointNear Q e f (realCode a d) (realCode b u) n := by
  have dd := read_den a pd
  have du := read_den b pu
  have x := read_diff
    (read_product (s:=.lit (.ofNat a)) (u:=a) rfl du)
    (read_product (s:=.lit (.ofNat b)) (u:=b) rfl dd)
  have y := read_diff
    (read_product (s:=.lit (.ofNat 0)) (u:=0) rfl du)
    (read_product (s:=.lit (.ofNat 0)) (u:=0) rfl dd)
  rw [Nat.zero_mul, Nat.zero_mul] at y
  have q := read_product dd du
  exact read_less h (read_left n (read_square x) (read_square y))
    (read_product q q) (two_way ab ba)

open Flow.Moving
variable {A D F : Nat → Nat} (pos : ∀ n, 0 < D n) (ge : ∀ n, D n ≤ A n)

theorem interleaved (h : Basis.Basic Q e f i) (speed : Modulus A D F) :
    RapidCode Q e f (sample pos ge F) := by
  intro n r s hr hs
  obtain ⟨j,a,l,ha,ea⟩ := belongs pos ge F r
  obtain ⟨k,b,t,hb,eb⟩ := belongs pos ge F s
  rw [ea,eb]
  let x := window pos ge F j
  let y := window pos ge F k
  have nj := Nat.le_trans hr l
  have nk := Nat.le_trans hs t
  have pj := past F nj
  have pk := past F nk
  apply near_real h x.positive y.positive
  · exact x.near y (pos _) (ge _) (speed _ _ _ pj pk) ha.2 hb.1 nj nk
  · rw [Nat.mul_comm x.den y.den]
    exact y.near x (pos _) (ge _) (speed _ _ _ pk pj) hb.2 ha.1 nk nj

#print axioms near_pair
#print axioms star_near
#print axioms axial_speed
#print axioms code_bounded
#print axioms norm_close
#print axioms norm_speed
#print axioms read_less
#print axioms near_real
#print axioms interleaved
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit

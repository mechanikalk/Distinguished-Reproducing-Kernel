import Init.Prelude
import Init.Data.Nat.Basic
import SignedMirror

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}
variable {I : Type} {Y Z' : I → X × X}

/-- The invariant of an unoriented pair uses both readings. -/
def hs_paired (Q : X → X → Prop) (e o : X) (sign : Bool) (A B : X × X) (r : X) :=
  ∃ i j, hs_form Q e o sign A B i ∧ hs_form Q e o sign B A j ∧ am_mul Q e o i j r

theorem hs_paired_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (ha : Aligned Q e A.1) (hb : Aligned Q e B.1) :
    ∃ r, hs_paired Q e o sign A B r := by
  obtain ⟨i,ab⟩ := hs_total w sign ha hb A.2 B.2
  obtain ⟨j,ba⟩ := hs_total w sign hb ha B.2 A.2
  obtain ⟨r,ij,_⟩ := am_total w (hs_axis w ab) j
  exact ⟨r,i,j,ab,ba,ij⟩

theorem hs_paired_norm (w : rw_marked Q e o f M D P) :
    hs_paired Q e o sign A B r ↔
    ∃ i j, hs_form Q e o sign A B i ∧ am_star Q e o i j ∧ am_mul Q e o i j r := by
  constructor
  · rintro ⟨i,j,ab,ba,ij⟩
    exact ⟨i,j,ab,hs_adjoint w ab ba,ij⟩
  rintro ⟨i,j,ab,h,ij⟩
  exact ⟨i,j,ab,hs_swap w ab h,ij⟩

theorem hs_reversed_product (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (au : R A U) (bv : R B V) :
    hs_paired Q e o sign A B r ↔ hs_paired Q e o sign U V r := by
  constructor
  · rintro ⟨i,j,ab,ba,ij⟩
    exact ⟨j,i,(law bv au j).mp ba,(law au bv i).mp ab,aq_comm w ij (hs_axis w ba)⟩
  rintro ⟨i,j,uv,vu,ij⟩
  exact ⟨j,i,(law au bv j).mpr vu,(law bv au i).mpr uv,aq_comm w ij (hs_axis w vu)⟩

theorem hs_reversed_domain (law : hs_reversal Q e o sign R) (au : R A U) (bv : R B V) :
    ((¬ hs_form Q e o sign A A o) ∧ ¬ hs_form Q e o sign B B o) ↔
    ((¬ hs_form Q e o sign U U o) ∧ ¬ hs_form Q e o sign V V o) :=
  ⟨fun h => ⟨fun g => h.1 ((law au au o).mpr g),fun g => h.2 ((law bv bv o).mpr g)⟩,
   fun h => ⟨fun g => h.1 ((law au au o).mp g),fun g => h.2 ((law bv bv o).mp g)⟩⟩

theorem hs_reversed_read (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (au : R A U) (bv : R B V) :
    hs_read Q e o sign A.1 A.2 B.1 B.2 q t ↔ hs_read Q e o sign U.1 U.2 V.1 V.2 q t := by
  constructor
  · rintro ⟨i,j,c,d,r,s,aa,bb,ab,ba,ij,cd,n,div,sum⟩
    exact ⟨i,j,d,c,r,s,(law au au i).mp aa,(law bv bv j).mp bb,
      (law bv au d).mp ba,(law au bv c).mp ab,ij,aq_comm w cd (hs_axis w ba),n,div,sum⟩
  rintro ⟨i,j,c,d,r,s,uu,vv,uv,vu,ij,cd,n,div,sum⟩
  exact ⟨i,j,d,c,r,s,(law au au i).mpr uu,(law bv bv j).mpr vv,
    (law au bv d).mpr vu,(law bv au c).mpr uv,ij,aq_comm w cd (hs_axis w vu),n,div,sum⟩

/-- A packet is admissible if every entry names the required row.
    The very same functions can witness both sides of a reversal. -/
def hs_packet (Q : X → X → Prop) (e o : X) (sign : Bool)
    (Y : I → X × X) (diag : I → X) (prod : I → I → X) :=
  (∀ i, hs_form Q e o sign (Y i) (Y i) (diag i)) ∧
  ∀ i j, hs_paired Q e o sign (Y i) (Y j) (prod i j)

theorem hs_packet_iff (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (move : ∀ i, R (Y i) (Z' i))
    (diag : I → X) (prod : I → I → X) :
    hs_packet Q e o sign Y diag prod ↔ hs_packet Q e o sign Z' diag prod :=
  ⟨fun h => ⟨fun i => (law (move i) (move i) _).mp (h.1 i),
    fun i j => (hs_reversed_product w law (move i) (move j)).mp (h.2 i j)⟩,
   fun h => ⟨fun i => (law (move i) (move i) _).mpr (h.1 i),
    fun i j => (hs_reversed_product w law (move i) (move j)).mpr (h.2 i j)⟩⟩

/-- Assemble finite families by induction, keeping all witnesses in Prop. -/
theorem hs_finite {n : Nat} {S : Type} (test : Fin n → S → Prop)
    (each : ∀ i, ∃ s, test i s) : ∃ values : Fin n → S, ∀ i, test i (values i) := by
  induction n with
  | zero =>
    have empty (i : Fin 0) : False := Nat.not_lt_zero i.val i.isLt
    exact ⟨fun i => (empty i).elim,fun i => (empty i).elim⟩
  | succ n ih =>
    let next : Fin n → Fin (n+1) := fun i => ⟨i.val.succ,Nat.succ_le_succ i.isLt⟩
    obtain ⟨s,first⟩ := each ⟨0,Nat.zero_lt_succ n⟩
    obtain ⟨rest,others⟩ := ih (fun i => test (next i)) (fun i => each (next i))
    let values : Fin (n+1) → S := fun i =>
      Nat.casesOn (motive := fun k => k < n+1 → S) i.val
        (fun _ => s) (fun k h => rest ⟨k,Nat.lt_of_succ_lt_succ h⟩) i.isLt
    refine ⟨values,?_⟩
    rintro ⟨k,h⟩
    cases k with
    | zero => exact first
    | succ k => exact others ⟨k,Nat.lt_of_succ_lt_succ h⟩

theorem hs_packet_total (w : rw_marked Q e o f M D P) (sign : Bool)
    {n : Nat} (points : Fin n → X × X) (valid : ∀ i, Aligned Q e (points i).1) :
    ∃ diag prod, hs_packet Q e o sign points diag prod := by
  obtain ⟨diag,hd⟩ := hs_finite (fun i => hs_form Q e o sign (points i) (points i))
    (fun i => hs_total w sign (valid i) (valid i) (points i).2 (points i).2)
  obtain ⟨prod,hp⟩ := hs_finite
    (fun i (row : Fin n → X) => ∀ j, hs_paired Q e o sign (points i) (points j) (row j))
    (fun i => hs_finite (fun j => hs_paired Q e o sign (points i) (points j))
      (fun j => hs_paired_total w sign (valid i) (valid j)))
  exact ⟨diag,prod,hd,hp⟩

/-- No requirement on how the fixed expression uses the two arrays.
    Equality is literal here because the inputs are the same names. -/
theorem hs_expression (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (move : ∀ i, R (Y i) (Z' i))
    {S : Sort _} (eval : (I → X) → (I → I → X) → S) (result : S) :
    (∃ diag prod, hs_packet Q e o sign Y diag prod ∧ eval diag prod = result) ↔
    (∃ diag prod, hs_packet Q e o sign Z' diag prod ∧ eval diag prod = result) := by
  constructor
  · rintro ⟨d',p',h,eq⟩
    exact ⟨d',p',(hs_packet_iff w law move d' p').mp h,eq⟩
  rintro ⟨d',p',h,eq⟩
  exact ⟨d',p',(hs_packet_iff w law move d' p').mpr h,eq⟩

/-- In the row language subtraction is specified by b+d=a, y+v=x.
    Move the same difference through each slot of the signed pairing. -/
theorem hs_minus_left (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x c z i) (g : hs_pair Q e o sign b y c z j)
    (bd : IntrinsicSum Q b d a) (yv : IntrinsicSum Q y v x)
    (jk : IntrinsicSum Q j k i) : hs_pair Q e o sign d v c z k := by
  have rd := az_diff_axis w (hs_args w g).1 (hs_args w h).1 bd
  obtain ⟨l,dl⟩ := hs_total w sign rd (hs_args w h).2 v z
  obtain ⟨_,jl⟩ := (an_group w).reversible.toProbeSum.total j l
  have eq := hs_unique w (hs_add w g dl bd yv jl) h
  have lk := (an_group w).cancel jl jk eq
  obtain ⟨a',b',c',d',s',m',p',t',sum⟩ := dl
  exact ⟨a',b',c',d',s',m',p',t',(ag_rows w am_refl am_refl lk).mp sum⟩

theorem hs_minus_right (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign c z a x i) (g : hs_pair Q e o sign c z b y j)
    (bd : IntrinsicSum Q b d a) (yv : IntrinsicSum Q y v x)
    (jk : IntrinsicSum Q j k i) : hs_pair Q e o sign c z d v k := by
  obtain ⟨j',_,jj,_⟩ := am_star_total w (hs_axis w g)
  obtain ⟨k',_,kk,_⟩ := am_star_total w (az_diff_axis w (hs_axis w g) (hs_axis w h) jk)
  obtain ⟨i',sum⟩ := (an_group w).reversible.toProbeSum.total j' k'
  have ii := ap_star_add w jj kk jk sum
  exact hs_swap w (hs_minus_left w (hs_swap w h ii) (hs_swap w g jj) bd yv sum)
    (am_star_rev w kk)

#print axioms hs_paired
#print axioms hs_paired_total
#print axioms hs_paired_norm
#print axioms hs_reversed_product
#print axioms hs_reversed_domain
#print axioms hs_reversed_read
#print axioms hs_packet
#print axioms hs_packet_iff
#print axioms hs_finite
#print axioms hs_packet_total
#print axioms hs_expression
#print axioms hs_minus_left
#print axioms hs_minus_right
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

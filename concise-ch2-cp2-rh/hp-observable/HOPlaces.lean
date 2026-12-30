import HOVisible

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {φ ψ ρ σ : (X → X → X) → X}
variable {A B C E G J N P' S : X × ((X → X → X) → X)}
variable {U V W Y Z : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))}
variable {l x' y' z' p' q' u' v' a' b' c' d' : X}

/-- Two tested places without a finite type or a decision procedure. -/
def HOPlaces {X : Type} (j : X → X → X) : Prop :=
  (False ∨ j = (fun a _ => a)) ∨ j = (fun _ b => b)

def HOSum (Q : X → X → Prop) (o : X) :
    ((X → X → X) → X → Prop) → X → Prop :=
  SumNext Q (SumNext Q (fun _ t => t = o) (fun a _ => a)) (fun _ b => b)

def HOEdge (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (p : X) :=
  HTEdge Q e o K L p (fun a _ : X => a) (fun _ b : X => b)

def HOAt (Q : X → X → Prop) (e o : X) (A : X × ((X → X → X) → X)) (x y : X) : Prop :=
  am_mul Q e o A.1 (A.2 (fun a _ => a)) x ∧ am_mul Q e o A.1 (A.2 (fun _ b => b)) y

def HORow (e x y : X) : X × ((X → X → X) → X) := (e,fun j => j x y)

theorem ho_idx (w : rw_marked Q e o f M D P) : IndexSum Q o HOPlaces (HOSum Q o) := by
  have agree : ∀ a b : X → X → X, a = b → SameRow Q (a e o) (b e o) := by
    intro a b eq
    cases eq
    exact am_refl
  have one := index_next (Q:=Q) (o:=o) (α:=fun a _ : X => a) index_empty (fun h => h.elim)
  exact index_next (α:=fun _ b : X => b) one (fun h =>
    h.elim (fun bad => bad.elim) (fun eq => am_one_live w (agree _ _ eq.symm)))

theorem ho_at (w : rw_marked Q e o f M D P) (ra : Aligned Q e A.1) :
    ∃ x y, HOAt Q e o A x y := by
  obtain ⟨x,hx,_⟩ := am_total w ra (A.2 (fun a _ => a))
  obtain ⟨y,hy,_⟩ := am_total w ra (A.2 (fun _ b => b))
  exact ⟨x,y,hx,hy⟩

theorem ho_row : HOAt Q e o (HORow e x y) x y := ⟨am_one_left,am_one_left⟩

theorem ho_move (w : rw_marked Q e o f M D P) (atA : HOAt Q e o A x y)
    (xx : SameRow Q x x') (yy : SameRow Q y y') : HOAt Q e o A x' y' :=
  ⟨am_move w atA.1 am_refl am_refl xx,am_move w atA.2 am_refl am_refl yy⟩

theorem ho_weight (w : rw_marked Q e o f M D P) (xy : ap_value Q e o x y a)
    (sx : am_mul Q e o s x u) (ty : am_mul Q e o t y v) (tc : am_star Q e o t c)
    (sc : am_mul Q e o s c k) (ka : am_mul Q e o k a b) : ap_value Q e o u v b := by
  obtain ⟨m,ca,_⟩ := am_total w (am_star_axis w (am_star_rev w tc)) a
  obtain ⟨l,sm,_⟩ := am_total w (ad_axis w sx) m
  exact ap_linear w (aq_second w xy tc ty ca) sx
    (am_move w sm am_refl am_refl (am_rev (am_assoc w sc ca ka sm)))

/-- Decode both entries of a weighted reading, independently of the names. -/
theorem ho_read (w : rw_marked Q e o f M D P) (left : HOAt Q e o A x y) (right : HOAt Q e o B u v)
    (read : HTRead Q e o (HOSum Q o) A B t) :
    ∃ a b, ap_value Q e o x u a ∧ ap_value Q e o y v b ∧ IntrinsicSum Q a b t := by
  obtain ⟨m,c,k,⟨d,b,⟨g,a,hg,one,ga⟩,two,db⟩,tc,sc,km⟩ := read
  change g = o at hg
  cases hg
  have ad := (rc_add_zero w am_refl).mp (an_swap w ga)
  obtain ⟨i,ki,_⟩ := am_total w (ad_axis w km) a
  obtain ⟨j,kj,_⟩ := am_total w (ad_axis w km) b
  exact ⟨i,j,ho_weight w one left.1 right.1 tc sc ki,
    ho_weight w two left.2 right.2 tc sc kj,
    ag_distrib w ((ag_rows w (am_rev ad) am_refl am_refl).mp db) ki kj km⟩

theorem ho_eval (w : rw_marked Q e o f M D P) (left : HOAt Q e o A x y) (right : HOAt Q e o B u v)
    (low : ap_value Q e o x u a) (high : ap_value Q e o y v b)
    (ab : IntrinsicSum Q a b c) (read : HTRead Q e o (HOSum Q o) A B t) :
    SameRow Q t c := by
  obtain ⟨i,j,h,k,ij⟩ := ho_read w left right read
  exact (an_group w).single
    ((ag_rows w (ap_unique w h low) (ap_unique w k high) am_refl).mp ij) ab

#print axioms HOPlaces
#print axioms HOSum
#print axioms HOEdge
#print axioms HOAt
#print axioms HORow
#print axioms ho_idx
#print axioms ho_at
#print axioms ho_row
#print axioms ho_move
#print axioms ho_weight
#print axioms ho_read
#print axioms ho_eval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

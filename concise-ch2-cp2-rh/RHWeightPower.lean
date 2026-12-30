import RHChartWeight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

theorem weight_norm (w : rw_marked Q e o f M D P)
    (n : NormAt Q e o x a) (p : rpow_at Q e o x k y) (m : NormAt Q e o y b) :
    rpow_at Q e o a k b := by
  refine rpow_induct p (fun i u => ∀ t, NormAt Q e o u t → rpow_at Q e o a i t) ?_ ?_ b m
  · rintro i u io ue t ⟨v,star,prod⟩
    have ve := am_star_congr w star am_star_one ue
    exact rpow_null (norm_pair_axis w n).1 io (am_congr w prod am_one_left ue ve)
  intro i j u v iu ih step xv t vt
  obtain ⟨s,us⟩ := scalar_norm w (rpow_axis w iu)
  exact rpow_succ (ih _ us) step (norm_mul w n us xv vt)

theorem weight_root (w : rw_marked Q e o f M D P)
    (h : DiagonalRoot Q e o K x a) (p : rpow_at Q e o a k b) :
    DiagonalRoot Q e o (WeightAt Q e o K k) x b := by
  obtain ⟨d,hd,pa,sq⟩ := h
  obtain ⟨t,bb,_⟩ := am_total w (rpow_axis w p) b
  exact ⟨t,⟨d,hd,(rpow_product w sq p p).mpr bb⟩,rpow_positive w pa p,bb⟩

theorem amplitude_axis (w : rw_marked Q e o f M D P)
    (h : Amplitude Q e o K x y u) : Aligned Q e u := by
  obtain ⟨_,_,_,_,_,_,_,_,uc⟩ := h
  exact ad_axis w uc

theorem weight_lift (w : rw_marked Q e o f M D P)
    (h : Amplitude Q e o K x y u) (p : rpow_at Q e o u k v) :
    Amplitude Q e o (WeightAt Q e o K k) x y v := by
  obtain ⟨a,b,t,d,ha,hb,ab,hd,ut⟩ := h
  obtain ⟨r,rr,ar,_⟩ := rpow_total w (diagonal_live w ha).1 (rpow_count p)
  obtain ⟨s,_,bs,_⟩ := rpow_total w (diagonal_live w hb).1 (rpow_count p)
  obtain ⟨j,rs,_⟩ := am_total w rr s
  obtain ⟨l,vj,_⟩ := am_total w (rpow_axis w p) j
  have tj := (rpow_product w ab ar bs).mpr rs
  exact ⟨r,s,j,l,weight_root w ha ar,weight_root w hb bs,rs,
    ⟨d,hd,(rpow_product w ut p tj).mpr vj⟩,vj⟩

/-- The normalized entry of the powered table is the power of the
    original normalized entry, including zero entries and weight zero. -/
theorem weight_normal (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (single : ∀ i j a b, K i j a → K i j b → SameRow Q a b)
    (h : Amplitude Q e o K x y u) (ck : rc_count Q e o k) :
    Amplitude Q e o (WeightAt Q e o K k) x y v ↔ rpow_at Q e o u k v := by
  refine ⟨?_,weight_lift w h⟩
  intro g
  obtain ⟨i,_,ui,_⟩ := rpow_total w (amplitude_axis w h) ck
  have vi := amplitude_unique w pin (fun i j _ _ => weight_single (x:=i) (y:=j) w single) g (weight_lift w h ui)
  cases vi
  exact ui

theorem weight_amplitude_add (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (single : ∀ i j a b, K i j a → K i j b → SameRow Q a b)
    (h : Amplitude Q e o K x y u) (ck : rc_count Q e o k) (cl : rc_count Q e o l)
    (kl : IntrinsicSum Q k l m)
    (a₁ : Amplitude Q e o (WeightAt Q e o K k) x y a)
    (a₂ : Amplitude Q e o (WeightAt Q e o K l) x y b) :
    Amplitude Q e o (WeightAt Q e o K m) x y c ↔ am_mul Q e o a b c := by
  have ua := (weight_normal w pin single h ck).mp a₁
  have ub := (weight_normal w pin single h cl).mp a₂
  exact (weight_normal w pin single h (count_add w ck cl kl)).trans (rpow_add_iff w ua ub kl)

variable {F : (X → X → X → Prop) → X → Prop}

/-- A word of amplitudes and the same word at weight k. There is
    no cancellation by mixed entries. Endpoints may coincide. -/
theorem weight_word (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (single : ∀ i j a b, K i j a → K i j b → SameRow Q a b)
    (path : EdgeWord Q e o x y F) (ck : rc_count Q e o k)
    (old : F (Amplitude Q e o K) a) :
    ∃ b, F (Amplitude Q e o (WeightAt Q e o K k)) b ∧ rpow_at Q e o a k b ∧
      ∀ c, F (Amplitude Q e o (WeightAt Q e o K k)) c → b = c := by
  let V := Amplitude Q e o (WeightAt Q e o K k)
  have all := word_map (x:=a) (U:=Amplitude Q e o K) (V:=V) path (fun _ _ u v => rpow_at Q e o u k v)
  have one : ∀ i j a, Amplitude Q e o K i j a → ∃ b, V i j b ∧ rpow_at Q e o a k b := by
    intro i j t h
    obtain ⟨b,_,p,_⟩ := rpow_total w (amplitude_axis w h) ck
    exact ⟨b,weight_lift w h p,p⟩
  have step : ∀ a b c d u, rpow_at Q e o a k b → rpow_at Q e o c k d → am_mul Q e o a c u →
      ∃ v, am_mul Q e o b d v ∧ rpow_at Q e o u k v := by
    intro a b c d u ab cd ac
    obtain ⟨v,bd,_⟩ := am_total w (rpow_axis w ab) d
    exact ⟨v,bd,(rpow_product w ac ab cd).mpr bd⟩
  obtain ⟨b,hb,p⟩ := all one (fun _ _ _ => step) old
  refine ⟨b,hb,p,?_⟩
  intro c hc
  have eq := word_single w (U:=V) path (fun _ _ _ _ h g => by
    cases amplitude_unique w pin (fun i j _ _ => weight_single (x:=i) (y:=j) w single) h g
    exact am_refl) hc hb
  exact (pin (rw_exact pin (rpow_axis w p)) eq).symm

#print axioms weight_norm
#print axioms weight_root
#print axioms amplitude_axis
#print axioms weight_lift
#print axioms weight_normal
#print axioms weight_amplitude_add
#print axioms weight_word
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

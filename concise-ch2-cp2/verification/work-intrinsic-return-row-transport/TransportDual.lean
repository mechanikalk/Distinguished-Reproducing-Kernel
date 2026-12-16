import TransportAffine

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- The admissible row relation can encode either the level +1 or the
    level -1 of the pairing. The unit's self-contact decides the sign. -/
def td_sign (Q : X → X → Prop) (e o y b : X) :=
  (Q e e ∧ SameRow Q b y) ∨ (¬ Q e e ∧ IntrinsicSum Q y b o)

/-- Translate one side of the relation. The whole row must be reproduced
    on the other side, for all representatives of the translation. -/
def td_transport (Q : X → X → Prop) (b x u : X) :=
  ∀ k l, IntrinsicSum Q k b l → (Q x k ↔ Q u l)

theorem td_sign_exists (w : rw_marked Q e o f M D P) (y : X) :
    ∃ b, td_sign Q e o y b := by
  rcases rt_decide w with h|h
  · exact ⟨y,.inl ⟨h,am_refl⟩⟩
  obtain ⟨b,yb,_⟩ := (an_group w).inverse y
  exact ⟨b,.inr ⟨h,yb⟩⟩

theorem td_reverse (w : rw_marked Q e o f M D P) (sign : td_sign Q e o y b) :
    td_sign Q e o b y := by
  rcases sign with ⟨h,s⟩|⟨h,s⟩
  · exact .inl ⟨h,am_rev s⟩
  exact .inr ⟨h,an_swap w s⟩

theorem td_level (w : rw_marked Q e o f M D P) (sign : td_sign Q e o y b) :
    ∃ s, Q s e ∧ am_star Q e o s s ∧ am_mul Q e o s y b := by
  rcases sign with ⟨h,s⟩|⟨h,s⟩
  · exact ⟨e,h,am_star_one,am_move w am_one_left am_refl am_refl (am_rev s)⟩
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  exact ⟨n,(an_contact w en).resolve_left h,an_self w en,(an_left w en).mpr s⟩

/-- Translation of the probe shifts the level of the original row.
    This identity holds at the pole as well as at regular inputs. -/
theorem td_shift (w : rw_marked Q e o f M D P) (se : Q s e)
    (ss : am_star Q e o s s) (sy : am_mul Q e o s y b)
    (xy : ap_value Q e o x y a) (ea : IntrinsicSum Q e a q)
    (kb : IntrinsicSum Q k b l) (xl : ap_value Q e o x l r)
    (qs : am_mul Q e o q s z) : Q x k ↔ SameRow Q r z := by
  have rs := ad_axis w sy
  obtain ⟨m,xk,_⟩ := ap_total w x k
  obtain ⟨t,sa,_⟩ := am_total w rs a
  have xb := ah_right w xy ss sy (ah_reverse w xy.1 sa)
  obtain ⟨i,mt⟩ := (an_group w).reversible.total m t
  have ir := ap_unique w (ah_add_right w xk xb kb mt) xl
  have tm := an_swap w ((ag_rows w am_refl am_refl ir).mp mt)
  have ts := an_swap w (ag_distrib w ea (am_one_right w rs) sa (ah_reverse w rs qs))
  refine (ap_contact xk).trans (((ac_level w xk.1 rs se).symm).trans ?_)
  exact ⟨fun ms => (an_group w).single ((ag_rows w am_refl ms am_refl).mp tm) ts,
    (an_group w).cancel tm ts⟩

theorem td_pole (w : rw_marked Q e o f M D P) (sign : td_sign Q e o y b)
    (xy : ap_value Q e o x y a) (kb : IntrinsicSum Q k b o) :
    Q x k ↔ IntrinsicSum Q e a o := by
  obtain ⟨s,se,ss,sy⟩ := td_level w sign
  obtain ⟨q,rq,ea,_⟩ := ah_sum w am_unit xy.1
  obtain ⟨z,qs,_⟩ := am_total w rq s
  have hit := td_shift w se ss sy xy ea kb (ap_null w (ra_origin w) x) qs
  have nz : ¬ SameRow Q s o := fun so => ra_origin w e ((so e).mp se)
  refine hit.trans ⟨fun oz => ?_,fun eo => ?_⟩
  · have qo := ((am_zero w qs).mp (am_rev oz)).resolve_right nz
    exact (ag_rows w am_refl am_refl qo).mp ea
  exact am_rev ((am_zero w qs).mpr (.inl ((an_group w).single ea eo)))

theorem td_unique (w : rw_marked Q e o f M D P)
    (xu : td_transport Q b x u) (xv : td_transport Q b x v) : SameRow Q u v := by
  intro l
  obtain ⟨k,bk⟩ := (an_group w).reversible.onto b l
  have kb := an_swap w bk
  exact (xu k l kb).symm.trans (xv k l kb)

theorem td_forward (w : rw_marked Q e o f M D P) (sign : td_sign Q e o y b)
    (h : ta_chart Q e o y x u) : td_transport Q b x u := by
  intro k l kb
  obtain ⟨s,se,ss,sy⟩ := td_level w sign
  obtain ⟨a,q,xy,ea,qu⟩ := h
  have nq := ta_live w xy ea ⟨a,q,xy,ea,qu⟩
  have rq := ad_axis w qu
  obtain ⟨z,qs,_⟩ := am_total w rq s
  obtain ⟨d,ul,_⟩ := ap_total w u l
  obtain ⟨r,qd,_⟩ := am_total w rq d
  have xl := ap_linear w ul qu qd
  exact (td_shift w se ss sy xy ea kb xl qs).trans
    ((am_cancel w nq qd qs).symm.trans
      ((ac_level w ul.1 (ad_axis w sy) se).trans (ap_contact ul).symm))

/-- An entire contact row survives the prescribed translation of its
    arguments exactly when its new label is the projective chart image. -/
theorem td_iff (w : rw_marked Q e o f M D P) (sign : td_sign Q e o y b) :
    ta_chart Q e o y x u ↔ td_transport Q b x u := by
  refine ⟨td_forward w sign,?_⟩
  intro t
  obtain ⟨k,_,kb⟩ := (an_group w).inverse b
  obtain ⟨a,xy,_⟩ := ap_total w x y
  have reg : ¬ IntrinsicSum Q e a o := fun pole => ra_origin w u
    (w.1 _ _ ((t k o kb).mp ((td_pole w sign xy kb).mpr pole)))
  obtain ⟨v,xv⟩ := (ta_domain w xy).mpr reg
  exact ta_change w xv am_refl am_refl (td_unique w (td_forward w sign xv) t)

/-- No signed label need be supplied to decide when translation is possible.
    Its only obstruction is carrying a contact to the blank label. -/
theorem td_domain (w : rw_marked Q e o f M D P) (kb : IntrinsicSum Q k b o) :
    (∃ u, td_transport Q b x u) ↔ ¬ Q x k := by
  obtain ⟨y,h⟩ := td_sign_exists w b
  have sign := td_reverse w h
  obtain ⟨a,xy,_⟩ := ap_total w x y
  constructor
  · rintro ⟨u,t⟩ qx
    exact ra_origin w u (w.1 _ _ ((t k o kb).mp qx))
  intro nk
  obtain ⟨u,xu⟩ := (ta_domain w xy).mpr (fun p => nk ((td_pole w sign xy kb).mpr p))
  exact ⟨u,td_forward w sign xu⟩


/-- The chart exclusion is decidable in the recovered row arithmetic. -/
theorem td_cases (w : rw_marked Q e o f M D P) (kb : IntrinsicSum Q k b o) :
    Q x k ∨ ∃ u, td_transport Q b x u := by
  obtain ⟨y,h⟩ := td_sign_exists w b
  have sign := td_reverse w h
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨q,ea⟩ := (an_group w).reversible.total e a
  rcases ag_classify w q with zero|⟨i,qi⟩
  · exact .inl ((td_pole w sign xy kb).mpr
      ((ag_rows w am_refl am_refl ((am_is_zero w).mp zero)).mp ea))
  exact .inr ((td_domain w kb).mpr (fun xk => ra_origin w i
    ((((an_group w).single ea ((td_pole w sign xy kb).mp xk)) i).mp qi)))

theorem td_recover (w : rw_marked Q e o f M D P) (kb : IntrinsicSum Q k b o) :
    Q x k ↔ ¬ ∃ u, td_transport Q b x u :=
  ⟨fun xk h => (td_domain w kb).mp h xk,fun bad => (td_cases w kb).resolve_right bad⟩

theorem td_back (w : rw_marked Q e o f M D P) (bk : IntrinsicSum Q b k o)
    (t : td_transport Q b x u) : td_transport Q k u x := by
  intro i j ij
  have g := an_group w
  obtain ⟨l,jl⟩ := g.reversible.total j b
  have li := g.assoc ij (an_swap w bk) jl (g.reversible.zero g.origin i).2
  exact (t j i ((ag_rows w am_refl am_refl li).mp jl)).symm

/-- The range of the translated table recovers contact without knowing
    the mark, the sign or the negation operation in the decoding rule. -/
theorem td_read (w : rw_marked Q e o f M D P) (x b : X) :
    Q x b ↔ ¬ ∃ u, td_transport Q b u x := by
  obtain ⟨k,bk,kb⟩ := (an_group w).inverse b
  refine (td_recover w bk).trans ⟨?_,?_⟩
  · rintro no ⟨u,t⟩
    exact no ⟨u,td_back w bk t⟩
  rintro no ⟨u,t⟩
  exact no ⟨u,td_back w kb t⟩

theorem td_readback (h : Concise.ContactInput.rows Q) (x b : X) :
    Q x b ↔ ¬ ∃ u, td_transport Q b u x := by
  obtain ⟨_,_,_,_,_,_,w⟩ := rw_literal.mp h
  exact td_read w x b

theorem td_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P, rw_marked Q e o f M D P ∧
      (∀ y, ∃ b, td_sign Q e o y b ∧
        ∀ x u, ta_chart Q e o y x u ↔ td_transport Q b x u) ∧
      ∀ b, ∃ k, IntrinsicSum Q k b o ∧ ∀ x, (¬ Q x k ↔
        ∃ u, td_transport Q b x u ∧ ∀ v, td_transport Q b x v → SameRow Q v u) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  refine ⟨e,o,f,M,D,P,w,?_,?_⟩
  · intro y
    obtain ⟨b,sign⟩ := td_sign_exists w y
    exact ⟨b,sign,fun _ _ => td_iff w sign⟩
  intro b
  obtain ⟨k,_,kb⟩ := (an_group w).inverse b
  refine ⟨k,kb,fun x => ⟨?_,?_⟩⟩
  · intro nk
    obtain ⟨u,t⟩ := (td_domain w kb).mpr nk
    exact ⟨u,t,fun _ r => td_unique w r t⟩
  rintro ⟨u,t,_⟩
  exact (td_domain w kb).mp ⟨u,t⟩

#print axioms td_sign
#print axioms td_transport
#print axioms td_sign_exists
#print axioms td_reverse
#print axioms td_level
#print axioms td_shift
#print axioms td_pole
#print axioms td_unique
#print axioms td_forward
#print axioms td_iff
#print axioms td_domain
#print axioms td_cases
#print axioms td_recover
#print axioms td_back
#print axioms td_read
#print axioms td_readback
#print axioms td_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint


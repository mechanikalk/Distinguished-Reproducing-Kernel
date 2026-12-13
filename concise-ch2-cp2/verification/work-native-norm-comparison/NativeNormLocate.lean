import NativeNormOrder
import NativeNormOffset
import NativeNormGlobal

/-! Any two distinct positive ratio thresholds locate every represented norm, even when no upper bound was supplied. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q t u v a b r z w k n : X}

open Flow (Positive)
variable {d : X}
def NormLess (Q : X → X → Prop) (e x y : X) := NormTest Q e x y ∧ x ≠ y

def Located (Q : X → X → Prop) (e n : X) :=
  ∀ a d b, Positive Q e a → Positive Q e d → Projective.plus Q e a d b →
    NormLess Q e a n ∨ NormLess Q e n b

variable (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
variable (turn : Basis.Turning Q e f i) (cov : Basis.Coverage Q e i)
include p anc m

theorem norm_pos_step (pd : Positive Q e d) (s : Plus Q e f a d b) : NormLess Q e a b :=
  ⟨(norm_test p anc a b).mpr ⟨_,norm_represented p anc (pos_rep m pd),s⟩,
    (norm_strict p s).mpr (pos_nonzero m pd)⟩

omit m in
theorem norm_strict_left (ab : NormLess Q e a b) (bn : NormBelow Q e f b n) :
    NormLess Q e a n := by
  have le := (norm_test p anc _ _).mp ab.1
  exact ⟨(norm_test p anc _ _).mpr (norm_trans p anc le bn),
    fun eq => ab.2 (norm_antisymm p le (eq.symm ▸ bn))⟩

omit m in
theorem norm_strict_right (na : NormBelow Q e f n a) (ab : NormLess Q e a b) :
    NormLess Q e n b := by
  have le := (norm_test p anc _ _).mp ab.1
  exact ⟨(norm_test p anc _ _).mpr (norm_trans p anc na le),
    fun eq => ab.2 (norm_antisymm p le (eq ▸ na))⟩

theorem norm_square_bound (sn : SquareValue Q e f n) (pb : Positive Q e b)
    (le : NormBelow Q e f n b) : Continuity.Finite Q e f n := by
  have hn := norm_square_fixed p sn
  have rb := pos_axis m pb
  have sb := norm_represented p anc (pos_rep m pb)
  have c : Abelian Q e f := fun {_ _ _} => m.panel.drawing_comm
  obtain ⟨_,nn⟩ := p.product hn.1 hn.1
  obtain ⟨_,nb⟩ := p.product hn.1 rb
  obtain ⟨_,bb⟩ := p.product rb rb
  obtain ⟨_,⟨_,_,hv,mv⟩,s⟩ := norm_trans p anc (norm_mul p (unit_central c) sn nn nb le)
    (norm_mul p (unit_central c) sb (c nb) bb le)
  exact ⟨_,pos_mul m pb pb bb,_,_,⟨_,adjoint_conjugate p anc hn,nn⟩,
    ⟨_,_,adjoint_conjugate p anc (hv.reverse p),mv⟩,s⟩

theorem norm_between (ha : Adjoint Q e f a a) (hn : Adjoint Q e f n n)
    (h : Probes Q e a n) (pd : Positive Q e d) (s : Plus Q e f a d b) :
    NormLess Q e a n ∨ NormLess Q e n b := by
  have j := m.panel.moves
  have ab := norm_pos_step p anc m pd s
  obtain ⟨g,ag⟩ := j.solve p.origin ha.1 hn.1
  obtain ⟨_,pr,offset⟩ := norm_offset p anc m pd
  rcases h _ pr with (le|ge)|close
  · rcases p.split (norm_fixed_gap p ha hn ag).1 with z|nz
    · exact .inr ((norm_equal p ag).mpr z ▸ ab)
    · exact .inl ⟨le,(norm_strict p ag).mpr nz⟩
  · exact .inr (norm_strict_right p anc ((norm_test p anc _ _).mp ge) ab)
  have hg := norm_fixed_gap p ha hn ag
  obtain ⟨_,gu⟩ := j.solve p.origin hg.1 (pos_axis m pd)
  obtain ⟨sq,live⟩ := offset hg (ball_to m pr ag close) gu
  have nu := Direction.Gap.ungroup m.panel ag gu s
  exact .inr ⟨(norm_test p anc _ _).mpr ⟨_,sq,nu⟩,(norm_strict p nu).mpr live⟩

include turn cov
theorem norm_located (sn : SquareValue Q e f n) : Located Q e n := by
  intro a d b pa pd step
  have j := m.panel.moves
  have s := (m.panel.plus_iff _ _ _).mp step
  have pb := pos_add m pa pd s
  obtain ⟨_,b2⟩ := j.sum_exists p.origin s.1 s.1
  obtain ⟨_,b4⟩ := j.sum_exists p.origin b2.1 b2.1
  obtain ⟨_,b8⟩ := j.sum_exists p.origin b4.1 b4.1
  have p2 := pos_add m pb pb b2
  have p4 := pos_add m p2 p2 b4
  obtain ⟨_,_,h,v⟩ := id sn
  rcases norm_global p anc m turn cov ⟨_,adjoint_conjugate p anc (h.reverse p),v⟩ pb b2 b4 b8 with le|le
  · have fn := norm_square_bound p anc m sn (pos_add m p4 p4 b8) le
    have sa := norm_represented p anc (pos_rep m pa)
    have fa := norm_square_bound p anc m sa pa (norm_refl p (pos_axis m pa))
    have ha := norm_square_fixed p sa
    have hn := norm_square_fixed p sn
    exact norm_between p anc m ha hn (norm_probes p anc m turn cov ha hn fa fn) pd s
  exact .inl (norm_strict_left p anc (norm_pos_step p anc m pd s) le)

theorem norm_metric_located (g : Projective.metric Q e true x y q t) :
    Located Q e q ∧ Located Q e t := by
  obtain ⟨sq,st,_⟩ := norm_compact p anc m.panel.drawing_comm g
  exact ⟨norm_located p anc m turn cov sq,norm_located p anc m turn cov st⟩

#print axioms NormLess
#print axioms Located
#print axioms norm_pos_step
#print axioms norm_strict_left
#print axioms norm_strict_right
#print axioms norm_square_bound
#print axioms norm_between
#print axioms norm_located
#print axioms norm_metric_located
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

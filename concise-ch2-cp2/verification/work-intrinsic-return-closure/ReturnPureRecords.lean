import ReturnCorDatum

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

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

/-- A row-preserving total motion reproduces precisely the input row. -/
theorem pure_record_same (s : Start Q e f o) (all : ∀ w, ∃ u, M w u)
    (stay : ∀ {w u}, M w u → SameRow Q w u) :
    rf_reproduce Q M x z ↔ SameRow Q z x := by
  constructor
  · intro r
    apply rf_separate s.1.spine s.from_contact (cx_ab s)
    intro k
    obtain ⟨_,a⟩ := all x
    obtain ⟨_,b⟩ := all k
    exact ev_trans (r a b) (ev_reverse (ev_rows (stay a) (stay b)))
  exact fun row _ _ _ a b => ev_rows (fun t => (row t).trans (stay a t)) (stay b)

/-- A silent image forces the reproduced output onto the blank row. -/
theorem pure_record_blank (s : Start Q e f o) (all : ∀ w, ∃ u, M w u)
    (sil : rf_silent_image Q M) (r : rf_reproduce Q M x z) : Origin Q z := by
  have p := s.1.spine
  have row : SameRow Q z o := by
    apply rf_separate p s.from_contact (cx_ab s)
    intro k
    obtain ⟨_,a⟩ := all x
    obtain ⟨_,b⟩ := all k
    exact ev_trans (r a b) (ev_trans (sil a b) (ev_reverse (rf_null Q p.origin k x)))
  exact fun k h => p.origin k ((row k).mp h)

/-- The second application still pulls every probe back through the
    first application. The adjoint supplies the probe on the input. -/
theorem pure_record_pull (s : Start Q e f o) (a : rf_exact Q A) (x y : X) :
    ev_pull Q (rf_action Q A x y) := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  have r := rf_rule_of p s.from_contact ab a
  have h := rf_map p s.from_contact r x y
  obtain ⟨d,rd,v,_⟩ := ev_uniform p ab h
  have scale {w z} : rf_reproduce Q (A x y) w z ↔ ProjectiveScale Q e d w z :=
    rf_reproduce_iff p s.from_contact ab h v
  constructor
  · intro w
    obtain ⟨u,uw⟩ := h.1 w
    obtain ⟨z,sc⟩ := scale_full p rd u
    exact ⟨z,u,uw,scale.mpr sc⟩
  intro k
  obtain ⟨b,adj⟩ := adjoint_exists p rd
  obtain ⟨j,sj⟩ := scale_full p adj.1 k
  obtain ⟨l,probe⟩ := h.2 j
  refine ⟨l,?_⟩
  rintro w z ⟨u,wu,uz⟩
  obtain ⟨_,rt,uk,_⟩ := pair_value p u k
  obtain ⟨_,dt⟩ := p.product rd rt
  have m := (probe_equal p (ev_scale_right p sj (adj.reverse p) uk (ab dt))
    (scale_pairing_left p (scale.mp uz) uk dt)).mpr rfl
  exact fun t d => (probe wu t d).trans (m t d)

/-- A blank input in either slot leaves every output row unchanged. -/
theorem pure_record_neutral (s : Start Q e f o) (a : rf_exact Q A)
    (z : Origin Q x ∨ Origin Q y) :
    ∀ {w u}, rf_action Q A x y w u → SameRow Q w u := by
  have p := s.1.spine
  have r := rf_rule_of p s.from_contact (cx_ab s) a
  have stay {w v} (m : A x y w v) : SameRow Q w v := by
    rcases z with zx|zy
    · exact (a.1 y w).2.1 zx m
    intro k
    obtain ⟨l,b⟩ := rf_take r y x k
    have t := (a.1 x k).2.1 zy b w
    have u : Q w k ↔ Q w l := ⟨fun h => p.symmetric (t.mp (p.symmetric h)),
      fun h => p.symmetric (t.mpr (p.symmetric h))⟩
    exact u.trans (rf_raw (fun _ _ => p.symmetric) r m b).symm
  rintro w u ⟨v,h,b⟩ t
  exact (stay h t).trans (((pure_record_same s (rf_take r x y) stay).mp b t).symm)

/-- Both readouts on the blank row or column have the same unit. -/
theorem pure_record_zero (s : Start Q e f o) (a : rf_exact Q A)
    (zero : Origin Q x ∨ Origin Q y) :
    (rf_value Q A e x y z ↔ z=e) ∧ (rf_partner Q A e x y z ↔ z=e) := by
  have p := s.1.spine
  have r := rf_rule_of p s.from_contact (cx_ab s) a
  have read {t u w} (h : Origin Q t ∨ Origin Q y) :
      rf_reproduce Q (rf_action Q A t y) u w ↔ SameRow Q w u :=
    pure_record_same s (pure_record_pull s a t y).1 (pure_record_neutral s a h)
  have inv {t} (neg : IntrinsicSum Q x t o) : Origin Q t ∨ Origin Q y := by
    rcases zero with zx|zy
    · have eq := (sum_laws p).cancel neg ((sum_laws p).reversible.zero p.origin x).2
        (fun k => ⟨fun h => (p.origin k h).elim, fun h => (zx k h).elim⟩)
      exact .inl (fun k h => p.origin k ((eq k).mp h))
    exact .inr zy
  constructor
  · exact ⟨fun val => p.axis (.inl rfl) ((read zero).mp val),
      fun eq => (read zero).mpr (eq ▸ fun _ => Iff.rfl)⟩
  constructor
  · rintro ⟨t,ct,v⟩
    have h := inv ((rf_cycle_iff p s.from_contact r).mp ct)
    rcases v with ⟨_,m⟩|m
    · exact p.axis (.inl rfl) ((read h).mp m)
    exact p.axis (.inl rfl) (fun k => ((read h).mp m k).symm)
  rintro rfl
  obtain ⟨t,g,_⟩ := (sum_laws p).inverse x
  exact ⟨t,(rf_cycle_iff p s.from_contact r).mpr g,.inr ((read (inv g)).mpr (fun _ => Iff.rfl))⟩

/-- A contact suppresses the unit reading after the second application. -/
theorem pure_record_cut (s : Start Q e f o) (a : rf_exact Q A) (hit : Q x y) :
    ¬ rf_value Q A e x y e := by
  have p := s.1.spine
  have r := rf_rule_of p s.from_contact (cx_ab s) a
  have silent : rf_silent_image Q (rf_action Q A x y) := by
    rintro w k u v ⟨_,_,m⟩ _
    exact rf_null Q (pure_record_blank s (rf_take r x y) (a.2.2 x y hit) m) v w
  exact fun val => p.unit (pure_record_blank s (pure_record_pull s a x y).1 silent val)

/-- The compact reading fails at the opposite unit and the partner
    reading fails at the unit itself. -/
theorem pure_record_live (s : Start Q e f o) (a : rf_exact Q A) :
    (∃ y, ¬ rf_value Q A e e y e) ∧ (∃ y, ¬ rf_partner Q A e e y e) := by
  have p := s.1.spine
  have r := rf_rule_of p s.from_contact (cx_ab s) a
  obtain ⟨j,c,z,_,neg,ce⟩ := s.from_contact
  have law := sum_laws p
  refine ⟨⟨c,pure_record_cut s a (p.symmetric ce)⟩,e,?_⟩
  rintro ⟨t,cy,m⟩
  obtain ⟨b,bc⟩ := sum_full p e c
  have row := law.cancel ((rf_cycle_iff p s.from_contact r).mp cy) bc
    (p.pin z ▸ law.comm neg bc)
  have h := pure_record_cut s a ((row e).mpr ce)
  exact m.elim (fun v => h v.2) h

theorem pure_record_total (s : Start Q e f o) (a : rf_exact Q A) (x y : X) :
    (∃ z, rf_value Q A e x y z) ∧ (∃ z, rf_partner Q A e x y z) := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  have r := rf_rule_of p s.from_contact ab a
  constructor
  · have pull := pure_record_pull s a x y
    obtain ⟨z,_,v,_⟩ := ev_uniform p ab pull
    exact ⟨z,(rf_unit p s.from_contact ab pull).mpr v⟩
  obtain ⟨t,g,_⟩ := (sum_laws p).inverse x
  have pull := pure_record_pull s a t y
  obtain ⟨b,rb,v,_⟩ := ev_uniform p ab pull
  have undo : ∃ z, NativeIncidencePlane.Reciprocal Q e f b z := by
    rcases p.split rb with z|n
    · exact ⟨o,.inl ⟨z,p.origin⟩⟩
    obtain ⟨w,_,_,inv,_⟩ := p.two_sided_inverse rb n
    exact ⟨w,.inr inv⟩
  obtain ⟨z,m⟩ := undo
  exact ⟨z,t,(rf_cycle_iff p s.from_contact r).mpr g,
    (rf_inverse_iff p s.from_contact ab pull).mpr ((ev_undo_iff p ab pull v).mpr m)⟩

/-- The empty row returns the unit at every column, and a diagonal
    value is available at the unit for the radial order. -/
def pure_record_ready (K : X → X → X → Prop) (e : X) :=
  ∃ x, Origin (Links K) x ∧ (∀ y, K x y e) ∧ ∃ z, K e e z

theorem pure_record_carry {Y : Type} {G : X → Y → Prop} {E O : Y}
    {J : Y → Y → Y → Prop}
    (left : ∀ x, ∃ u, G x u) (right : ∀ u, ∃ x, G x u)
    (mark : G e E) (carry : ir_carry G K J)
    (zero : ∀ y z, (J O y z ↔ z=E) ∧ (J y O z ↔ z=E))
    (live : ∃ y, ¬ J E y E) (diag : ∃ z, J E E z) : pure_record_ready K e := by
  obtain ⟨x,xo⟩ := right O
  have bare {t u} (te : G t E) (row : ConstantRow K t u) : False := by
    obtain ⟨v,g⟩ := left u
    have eq := (zero E v).2.mp ((carry te xo g).mp (row x))
    obtain ⟨w,h⟩ := live
    obtain ⟨y,b⟩ := right w
    exact h (eq ▸ (carry te b g).mp (row y))
  refine ⟨x,?_,?_,?_⟩
  · intro y
    obtain ⟨w,yw⟩ := left y
    rintro (⟨t,_,m,row⟩|⟨t,_,m,row⟩)
    · obtain ⟨v,g⟩ := left t
      have eq := (zero w v).1.mp ((carry xo yw g).mp m)
      exact bare (eq ▸ g) row
    obtain ⟨v,g⟩ := left t
    have eq := (zero w v).2.mp ((carry yw xo g).mp m)
    exact bare (eq ▸ g) row
  · intro y
    obtain ⟨w,yw⟩ := left y
    exact (carry xo yw mark).mpr ((zero w E).1.mpr rfl)
  obtain ⟨v,ev⟩ := diag
  obtain ⟨z,zv⟩ := right v
  exact ⟨z,(carry mark mark zv).mpr ev⟩

theorem pure_record_tables (sol : rf_solution Q e K L) :
    pure_record_ready K e ∧ pure_record_ready L e := by
  obtain ⟨_,Y,R,G,E,O,C,b,d,h,a,u,v⟩ := sol
  obtain ⟨F,s⟩ := ev_forward (rf_forward h).1
  have left : ∀ x, ∃ y, G x y := b.elim (fun h => h.left) (fun h => h.left)
  have right : ∀ y, ∃ x, G x y := b.elim (fun h => h.right) (fun h => h.right)
  have z := s.1.spine.origin
  have live := pure_record_live s a
  have diag := pure_record_total s a E E
  exact ⟨pure_record_carry (O := O) left right d u (fun _ _ =>
    ⟨(pure_record_zero s a (.inl z)).1,(pure_record_zero s a (.inr z)).1⟩) live.1 diag.1,
    pure_record_carry (O := O) left right d v (fun _ _ =>
    ⟨(pure_record_zero s a (.inl z)).2,(pure_record_zero s a (.inr z)).2⟩) live.2 diag.2⟩

/-- A single recording step. The first growth stage is written
    directly as the update of the empty rows. The verified bit must
    survive in every nonempty radially closed fixed state. -/
def pure_record (K : X → X → X → Prop) (P : Prop) :=
  ∃ x, Growth.Step K (Origin (Links K)) x ∧ ReadsBit K (VerifiedBit K P) x ∧
    AtUnit K x ∧ ∀ S : X → Prop, Range.Fixed K S → S x

/-- The least class of propositions containing P and closed under
    both recording operations. No numerical index or choice of face
    is needed, and the operations may be interleaved arbitrarily. -/
def pure_chain (K L : X → X → X → Prop) (P R : Prop) :=
  ∀ C : Prop → Prop, C P →
    (∀ T, C T → C (pure_record K T)) →
    (∀ T, C T → C (pure_record L T)) → C R

variable {P R T : Prop}

theorem pure_chain_start (K L : X → X → X → Prop) (P : Prop) : pure_chain K L P P :=
  fun _ b _ _ => b

theorem pure_chain_next (c : pure_chain K L P R) :
    pure_chain K L P (pure_record K R) ∧ pure_chain K L P (pure_record L R) :=
  ⟨fun C b i j => i R (c C b i j),fun C b i j => j R (c C b i j)⟩

theorem pure_chain_append (c : pure_chain K L P R) (d : pure_chain K L R T) :
    pure_chain K L P T :=
  fun C b i j => d C (c C b i j) i j

/-- Reading a single layer needs no return hypothesis. -/
theorem pure_record_read (h : pure_record K P) : P := by
  obtain ⟨_,_,bit,unit,_⟩ := h
  obtain ⟨_,label,u⟩ := bit.2.mpr unit
  exact label.2.mpr u

theorem pure_chain_read (c : pure_chain K L P R) : R → P :=
  c (fun T => T → P) id (fun _ f h => f (pure_record_read h))
    (fun _ f h => f (pure_record_read h))

/-- In any fixed state, an existing member yields a diagonal via
    the radial hull. The entire empty row then puts the origin in
    that state, so the next update contains the unit. -/
theorem pure_record_write (h : pure_record_ready K e) (hp : P) : pure_record K P := by
  obtain ⟨o,z,row,d,diag⟩ := h
  have u : AtUnit K e := ⟨o,z,row o⟩
  have b : AtBit K e := .inr u
  have v : VerifiedBit K P := ⟨e,⟨b,⟨fun _ => u,fun _ => hp⟩⟩,u⟩
  refine ⟨e,.inr ⟨o,o,z,z,row o⟩,⟨b,⟨fun _ => u,fun _ => v⟩⟩,u,?_⟩
  rintro S ⟨⟨x,sx⟩,fix⟩
  obtain ⟨_,_,a,_,_,_,xx,_⟩ := (fix x).mp sx
  have so : S o := (fix o).mpr ⟨x,.inl sx,e,a,o,x,row o,xx,row o,xx,row x⟩
  exact (fix e).mpr ⟨e,.inr ⟨o,o,so,so,row o⟩,d,d,e,e,diag,diag,diag,diag,diag⟩

theorem pure_chain_iff (sol : rf_solution Q e K L) (c : pure_chain K L P R) : R ↔ P := by
  obtain ⟨k,l⟩ := pure_record_tables sol
  exact ⟨pure_chain_read c,c (fun T => P → T) id
    (fun _ f p => pure_record_write k (f p)) (fun _ f p => pure_record_write l (f p))⟩

theorem pure_register (P : Prop) (proof : P) :
    ∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
      rf_solution G E U V → ∀ T, pure_chain U V P T → T :=
  fun _ _ _ _ _ sol _ c => (pure_chain_iff sol c).mpr proof

/-- Every endpoint is readable and may be recorded on either face. -/
theorem pure_chain_extend (sol : rf_solution Q e K L) (c : pure_chain K L P R) :
    (R ↔ P) ∧
    (pure_chain K L P (pure_record K R) ∧ (pure_record K R ↔ P)) ∧
    (pure_chain K L P (pure_record L R) ∧ (pure_record L R ↔ P)) :=
  ⟨pure_chain_iff sol c,⟨(pure_chain_next c).1,pure_chain_iff sol (pure_chain_next c).1⟩,
    ⟨(pure_chain_next c).2,pure_chain_iff sol (pure_chain_next c).2⟩⟩

/-- The entire recovery rule can itself be recorded to arbitrary depth. -/
theorem pure_chain_return (sol : rf_solution Q e K L) :
    ∀ T, pure_chain K L
      (∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
        rf_solution G E U V → ∀ P R, pure_chain U V P R → (R ↔ P)) T → T :=
  pure_register _ (fun _ _ _ _ _ h _ _ c => pure_chain_iff h c) X Q e K L sol

#print axioms pure_record_same
#print axioms pure_record_blank
#print axioms pure_record_pull
#print axioms pure_record_neutral
#print axioms pure_record_zero
#print axioms pure_record_cut
#print axioms pure_record_live
#print axioms pure_record_total
#print axioms pure_record_ready
#print axioms pure_record_carry
#print axioms pure_record_tables
#print axioms pure_record
#print axioms pure_chain
#print axioms pure_chain_start
#print axioms pure_chain_next
#print axioms pure_chain_append
#print axioms pure_record_read
#print axioms pure_chain_read
#print axioms pure_record_write
#print axioms pure_chain_iff
#print axioms pure_register
#print axioms pure_chain_extend
#print axioms pure_chain_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

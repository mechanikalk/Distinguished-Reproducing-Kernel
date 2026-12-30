import SignedExactMiddle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {Q : X → X → Prop} {e o f : X} {K L : X → X → X → Prop}

variable {x y z a b c r t : X}

/-- An actual contact distinguishes each nonblank scalar from all the
    other scalars. Its position can be read without a transverse point. -/
theorem hs_local_probe (s : hs_exact_local Q e o) (ea : Aligned Q e a) :
    a=o ∨ ∃ t, Aligned Q e t ∧ Q a t ∧
      ∀ b, Aligned Q e b → (Q b t ↔ b=a) ∧ (b=a ∨ b≠a) := by
  obtain ⟨_,_,access,_,_⟩ := hs_exact_local_base s
  have copy := s
  obtain ⟨_,zero,_,_,root,swap,_⟩ := copy
  have pin : DistinctAxis Q e := (hs_exact_exchange_joint zero root swap).1
  rcases access ea with row|⟨H,J,h,ha⟩
  · exact .inl (pin (rw_exact pin (hs_axis_zero zero e)) (am_rev row))
  obtain ⟨i,_,k,ke,⟨_,_,p,ei,_⟩,⟨_,_,q,ik,_⟩⟩ := hs_exact_local_middle s
  have ek := (q.1.2.2 ik e).mp ((p.1.2.2 ei e).mp am_unit)
  obtain ⟨t,kt⟩ := h.2.1.1 k
  have hit := h.2.2 ha kt (s.1 _ _ ke)
  refine .inr ⟨t,(h.2.1.2.2 kt e).mp ek,hit,?_⟩
  intro b eb
  have ab := total_aligned_flip ((h.1.2.2 ha b).mp (total_aligned_flip eb))
  refine ⟨⟨fun bt => pin (rw_exact pin ea) (am_rev (ge_touch ab hit bt)),?_⟩,?_⟩
  · rintro rfl
    exact hit
  obtain ⟨z,az,zb⟩ := ab
  rcases az with eq|miss
  · subst z
    exact .inl (pin (rw_exact pin ea) (am_rev zb))
  exact .inr (fun eq => miss ⟨t,hit,(zb t).mpr (eq.symm ▸ hit)⟩)

/-- Agreement on scalar probes suffices for literal equality. -/
theorem hs_local_separate (s : hs_exact_local Q e o)
    (ea : Aligned Q e a) (eb : Aligned Q e b)
    (same : ∀ t, Aligned Q e t → (Q a t ↔ Q b t)) : a=b := by
  rcases hs_local_probe s ea with za|⟨t,et,hit,d⟩
  · rcases hs_local_probe s eb with zb|⟨t,et,hit,_⟩
    · exact za.trans zb.symm
    exact (s.2.1 t (za ▸ (same t et).mpr hit)).elim
  exact ((d b eb).1.mp ((same t et).mp hit)).symm

theorem hs_local_unique (s : hs_exact_local Q e o)
    (p : ap_value Q e o x y a) (q : ap_value Q e o x y b) : a=b := by
  apply hs_local_separate s p.1 q.1
  intro t et
  have act : ∃ u, am_mul Q e o t y u := by
    rcases (hs_exact_local_base s).2.2.1 et with row|⟨H,J,h,ht⟩
    · exact ⟨o,.inl ⟨am_rev row,am_refl⟩⟩
    obtain ⟨u,yu⟩ := h.1.1 y
    exact ⟨u,.inr ⟨H,J,h,ht,yu⟩⟩
  obtain ⟨_,m⟩ := act
  exact (p.2 m).symm.trans (q.2 m)

/-- If y is moved from e, pull x back by the partner movement.
    The order test identifies both ways of rescaling the contact. -/
theorem hs_local_pull (s : hs_exact_local Q e o) (ex : Aligned Q e x)
    {H J : X → X → Prop} (h : pmv_pair Q H J) (hy : H e y) (ax : J a x) :
    ap_value Q e o x y a := by
  obtain ⟨_,off,access,prod,_⟩ := hs_exact_local_base s
  have pair := sc_swap s.1 (rw_motion_reflect s.1 access off h)
  refine ⟨(h.2.1.2.2 ax e).mpr ex,?_⟩
  intro t b m
  have et : Aligned Q e t := by
    rcases m with ⟨to',_⟩|⟨_,_,p,ht,_⟩
    · exact am_along (hs_axis_zero s.2.1 e) (am_rev to')
    exact (p.1.2.2 ht e).mp am_unit
  obtain ⟨c,tc⟩ := h.1.1 t
  obtain ⟨_,_,left,right⟩ := prod t y et ((h.1.2.2 hy e).mp am_unit)
  have eq := ((left b).mp m).trans ((right c).mp (.inr ⟨_,_,h,hy,tc⟩)).symm
  subst c
  exact (pair.2.2 ax tc).symm

/-- With a transverse point, evaluate at the recovered middle mark
    and return its value to the original reference using the partner. -/
theorem hs_local_transfer (s : hs_exact_local Q e o) (full : hs_exact_exchange Q e o)
    (x y : X) : ∃ a, ap_value Q e o x y a ∧ (x=y → a=o → x=o) := by
  obtain ⟨i,path⟩ := hs_exact_local_middle s
  obtain ⟨scan,live⟩ := hs_exact_exchange_forward full
  obtain ⟨_,_,all⟩ := (hs_exact_scan_split scan).resolve_right
    (fun collapse => live ((collapse e).symm ▸ s.2.1))
  obtain ⟨_,_,j,N,D,U,w⟩ := all i path
  obtain ⟨u,au,_⟩ := ap_total (ixc_restore w) x y
  obtain ⟨_,_,_,⟨H,J,h,ei,_⟩,_⟩ := path
  obtain ⟨a,au'⟩ := h.2.1.2.1 u
  obtain ⟨pin,off,access,_,_⟩ := hs_exact_local_base s
  have pair := sc_swap s.1 (rw_motion_reflect s.1 access off h)
  have ea := (h.2.1.2.2 au' e).mpr
    (total_aligned_flip ((h.1.2.2 ei u).mpr (total_aligned_flip au.1)))
  refine ⟨a,⟨ea,?_⟩,?_⟩
  · intro t b m
    rcases m with ⟨to',bo⟩|⟨A,B,p,et,yb⟩
    · exact ⟨fun q => (s.2.1 x ((bo x).mp (s.1 _ _ q))).elim,
        fun q => (s.2.1 a ((to' a).mp (s.1 _ _ q))).elim⟩
    obtain ⟨v,iv⟩ := p.1.1 i
    obtain ⟨z,tz⟩ := h.1.1 t
    have eq := s.2.2.2.2.2.1 H J A B h p e i v t z (.inl rfl) ei iv et tz
    subst z
    exact (au.2 (.inr ⟨A,B,p,iv,yb⟩)).trans (pair.2.2 au' tz).symm
  rintro rfl rfl
  have uo := (sc_origin pair au').mp s.2.1
  have xo := (ah_anisotropic (ixc_restore w) au).mp (hs_shift_blank uo s.2.1)
  exact (pin x).mp (hs_axis_zero (Q := Q) (o := x) (fun t hit => s.2.1 t ((xo t).mp hit)))

/-- Every pair is testable already. Only an input off the line calls
    for the full construction, supplying its own transverse witness. -/
theorem hs_local_pairing (s : hs_exact_local Q e o) (x y : X) :
    ∃ a, Aligned Q e a ∧ (∀ b, ap_value Q e o x y b ↔ b=a) ∧
      (Q x y ↔ Q a e) ∧ (x=y → (a=o ↔ x=o)) := by
  have find : ∃ a, ap_value Q e o x y a := by
    have extend (b : X) (miss : ¬ Aligned Q e b) : ∃ a, ap_value Q e o x y a := by
      obtain ⟨a,p,_⟩ := hs_local_transfer s (hs_exact_local_iff.mpr ⟨s,b,miss⟩) x y
      exact ⟨a,p⟩
    rcases hs_exact_local_decide s x with ex|nx
    · rcases hs_exact_local_decide s y with ey|ny
      · obtain ⟨_,_,access,prod,_⟩ := hs_exact_local_base s
        rcases access ey with row|⟨H,J,h,hy⟩
        · refine ⟨o,hs_axis_zero s.2.1 e,?_⟩
          intro t u m
          have et : Aligned Q e t := by
            rcases m with ⟨to',_⟩|⟨_,_,p,ht,_⟩
            · exact am_along (hs_axis_zero s.2.1 e) (am_rev to')
            exact (p.1.2.2 ht e).mp am_unit
          obtain ⟨_,_,left,right⟩ := prod t y et ey
          have uo := ((left u).mp m).trans ((right o).mp (.inl ⟨am_rev row,am_refl⟩)).symm
          subst u
          exact ⟨fun q => (s.2.1 x (s.1 _ _ q)).elim,fun q => (s.2.1 t q).elim⟩
        obtain ⟨a,ax⟩ := h.2.1.2.1 x
        exact ⟨a,hs_local_pull s ex h hy ax⟩
      exact extend y ny
    exact extend x nx
  obtain ⟨a,p⟩ := find
  refine ⟨a,p.1,fun b => ⟨fun q => hs_local_unique s q p,fun eq => eq.symm ▸ p⟩,p.2 am_one_left,?_⟩
  intro eq
  constructor
  · intro ao
    apply ((hs_exact_local_base s).1 x).mp
    apply hs_axis_zero
    intro t xt
    apply hs_exact_local_possible s
    intro full
    obtain ⟨b,q,k⟩ := hs_local_transfer s full x y
    exact s.2.1 t ((k eq ((hs_local_unique s q p).trans ao)) ▸ xt)
  intro xo
  apply hs_local_unique s p
  refine ⟨hs_axis_zero s.2.1 e,?_⟩
  intro t b _
  exact ⟨fun h => (s.2.1 b (xo ▸ h)).elim,fun h => (s.2.1 t h).elim⟩

/-- One scalar contact recovers the whole binary relation. -/
theorem hs_local_contact (s : hs_exact_local Q e o) :
    ∃ k, Aligned Q e k ∧ Q k e ∧
      ∀ x y, (Q x y ↔ ap_value Q e o x y k) ∧ (Q x y ∨ ¬ Q x y) := by
  obtain ⟨_,off,_,_,_⟩ := hs_exact_local_base s
  have ne : e≠o := fun eq => off (eq.symm ▸ hs_col_blank s.2.1)
  obtain ⟨k,ek,hit,_⟩ := (hs_local_probe s (a := e) am_unit).resolve_left ne
  have ke := s.1 _ _ hit
  have copy := s
  obtain ⟨_,zero,_,_,root,swap,_⟩ := copy
  have pin : DistinctAxis Q e := (hs_exact_exchange_joint zero root swap).1
  refine ⟨k,ek,ke,?_⟩
  intro x y
  obtain ⟨a,ea,read,test,_⟩ := hs_local_pairing s x y
  have iff' : Q x y ↔ k=a := by
    refine test.trans ⟨?_,fun eq => eq ▸ ke⟩
    intro ae
    obtain ⟨_,_,h,ha⟩ := ((hs_exact_local_base s).2.2.1 ea).resolve_left
      (fun row => zero e ((row e).mpr ae))
    have ka := (h.1.2.2 ha k).mp (total_aligned_flip ek)
    exact pin (rw_exact pin ea) (ge_touch ka ke ae)
  refine ⟨iff'.trans (read k).symm,?_⟩
  rcases hs_local_probe s ek with ko|⟨_,_,_,d⟩
  · exact (zero e (ko ▸ ke)).elim
  rcases (d a ea).2 with eq|miss
  · exact .inl (iff'.mpr eq.symm)
  exact .inr (fun xy => miss (iff'.mp xy).symm)

#print axioms hs_local_probe
#print axioms hs_local_separate
#print axioms hs_local_unique
#print axioms hs_local_pull
#print axioms hs_local_transfer
#print axioms hs_local_pairing
#print axioms hs_local_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

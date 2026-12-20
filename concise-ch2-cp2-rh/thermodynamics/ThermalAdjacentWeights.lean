import ThermalIntervalFamily

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A nonzero step multiplies the initial form diagonal by a factor
    strictly above the unit for every positive denominator count. -/
theorem thermal_adjacent_rise (w : rw_marked Q e o f M D P)
    (nb : ¬ SameRow Q b o) (nx : ¬ SameRow Q x o)
    (step : WeightedStep Q e o K L a b x y q R S V)
    (row : ShellRow Q e o K L y H T E C J)
    (ph : ro_positive Q e o h) (hk : am_mul Q e o h H k) : ro_less Q e o h k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,first,last,_,_,_,hb,_⟩ := step
  obtain ⟨d',xx,_⟩ := ap_total w x x
  have pd : ro_positive Q e o d' := ⟨ro_diag w xx,fun eq => nx ((ah_anisotropic w xx).mp eq)⟩
  have ed := (shell_equations (m:=o) w xx).1.mp first.1
  have high := ro_lt_rows w (rpow_above w ⟨d',pd,ed⟩ hb nb) am_refl (hs_unique w last.1 row.1)
  exact (ro_dilate w ph (am_one_right w (ad_axis w hk)) hk).mp high

/-- Both measured increments on a strict interval are positive.
    The second follows from the actual amplitude at its outer point. -/
theorem thermal_adjacent_positive (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (row : ShellRow Q e o K L x h t d c j) (row' : ShellRow Q e o K L z H T E C J)
    (first : StepLoss Q e o d c Y B A F) (last : StepLoss Q e o E C Y B G N)
    (lt : ro_less Q e o h H) (mass : ShellWeight Q e o K L Y B h d j H m)
    (pv : ro_positive Q e o v) (vm : am_mul Q e o v m l) (ln : ro_less Q e o l n) :
    ro_positive Q e o m ∧ ro_positive Q e o n := by
  obtain ⟨_,pg,_,same⟩ := (thermal_weight_iff w k' l' two three eu sy rb row row' first last lt).1
  have pm := ro_pos_transfer w pg (am_rev ((same m).mp mass))
  exact ⟨pm,(ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_times w pv pm vm)) ln)⟩

/-- Three measured endpoints, their two raw and weighted increments,
    and the amplitude power at their shared boundary. -/
def CutReadings (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b Z U G W z z₁ z₂ x y w₁ w₂ m₁ m₂ p : X) : Prop :=
  ∃ i₀ i₁ i₂ q₀ q₁ q₂ R₀ S₀ V₀ R₁ S₁ V₁ R₂ S₂ V₂ p₁,
    WeightedStep Q e o K L a b z i₀ q₀ R₀ S₀ V₀ ∧
    WeightedStep Q e o K L a b z₁ i₁ q₁ R₁ S₁ V₁ ∧
    WeightedStep Q e o K L a b z₂ i₂ q₂ R₂ S₂ V₂ ∧
    Amplitude Q e o K z₁ o p₁ ∧ rpow_at Q e o p₁ a p ∧
    (∃ d₀ c₁ d₁ c₂ d₂, K z z d₀ ∧ K x x c₁ ∧ K z₁ z₁ d₁ ∧ K y y c₂ ∧ K z₂ z₂ d₂ ∧
      am_mul Q e o d₀ c₁ d₁ ∧ am_mul Q e o d₁ c₂ d₂) ∧
    ∃ H₀ T₀ E₀ C₀ J₀ H₁ T₁ E₁ C₁ J₁ H₂ T₂ E₂ C₂ J₂
      F₀ B₀ F₁ B₁ F₂ B₂ A₀ Y₀ A₁ Y₁ A₂ Y₂,
      ShellRow Q e o K L i₀ H₀ T₀ E₀ C₀ J₀ ∧
      ShellRow Q e o K L i₁ H₁ T₁ E₁ C₁ J₁ ∧
      ShellRow Q e o K L i₂ H₂ T₂ E₂ C₂ J₂ ∧
      ro_less Q e o H₀ H₁ ∧ ro_less Q e o H₁ H₂ ∧
      ShellWeight Q e o K L G W H₀ E₀ J₀ H₁ w₁ ∧
      ShellWeight Q e o K L G W H₁ E₁ J₁ H₂ w₂ ∧
      StepLoss Q e o E₀ C₀ G W F₀ B₀ ∧ StepLoss Q e o E₁ C₁ G W F₁ B₁ ∧
      StepLoss Q e o E₂ C₂ G W F₂ B₂ ∧ IntrinsicSum Q F₀ w₁ F₁ ∧ IntrinsicSum Q F₁ w₂ F₂ ∧
      StepLoss Q e o R₀ S₀ Z U A₀ Y₀ ∧ StepLoss Q e o R₁ S₁ Z U A₁ Y₁ ∧
      StepLoss Q e o R₂ S₂ Z U A₂ Y₂ ∧ IntrinsicSum Q A₀ m₁ A₁ ∧ IntrinsicSum Q A₁ m₂ A₂

/-- When only the starting point and the two factors are named,
    the other endpoints are supplied by their diagonal products. -/
def MeasuredCut (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b Z U G W z x y w₁ w₂ m₁ m₂ p : X) : Prop :=
  ∃ z₁ z₂, CutReadings Q e o K L a b Z U G W z z₁ z₂ x y w₁ w₂ m₁ m₂ p

/-- At every start and for any two nonzero steps, the shared amplitude
    power separates the two mass per weight ratios. Both pairs of
    increments use exactly the same three measured endpoints. -/
theorem thermal_adjacent_weights (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a) :
    ∃ Z U N G W, ModeReading Q e o K L a b Z U N ∧
      (∃ r s g, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e g o ∧
        am_mul Q e o s G g ∧ am_mul Q e o r W g) ∧
      ∀ z x y, ¬ SameRow Q x o → ¬ SameRow Q y o →
        ∃ w₁ w₂ m₁ m₂ p l u, ro_positive Q e o w₁ ∧ ro_positive Q e o w₂ ∧
          ro_positive Q e o m₁ ∧ ro_positive Q e o m₂ ∧ ro_positive Q e o p ∧
          am_mul Q e o w₁ p l ∧ am_mul Q e o w₂ p u ∧
          ro_less Q e o l m₁ ∧ ro_less Q e o m₂ u ∧
          MeasuredCut Q e o K L a b Z U G W z x y w₁ w₂ m₁ m₂ p := by
  obtain ⟨Z,U,N,G,W,read,raw,steps,intervals⟩ := thermal_interval_family w k' l' ca cb nb bd low
  refine ⟨Z,U,N,G,W,read,raw,?_⟩
  obtain ⟨_,_,_,two,three,eu,sg,rw⟩ := raw
  intro z x y nx ny
  obtain ⟨i₀,q₀,R₀,S₀,V₀,start⟩ := steps z
  obtain ⟨ix,qx,Rx,Sx,Vx,sx⟩ := steps x
  obtain ⟨iy,qy,Ry,Sy,Vy,sy⟩ := steps y
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rx,_,_,_,_,_,_,_,_,_,_,_,_,_,_,left⟩ :=
    intervals x ix qx Rx Sx Vx nx sx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ry,_,_,_,_,_,_,_,_,_,_,_,_,_,_,right⟩ :=
    intervals y iy qy Ry Sy Vy ny sy
  obtain ⟨z₁,i₁,q₁,R₁,S₁,V₁,d₀,c₁,d₁,H₀,T₀,E₀,C₀,J₀,_,_,_,_,_,_,p₁,_,p,
    A₀,Y₀,_,_,F₀,B₀,_,_,w₁,m₁,l,_,k₀,kx,k₁,dc₁,mid,row₀,row₁',hh₁,_,amp₁,
    _,pa₁,_,loss₀,loss₁',raw₀,_,weight₁',_,sum₁',pl,_,lm,_⟩ := left z i₀ q₀ R₀ S₀ V₀ start
  obtain ⟨z₂,i₂,q₂,R₂,S₂,V₂,_,c₂,d₂,H₁,T₁,E₁,C₁,J₁,H₂,T₂,E₂,C₂,J₂,_,_,_,_,
    A₁,Y₁,A₂,Y₂,F₁,B₁,F₂,B₂,w₂,m₂,_,u,k₁',ky,k₂,dc₂,stop,row₁,row₂,hh₂,amp₁',amp₂,
    pa₁',pa₂,_,loss₁,loss₂,raw₁,raw₂,weight₂,fm₂,sum₂,pl₂,pu',lm₂,mu⟩ :=
      right z₁ i₁ q₁ R₁ S₁ V₁ mid
  -- The two witnesses for the middle diagonal and amplitude agree on rows.
  have dEq := (compact_entries w k').2.1 _ _ _ _ k₁' k₁
  have join₂ := am_move w dc₂ dEq am_refl am_refl
  obtain ⟨zero,amp₀⟩ := thermal_identity w k' l'
  have one := thermal_amp_mul w k' zero.2.2.1 k₁ k₁ am_one_left amp₀ amp₁ amp₁'
  have pp := rpow_congr w pa₁ pa₁' (am_congr w am_one_left one am_refl am_refl) am_refl
  have pu := am_move w pu' (am_rev pp) am_refl am_refl
  have pos := rpow_positive w ((thermal_amplitude w k' k₁).2 _ amp₁).1 pa₁
  have pos₂ := rpow_positive w ((thermal_amplitude w k' k₂).2 _ amp₂).1 pa₂
  have eq := hs_unique w row₁'.1 row₁.1
  have lt₁ := thermal_adjacent_rise w nb nx sx rx (compact_positive w row₀.1)
    (am_move w hh₁ am_refl am_refl eq)
  have lt₂ := thermal_adjacent_rise w nb ny sy ry (compact_positive w row₁.1) hh₂
  have weight₁ : ShellWeight Q e o K L G W H₀ E₀ J₀ H₁ w₁ := by
    obtain ⟨i,h,t,a,b,j,k,n,m,r,row,hh,loss,dm,jn,mr⟩ := weight₁'
    exact ⟨i,h,t,a,b,j,k,n,m,r,row,am_move w hh am_refl am_refl eq,loss,dm,jn,mr⟩
  have fm₁ := thermal_weight_end w k' l' row₀ row₁ raw₀ raw₁ weight₁
  obtain ⟨pw₁,pm₁⟩ := thermal_adjacent_positive w k' l' two three eu sg rw row₀ row₁
    raw₀ raw₁ lt₁ weight₁ pos pl lm
  obtain ⟨pw₂,pm₂⟩ := thermal_adjacent_positive w k' l' two three eu sg rw row₁ row₂
    raw₁ raw₂ lt₂ weight₂ pos₂ pl₂ lm₂
  -- The weighted cumulative readings share their middle value as well.
  have lossCopy := loss₁'
  obtain ⟨_,_,_,rz,su,_⟩ := lossCopy
  obtain ⟨_,_,_,only⟩ := thermal_step_loss w (ad_axis w rz) (ad_axis w su) Z U
  have agree := am_trans (only _ _ loss₁').1 (am_rev (only _ _ loss₁).1)
  have sum₁ := (ag_rows w am_refl am_refl agree).mp sum₁'
  exact ⟨w₁,w₂,m₁,m₂,p,l,u,pw₁,pw₂,pm₁,pm₂,pos,aq_comm w pl (am_star_axis w (ro_self w pw₁.1)),
    aq_comm w pu (am_star_axis w (ro_self w pw₂.1)),lm,mu,
    z₁,z₂,i₀,i₁,i₂,q₀,q₁,q₂,R₀,S₀,V₀,R₁,S₁,V₁,R₂,S₂,V₂,p₁,start,mid,stop,amp₁,pa₁,
    ⟨d₀,c₁,d₁,c₂,d₂,k₀,kx,k₁,ky,k₂,dc₁,join₂⟩,
    H₀,T₀,E₀,C₀,J₀,H₁,T₁,E₁,C₁,J₁,H₂,T₂,E₂,C₂,J₂,
    F₀,B₀,F₁,B₁,F₂,B₂,A₀,Y₀,A₁,Y₁,A₂,Y₂,
    row₀,row₁,row₂,lt₁,lt₂,weight₁,weight₂,raw₀,raw₁,raw₂,fm₁,fm₂,
    loss₀,loss₁,loss₂,sum₁,sum₂⟩

#print axioms thermal_adjacent_rise
#print axioms thermal_adjacent_positive
#print axioms CutReadings
#print axioms MeasuredCut
#print axioms thermal_adjacent_weights
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

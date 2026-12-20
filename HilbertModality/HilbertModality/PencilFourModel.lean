import HilbertModality.HigherModalityBounds

/-! Normal forms for four-variable pencils with a distinguished radical vector. -/
noncomputable section
namespace HilbertModality.Pencil4
open Module Conics

abbrev U := ℂ × V
abbrev Bi := U →ₗ[ℂ] U →ₗ[ℂ] ℂ
abbrev Slot := Option Bool
abbrev Label := (Code × Slot × Slot) ⊕
  (Bool × Bool × Bool × Bool × Bool × Slot × Slot × Slot)

def co : Slot → ℂ → ℂ
  | none, v => v
  | some i, _ => bit i

def rep : Label → ℂ → U → W
  | .inl (k,a,b), v, (r,p) => model k p + (co a v*r^2,co b v*r^2)
  | .inr (a,b,c,d,e,f,g,h), v, (r,t,x,y) =>
    (bit a*t^2+bit b*x^2+bit c*y^2+bit d*t*x+bit e*t*y,
     r*t+co f v*x^2+co g v*x*y+co h v*y^2)

theorem co_line (i : Slot) (u : ℂ) : co i u = co i 0 + u*(co i 1-co i 0) := by
  cases i <;> simp [co]

theorem rep_line (k : Label) (u : ℂ) (v : U) :
    rep k u v = rep k 0 v + u • (rep k 1 v-rep k 0 v) := by
  rcases v with ⟨r,t,x,y⟩
  rcases k with ⟨k,a,b⟩|⟨a,b,c,d,e,f,g,h⟩ <;>
    simp only [rep,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    simp only [co_line _ u] <;> constructor <;> ring

def Covered (P : U → W) : Prop :=
  ∃ (k : Label) (u : ℂ) (g : U ≃ₗ[ℂ] U) (h : W ≃ₗ[ℂ] W), ∀ v, P (g v) = h (rep k u v)

theorem step {P Q : U → W} {f : U → U} {k : W → W} (hf : InvertibleMap f)
    (hk : InvertibleMap k) (hd : Covered Q)
    (h : ∀ r t x y : ℂ, P (f (r,t,x,y)) = k (Q (r,t,x,y))) : Covered P := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hk
  obtain ⟨i,u,g,t,ht⟩ := hd
  refine ⟨i,u,g.trans a,t.trans b,fun v ↦ ?_⟩
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,ha,hb,← ht]
  exact h _ _ _ _

theorem pairCo (a b : ℂ) :
    ∃ (p : ℂ) (i j : Slot) (u : ℂ), p ≠ 0 ∧ a = p*co i u ∧ b = p*co j u := by
  by_cases ha : a = 0
  · exact ⟨1,some false,none,b,one_ne_zero,by simp [ha,co,bit],by simp [co]⟩
  exact ⟨a,some true,none,b/a,ha,by simp [co,bit],(mul_div_cancel₀ _ ha).symm⟩

theorem tripleCo (a b c : ℂ) (h : a = 0 ∨ b = 0 ∨ c = 0) :
    ∃ (p : ℂ) (i j k : Slot) (u : ℂ), p ≠ 0 ∧ a = p*co i u ∧ b = p*co j u ∧
      c = p*co k u := by
  rcases h with rfl|rfl|rfl
  · obtain ⟨p,i,j,u,hp,h1,h2⟩ := pairCo b c
    exact ⟨p,some false,i,j,u,hp,by simp [co,bit],h1,h2⟩
  · obtain ⟨p,i,j,u,hp,h1,h2⟩ := pairCo a c
    exact ⟨p,i,some false,j,u,hp,h1,by simp [co,bit],h2⟩
  obtain ⟨p,i,j,u,hp,h1,h2⟩ := pairCo a b
  exact ⟨p,i,j,some false,u,hp,h1,h2,by simp [co,bit]⟩

theorem extend (P : V → W) (hP : Done P) (w : W) :
    Covered (fun v : U ↦ P v.2 + v.1^2 • w) := by
  obtain ⟨k,g,h,he⟩ := hP
  obtain ⟨p,i,j,u,hp,h1,h2⟩ := pairCo (h.symm w).1 (h.symm w).2
  have hw : h.symm w = p • (co i u,co j u) := Prod.ext h1 h2
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq p⁻¹ (show 0 < 2 by decide)
  have hn : q ≠ 0 := by
    intro h0
    apply inv_ne_zero hp
    rw [← hq,h0];norm_num
  let s := LinearEquiv.smulOfNeZero ℂ ℂ q hn
  refine ⟨.inl (k,i,j),u,s.prodCongr g,h,?_⟩
  rintro ⟨r,v⟩
  change P (g v) + (q*r)^2 • w = h (model k v + (co i u*r^2,co j u*r^2))
  rw [he,map_add,add_right_inj,← h.symm_apply_eq,map_smul,hw,smul_smul,mul_pow,hq]
  rw [mul_right_comm,inv_mul_cancel₀ hp,one_mul]
  simp [Prod.ext_iff,mul_comm]

def binary (a b c x y : ℂ) := a*x^2+b*x*y+c*y^2

def marked (a b c d e f g h : ℂ) : U → W
  | (r,t,x,y) => (a*t^2+b*x^2+c*y^2+d*t*x+e*t*y,r*t+binary f g h x y)

theorem dropR {P : U → W} {a b c d e f g h : ℂ}
    (u v w : ℂ) (hP : ∀ r t x y, P (r,t,x,y) =
      (a*t^2+b*x^2+c*y^2+d*t*x+e*t*y,r*t+binary f g h x y+t*(u*t+v*x+w*y)))
    (hd : Covered (marked a b c d e f g h)) : Covered P := by
  have hf : InvertibleMap
      (fun z : U ↦ (z.1-(u*z.2.1+v*z.2.2.1+w*z.2.2.2),z.2)) := by
    apply gl
    · intros;simp [Prod.ext_iff];ring
    · intros;simp [Prod.ext_iff];ring
    rintro ⟨r,t,x,y⟩ hz
    simp [Prod.ext_iff] at hz ⊢
    obtain ⟨hr,rfl,rfl,rfl⟩ := hz
    simp_all
  refine step hf gl_id hd ?_
  intro r t x y
  rw [hP]
  simp [marked]
  ring

theorem markedEnd (a b c d e : Bool) (f g h : ℂ)
    (hs : f = 0 ∨ g = 0 ∨ h = 0) :
    Covered (marked (bit a) (bit b) (bit c) (bit d) (bit e) f g h) := by
  obtain ⟨p,i,j,k,u,hp,hf,hg,hh⟩ := tripleCo f g h hs
  let s := LinearEquiv.smulOfNeZero ℂ ℂ p hp
  obtain ⟨L,hL⟩ := lower one_ne_zero hp 0
  refine ⟨.inr (a,b,c,d,e,i,j,k),u,s.prodCongr (LinearEquiv.refl ℂ V),L,?_⟩
  rintro ⟨r,t,x,y⟩
  rw [hL]
  change marked _ _ _ _ _ _ _ _ (p*r,t,x,y) = _
  simp [marked,rep,binary,hf,hg,hh]
  ring

theorem markedBits (a b c d e : Bool) (f g h : ℂ)
    (hs : b = true ∨ c = true ∨ g = 0) :
    Covered (marked (bit a) (bit b) (bit c) (bit d) (bit e) f g h) := by
  obtain ⟨q,hq⟩ : ∃ q : ℂ, f-q*bit b = 0 ∨ g = 0 ∨ h-q*bit c = 0 := by
    rcases hs with rfl|rfl|hg
    · exact ⟨f,.inl (by simp [bit])⟩
    · exact ⟨h,.inr (.inr (by simp [bit]))⟩
    exact ⟨0,.inr (.inl hg)⟩
  let Q : U → W := fun ⟨r,t,x,y⟩ ↦ (bit a*t^2+bit b*x^2+bit c*y^2+bit d*t*x+bit e*t*y,
    r*t+binary (f-q*bit b) g (h-q*bit c) x y+t*(-q*bit a*t+ -q*bit d*x+ -q*bit e*y))
  have hd : Covered Q := dropR (-q*bit a) (-q*bit d) (-q*bit e)
    (fun _ _ _ _ ↦ rfl) (markedEnd a b c d e _ _ _ hq)
  refine step gl_id (lower one_ne_zero one_ne_zero q) hd ?_
  intro r t x y
  simp [Q,marked,binary]
  ring

theorem translate {R S : ℂ} (hR : R ≠ 0) (hS : S ≠ 0) (u v : ℂ) :
    InvertibleMap (fun z : U ↦ (z.1,z.2.1,R*z.2.2.1+u*z.2.1,S*z.2.2.2+v*z.2.1)) := by
  apply gl
  · intros;simp [Prod.ext_iff];constructor <;> ring
  · intros;simp [Prod.ext_iff];constructor <;> ring
  rintro ⟨r,t,x,y⟩ hz
  simp [Prod.ext_iff] at hz ⊢
  obtain ⟨rfl,rfl,hx,hy⟩ := hz
  simp [hR,hS] at hx hy
  simp [hx,hy]

theorem axis (b : Bool) (d : ℂ) (hd : b = true → d = 0) :
    ∃ (u : ℂ) (k : Bool), u ≠ 0 ∧ bit b*u^2 = bit b ∧ d*u = bit k := by
  cases b
  · by_cases h : d = 0
    · exact ⟨1,false,one_ne_zero,by simp,by simp [bit,h]⟩
    exact ⟨d⁻¹,true,inv_ne_zero h,by simp [bit],mul_inv_cancel₀ h⟩
  exact ⟨1,false,one_ne_zero,by simp,by simp [hd rfl,bit]⟩

theorem scaling (a : ℂ) (b c : Bool) (d e f g h : ℂ)
    (hd : b = true → d = 0) (he : c = true → e = 0)
    (hs : b = true ∨ c = true ∨ g = 0) :
    Covered (marked a (bit b) (bit c) d e f g h) := by
  obtain ⟨s,i,hn,hi⟩ := scaled a
  obtain ⟨u,j,hu,hb,hj⟩ := axis b (d*s) (by intro h;rw [hd h,zero_mul])
  obtain ⟨v,k,hv,hc,hk⟩ := axis c (e*s) (by intro h;rw [he h,zero_mul])
  have hg : b = true ∨ c = true ∨ g*u*v = 0 := by
    rcases hs with hb|hc|rfl
    · exact .inl hb
    · exact .inr (.inl hc)
    simp
  let G := (LinearEquiv.smulOfNeZero ℂ ℂ (s⁻¹) (inv_ne_zero hn)).prodCongr
    ((LinearEquiv.smulOfNeZero ℂ ℂ s hn).prodCongr
      ((LinearEquiv.smulOfNeZero ℂ ℂ u hu).prodCongr (LinearEquiv.smulOfNeZero ℂ ℂ v hv)))
  refine step (f := G) ⟨G,fun _ ↦ rfl⟩ gl_id
    (markedBits i b c j k (f*u^2) (g*u*v) (h*v^2) hg) ?_
  intro r t x y
  change marked _ _ _ _ _ _ _ _ (s⁻¹*r,s*t,u*x,v*y) = _
  simp only [marked,binary,id_eq,Prod.mk.injEq]
  constructor
  · linear_combination t^2*hi + x^2*hb + y^2*hc + t*x*hj + t*y*hk
  linear_combination r*t*inv_mul_cancel₀ hn

theorem markedAll (a : ℂ) (b c : Bool) (d e f g h : ℂ)
    (hs : b = true ∨ c = true ∨ g = 0) :
    Covered (marked a (bit b) (bit c) d e f g h) := by
  let u := -d/2
  let v := -e/2
  let a' := a+bit b*u^2+bit c*v^2+d*u+e*v
  let d' := d+2*bit b*u
  let e' := e+2*bit c*v
  let p := f*u^2+g*u*v+h*v^2
  let q := 2*f*u+g*v
  let z := 2*h*v+g*u
  have hd : b = true → d' = 0 := by intro hb;simp [d',hb,bit,u];ring
  have he : c = true → e' = 0 := by intro hc;simp [e',hc,bit,v];ring
  let Q : U → W := fun ⟨r,t,x,y⟩ ↦ (a'*t^2+bit b*x^2+bit c*y^2+d'*t*x+e'*t*y,
    r*t+binary f g h x y+t*(p*t+q*x+z*y))
  have hc : Covered Q := dropR p q z (fun _ _ _ _ ↦ rfl)
    (scaling a' b c d' e' f g h hd he hs)
  refine step (translate one_ne_zero one_ne_zero u v) gl_id hc ?_
  intro r t x y
  simp only [marked,Q,binary,id_eq,Prod.mk.injEq,a',d',e',p,q,z]
  constructor <;> ring
end HilbertModality.Pencil4

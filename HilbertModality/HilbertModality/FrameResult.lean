import HilbertModality.FrameDrop

noncomputable section
namespace HilbertModality.Rows.Frame
open TopLayer Lex
variable {H : HF} {R : System} {k n b i j s t : ℕ}

def adjust (n k b s i : ℕ) : Row :=
  (if i = 0 then (1:ℂ) else s) • point (one n) (k+1) +
    (if b < n then (s:ℂ) else 0) • point (pt n b) (k+1)

def family (H : HF) (R : System) (n k b s : ℕ) :=
  rays H R k axis (adjust n k b s)

theorem bound (n k b s i) : Bounded n (adjust n k b s i) := by
  intro a ha
  rw [adjust,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,(oneActive _).bound _ _ ha,
    (active _ _).bound _ _ ha,smul_zero,smul_zero,add_zero]

theorem atMix {a : W} (ha : Mixed n a) (hc : a.card = k+1) (b s i) :
    adjust n k b s i a = if i = 0 then 1 else (s:ℂ) := by
  rw [adjust,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,point_at _ hc,point_at _ hc,ev_one ha.1,
    smul_eq_mul,mul_one]
  by_cases he : b < n
  · rw [ax he,ha.2,smul_zero,add_zero]
  rw [if_neg he,zero_smul,add_zero]

theorem atPure (hb : b < n) (k s) :
    adjust n k b s 0 (b ::ₘ pure b k) = 1 + (s:ℂ) := by
  have he : (b ::ₘ pure b k).card = k+1 := by simp
  rw [adjust,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,point_at _ he,point_at _ he,
    if_pos hb,ax hb,ev_cons,ev_cons,ev_pure,ev_pure]
  simp [one,axis,hb]

section
variable (h : Setup H R n k b)
include h

theorem edit (s) : Edit R (k+1) b (adjust n k b s) := by
  refine ⟨fun _ _ ↦ ((point_support _ _).smul _).add ((point_support _ _).smul _),?_⟩
  intro i _ j
  have := h.deg
  have hp : point (pt n b) k ∈ hull R k := by
    rcases h.size.eq_or_lt with rfl|hl
    · rw [last];exact finalPoint h
    rw [ax hl];exact index h hl
  rw [Nat.add_sub_cancel,adjust,map_add,map_smul,map_smul,point_shift _ (by omega),
    point_shift _ (by omega)]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (finalPoint h)))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hp))

theorem fan (hd : b ≤ coeff H (k+2)) : Fan H R k (k+1) b axis :=
  ⟨h.adm,h.deg.trans (Nat.le_succ _),Nat.le_succ _,le_rfl,h.count,h.small,
    hd,h.base,fun _ hi ↦ index h (hi.trans_le h.size),fun i _ ↦ diffAxis i⟩

end

section
variable {B : Model H (family H R n k b s)} {C : Model H (family H R n k b t)}
variable {u : Arrow B C} {A : Subst n} {c : ℂ}
variable (h : Setup H R n k b) (hd : b ≤ coeff H (k+2))
variable (hu : u.Has A) (ha : ∀ j, j < n → act A (axis j) = c • axis j)
include h hd hu ha

theorem product (hi : i < b) {w : W} (hw : w.card = k)
    (he : ∀ j, j < b → ev (axis j) w = 0) (hj : j ≠ i) (hb : fits n (j ::ₘ w)) :
    c ^ height H i * adjust n k b s i (j ::ₘ w) = c ^ (k+1) * adjust n k b t i (j ::ₘ w) := by
  rw [(fan h hd).single (edit h t) (edit h s) hi hu (ha _ (hi.trans_le h.size))
    (by simpa using hw) he j (by simp [axis,hj]) (Nat.lt_succ_self _),
    scalar_pull le_rfl ha hb (bound _ _ _ _ _),Multiset.card_cons,hw]

theorem weight (hi : i < b) : c ^ height H i * (if i = 0 then 1 else (s:ℂ)) =
    c ^ (k+1) * (if i = 0 then 1 else (t:ℂ)) := by
  have hn := h.dim
  have he : ∃ j, j < n ∧ j ≠ i := by
    by_cases hh : i = 0
    · exact ⟨1,by omega,by omega⟩
    exact ⟨0,by omega,by omega⟩
  obtain ⟨j,hj,hij⟩ := he
  have hm := sample_mixed hn k
  have hb : Mixed n (j ::ₘ sample k) := by
    refine ⟨fun a h' ↦ ?_,fun l ↦ by rw [ev_cons,hm.2,mul_zero]⟩
    rcases Multiset.mem_cons.mp h' with rfl|hh
    · exact hj
    exact hm.1 _ hh
  have hl := sample_card h.deg
  have hh := product h hd hu ha hi hl (fun j _ ↦ hm.2 j) hij hb.1
  rwa [atMix hb (by simp [hl]),atMix hb (by simp [hl])] at hh

theorem recover (hc : c ≠ 0) : s = t := by
  have he := weight h hd hu ha h.pos
  simp at he
  have hn := h.dim;have hp := h.pos;have hk := h.deg
  by_cases hb : 1 < b
  · have hh := weight h hd hu ha hb
    simp only [if_neg (by decide : (1:ℕ) ≠ 0)] at hh
    exact scale_nat hc ((fan h hd).level hp) he hh
  have hs : b < n := by omega
  have hx : fits n (b ::ₘ pure b k) := by
    intro j hj
    rcases Multiset.mem_cons.mp hj with rfl|hh
    · exact hs
    exact (mem_box.mp (axis_box k hs)).2 _ hh
  have hv (j) (hj : j < b) : ev (axis j) (pure b k) = 0 := by
    simp [axis,Ne.symm hj.ne,show k ≠ 0 by omega]
  have hh := product h hd hu ha hp (pure_card b k) hv hp.ne' hx
  rw [atPure hs,atPure hs,he] at hh
  exact_mod_cast add_left_cancel (mul_left_cancel₀ (pow_ne_zero _ hc) hh)

end

theorem lower (h : Setup H R n k b) : ModalityAtLeast H 1 := by
  by_cases hd : b ≤ coeff H (k+2)
  · have hr := fan h hd
    refine mark h (family H R n k b) (fun s ↦ hr.valid (edit h s)) ?_
      (fun s B ↦ hr.letters (edit h s) h.low B) ?_
    · intro _ _ hl
      rw [family,rays,if_pos hl]
    intro _ _ _ _ _ _ hu _ hc ha
    exact recover h hd hu ha hc
  exact shallow h (lt_of_not_ge hd)

theorem ternary (ha : Admissible H) (hn : embDim H = 3) (hq : coeff H 2 = 4)
    (hp : 0 < coeff H 3) (hb : coeff H 3 ≤ 3) : ModalityAtLeast H 1 := by
  let R := place (lex H) 2 (points (pt 3) 2 4)
  apply lower (R := R) (n := 3) (k := 2) (b := coeff H 3)
  refine ⟨ha,by decide,le_rfl,.inr le_rfl,?_,?_,?_,hp,hb,hb,rfl⟩
  · rw [show R 1 = lex H 1 from rfl,lex_first,hn]
  · rfl
  apply lex_insert (n := 3) ha le_rfl hn.ge
  · rw [hq]
    exact ⟨_,rfl,full (by decide) le_rfl⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨point_support _ _,(active _ _).bound _⟩

theorem binary (ha : Admissible H) (hn : embDim H = 2) (hq : coeff H 2 = 3)
    (hc : coeff H 3 = 3) (hk : 3 ≤ k) (ht : coeff H k = 3)
    (hp : 0 < coeff H (k+1)) (hb : coeff H (k+1) ≤ 2) : ModalityAtLeast H 1 := by
  have hr : Layered H (lastDegree H) (join H (lex H) 2 (pt 2)) := by
    apply join_layered ha (by decide) hc.le (lex_layered ha 2)
    · intro i _
      exact in_box (n := 2) (lex_cover (by decide) hq.ge)
        (point_support _ _) ((active _ _).bound _)
    intro j q hj he
    change q ≤ coeff H 3 at he
    by_cases h3 : q = 3
    · subst q;exact ⟨_,rfl,full (by decide) hj.le⟩
    have he' : points (pt 2) j q = points axis j q := by
      unfold points
      apply congrArg Set.range
      funext i
      rw [ax (by omega)]
    rw [he']
    exact axes_size (by omega) _
  have he : k ≤ lastDegree H := by
    by_contra! h
    rw [beyond h] at ht
    omega
  apply lower (R := join H (lex H) 2 (pt 2)) (n := 2) (k := k) (b := coeff H (k+1))
  refine ⟨ha,le_rfl,by omega,.inl hk,?_,?_,?_,hp,hb,by omega,rfl⟩
  · rw [join,if_pos (by decide),lex_first,hn]
  · rw [join,if_neg (by omega),ht]
  exact ⟨fun _ h1 h2 ↦ hr.size _ h1 (h2.trans he),
    fun _ h1 h2 ↦ hr.homogeneous _ h1 (h2.trans he),
    fun _ h1 h2 ↦ hr.step _ h1 (h2.trans he)⟩
end HilbertModality.Rows.Frame

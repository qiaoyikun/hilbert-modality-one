import HilbertModality.BinaryQuarticDrop

/-! Corrections on the surviving lines when a plateau of fours ends. -/
noncomputable section
namespace HilbertModality.Rows.QuarticDrop
open Module Fibers TopLayer Lex Gap.Pencil
variable {H : HF} {d : ℕ} {q : ℕ} {s : Vec 2}

def amplitude (z : ℂ) (i : ℕ) := if i = 0 then 1 else z

def corr (d : ℕ) (p : ℕ → Point) (z : ℂ) (i : ℕ) :=
  amplitude z i • point (p 3) (d+1) + z • point (p 2) (d+1)

def system (H : HF) (d : ℕ) (p : ℕ → Point) (z : ℂ) :=
  rays H (join H (lex H) 3 p) d p (corr d p z)

theorem uniform (h : Shape H d q) (hs : s ∈ domain) (ht : q ≤ coeff H (d+2)) :
    Fan H (base H s) d (d+1) q (p s) := by
  have hd := h.depth
  have hu := h.small
  exact ⟨h.adm,by omega,by omega,le_rfl,h.next,by omega,ht,layered h hs,
    fun _ hi ↦ mem h (by omega) _,fun _ hi ↦ apart hs (by omega)⟩

theorem inside (s : Vec 2) (z d i) : InBox 2 (d+1) (corr d (p s) z i) :=
  ((InBox.point (LineVar.active _ _)).smul _).add ((InBox.point (LineVar.active _ _)).smul _)

theorem edit (h : Shape H d q) (s : Vec 2) (z) : Edit (base H s) (d+1) q (corr d (p s) z) := by
  have hd := h.depth
  refine ⟨fun i _ ↦ (inside s z d i).supp,?_⟩
  intro i _ j
  rw [corr,map_add,map_smul,map_smul,point_shift _ (by omega),point_shift _ (by omega),
    Nat.add_sub_cancel]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem h (by decide) _)))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem h (by decide) _)))

theorem varies (h : Shape H d q) (ht : q ≤ coeff H (d+2)) :
    Vary H domain (fun s ↦ system H d (p s) (s 1)) := by
  intro k hk he
  by_cases hl : k ≤ d
  · exact rows h (fun x hx ↦ (uniform h hx ht).valid (edit h x (x 1)))
      (fun _ _ hi ↦ if_pos hi) hk hl
  refine ⟨fun s i ↦ tip H (p s) (corr d (p s) (s 1)) k i.val,?_,
    fun s _ ↦ by simp [system,rays,hl]⟩
  intro i a
  simp only [tip,Pi.add_apply]
  apply (point_poly (pt_poly 4 i.val) k a).add
  by_cases hh : k = height H i.val
  · simp only [if_pos hh,corr,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hh' : PolyOn id fun s : Vec 2 ↦ amplitude (s 1) i.val := by
      by_cases hi : i.val = 0
      · simp only [amplitude,hi,if_true];exact PolyOn.const _ _
      simp only [amplitude,if_neg hi];exact PolyOn.coord _ _
    exact (hh'.mul (point_poly (pt_poly 4 3) _ _)).add
      ((PolyOn.coord id 1).mul (point_poly (pt_poly 4 2) _ _))
  simp only [if_neg hh]
  exact PolyOn.const _ _

variable {z w c : ℂ} {A : Subst 2}

theorem same (hd : 4 ≤ d) (s : Vec 2) (i : ℕ) (hi : i < 3) :
    ev (p s i) (binaryWord d 1) = (1:ℂ)*ev (p s i) (binaryWord d 2) := by
  have h₁ : d-1 ≠ 0 := by omega
  have h₂ : d-2 ≠ 0 := by omega
  interval_cases i <;>
    norm_num [binary_ev,p,pts,LineVar.pt,LineVar.posn,axis,h₁,h₂]

theorem eval_corr (hd : 4 ≤ d) (s : Vec 2) (z : ℂ) (i j l : ℕ) (hl : l ≤ 2) :
    corr d (p s) z i (j ::ₘ binaryWord d l) =
      amplitude z i*(p s 3 j * s 0 ^ l) + z * p s 2 j := by
  have hc : (j ::ₘ binaryWord d l).card = d+1 := by simp [binary_card (by omega : l ≤ d)]
  rw [corr,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    point_at _ hc,point_at _ hc,ev_cons,ev_cons,binary_ev,binary_ev]
  norm_num [p,pts,LineVar.pt,LineVar.posn,Gap.Pencil.slope,axis]

theorem pull_corr (hd : 4 ≤ d) (s : Vec 2) (z : ℂ) (i j l : ℕ) (hj : j < 2) (hl : l ≤ 2)
    (hc : ∀ i < 2, act A (axis i) = c • axis i) :
    pull A (j ::ₘ binaryWord d l) (corr d (p s) z i) =
      c^(d+1)*(amplitude z i*(p s 3 j * s 0 ^ l) + z * p s 2 j) := by
  have hc' : fits 2 (j ::ₘ binaryWord d l) := by simp [fits,hj];exact binary_fits _ _
  rw [scalar_pull le_rfl hc hc' (inside _ _ _ _).bound,Multiset.card_cons,
    binary_card (by omega),eval_corr hd _ _ _ _ _ hl]

theorem normalize (h : Shape H d q) (hs : s ∈ domain) (ht : q ≤ coeff H (d+2))
    {B : Model H (system H d (p s) z)} {C : Model H (system H d (p s) w)}
    {u : Arrow B C} (hA : u.Has A) (hc : ∀ i < 2, act A (axis i) = c • axis i)
    (i j : ℕ) (hi : i < q) (hj : j < 2)
    (he : act A (p s i) = c • p s i) (hz : p s i j = 0) :
    c^height H i * amplitude z i = c^(d+1) * amplitude w i := by
  have hd := h.depth
  have hq := h.small
  obtain ⟨r,hr⟩ := (uniform h hs ht).compare hi hA he (edit h s w) (edit h s z)
    (binary_card (by omega : 1 ≤ d)) (binary_card (by omega : 2 ≤ d))
      (fun _ hi ↦ same hd s _ (hi.trans_le hq))
  specialize hr j (by omega)
  simp only [Nat.add_sub_cancel] at hr
  rw [hz,zero_mul,eval_corr hd _ _ _ _ _ (by decide),eval_corr hd _ _ _ _ _ (by decide),
    pull_corr hd _ _ _ _ _ hj (by decide) hc,pull_corr hd _ _ _ _ _ hj (by decide) hc] at hr
  have h3 : p s 3 j ≠ 0 := by
    interval_cases j <;> norm_num [p,pts,LineVar.pt,LineVar.posn,Gap.Pencil.slope,axis,hs.1]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h3 hs.1) (sub_ne_zero.mpr hs.2.symm))
  linear_combination hr

theorem compare (h : Shape H d q) (hs : s ∈ domain) (ht : q ≤ coeff H (d+2))
    {B : Model H (system H d (p s) z)} {C : Model H (system H d (p s) w)}
    {u : Arrow B C} (hA : u.Has A) (hn : c ≠ 0)
    (hc : ∀ i < 2, act A (axis i) = c • axis i) :
    z^(height H 0-(d+1)) = w^(height H 0-(d+1)) := by
  have h0 : act A (p s 0) = c • p s 0 := hc 1 (by decide)
  have h1 : act A (p s 1) = c • p s 1 := by
    simpa [p,pts,LineVar.pt,LineVar.posn] using hc 0 (by decide)
  have e := normalize h hs ht hA hc 0 0 h.pos (by decide) h0 (by simp [p,pts,LineVar.pt,axis])
  simp [amplitude] at e
  by_cases hq : 1 < q
  · have f := normalize h hs ht hA hc 1 1 hq (by decide) h1
      (by norm_num [p,pts,LineVar.pt,LineVar.posn,axis])
    simp [amplitude] at f
    exact scale_pow hn ((uniform h hs ht).level h.pos) e f
  have hd := h.depth
  have hz (j : ℕ) (hj : j < q) : ev (p s j) (binaryWord d 0) = 0 := by
    rw [show j = 0 by omega]
    simp [binary_ev,p,pts,LineVar.pt,axis,show d ≠ 0 by omega]
  have hh := (uniform h hs ht).read_single (edit h s w) (edit h s z) h.pos hA h0
    (binary_card (by omega : 0 ≤ d)) hz 0 (by simp [p,pts,LineVar.pt,axis]) (by omega)
  simp only [Nat.add_sub_cancel] at hh
  rw [eval_corr hd _ _ _ _ _ (by decide),pull_corr hd _ _ _ _ _ (by decide) (by decide) hc,
    e] at hh
  apply congrArg (· ^ _)
  apply add_left_cancel (a := p s 3 0)
  simpa [amplitude,show p s 2 0 = 1 by norm_num [p,pts,LineVar.pt,axis]] using
    mul_left_cancel₀ (pow_ne_zero _ hn) hh

theorem repeated (h : Shape H d q) (ht : q ≤ coeff H (d+2)) : ModalityAtLeast H 2 := by
  have hm : d+1 < height H 0 := le_height (h.pos.trans_le ht)
  refine count (T := fun s ↦ system H d (p s) (s 1)) h
    (fun s hs ↦ (uniform h hs ht).valid (edit h s (s 1)))
    (varies h ht) (fun _ _ hi ↦ if_pos hi)
    (fun s B ↦ (uniform h s.property ht).letters (edit h s _) (first h s) B)
    (Nat.sub_pos_of_lt hm) ?_
  intro s hs t _ h0
  dsimp only
  rw [show p t = p s by simp [p,pts,Gap.Pencil.slope,h0]]
  exact fun _ _ _ _ hu _ ↦ compare h hs ht hu

theorem lower (h : Shape H d q) : ModalityAtLeast H 2 := by
  rcases lt_or_ge (coeff H (d+2)) q with ht|ht
  · exact strict_lower h ht
  exact repeated h ht
end HilbertModality.Rows.QuarticDrop

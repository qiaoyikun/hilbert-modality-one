import HilbertModality.LayerBound

/-!
# Cancelling a degree-one socle summand

After adjoining one annihilating direction, an isomorphism need not
preserve the chosen splitting. A hyperplane containing the square and
avoiding both extra lines is a common complement.
-/

noncomputable section
namespace HilbertModality.Socle
open Module TopLayer
variable {b d : ℕ} (E : Vec b ≃ₗ[ℂ] Vec d × ℂ) {β γ : Law d}

def includeVec : Vec d →ₗ[ℂ] Vec b := E.symm.toLinearMap.comp (LinearMap.inl ℂ _ _)
def forget : Vec b →ₗ[ℂ] Vec d := (LinearMap.fst ℂ _ _).comp E.toLinearMap
def last : Vec b →ₗ[ℂ] ℂ := (LinearMap.snd ℂ _ _).comp E.toLinearMap
def extra : Vec b := E.symm (0,1)

@[simp] theorem forget_include (x : Vec d) : forget E (includeVec E x) = x := by
  change (E (E.symm (x,0))).1 = x
  rw [E.apply_symm_apply]

@[simp] theorem forget_extra : forget E (extra E) = 0 := by
  change (E (E.symm (0,1))).1 = 0
  rw [E.apply_symm_apply]

@[simp] theorem last_include (x : Vec d) : last E (includeVec E x) = 0 := by
  change (E (E.symm (x,0))).2 = 0
  rw [E.apply_symm_apply]

@[simp] theorem last_extra : last E (extra E) = 1 := by
  change (E (E.symm (0,1))).2 = 1
  rw [E.apply_symm_apply]

theorem ker_forget {x : Vec b} (h : forget E x = 0) : x = last E x • extra E := by
  apply E.injective
  rw [map_smul,extra,E.apply_symm_apply]
  apply Prod.ext
  · simpa using (show (E x).1 = 0 from h)
  · change (E x).2 = last E x * 1
    rw [mul_one]
    rfl

def extend (β : Law d) : Law b :=
  LinearMap.mk₂ ℂ (fun x y ↦ includeVec E (β (forget E x) (forget E y)))
    (by intros; simp only [map_add, LinearMap.add_apply])
    (by intros; simp only [map_smul, LinearMap.smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul])

theorem ext_mul (β : Law d) (x y : Vec b) :
    extend E β x y = includeVec E (β (forget E x) (forget E y)) := rfl

theorem inc_mul (β : Law d) (x y : Vec d) :
    includeVec E (β x y) = extend E β (includeVec E x) (includeVec E y) := by
  rw [ext_mul,forget_include,forget_include]

theorem powers (β : Law d) (t : ℕ) :
    powerFromOne (extend E β) (t+1) = (powerFromOne β (t+1)).map (includeVec E) := by
  induction t with
  | zero =>
    rw [powerFromOne,powerFromOne,powerFromOne,powerFromOne,Submodule.map_span]
    apply congrArg (Submodule.span ℂ)
    ext z
    constructor
    · rintro ⟨x,y,_,rfl⟩
      exact ⟨_,⟨forget E x,forget E y,Submodule.mem_top,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,y,_,rfl⟩,rfl⟩
      exact ⟨_,_,Submodule.mem_top,inc_mul E β x y⟩
  | succ t ih =>
    conv_rhs => rw [powerFromOne]
    rw [powerFromOne,ih,Submodule.map_span]
    apply congrArg (Submodule.span ℂ)
    ext z
    constructor
    · rintro ⟨x,_,⟨y,hy,rfl⟩,rfl⟩
      rw [ext_mul,forget_include]
      exact ⟨_,⟨forget E x,y,hy,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,y,hy,rfl⟩,rfl⟩
      exact ⟨_,_,⟨y,hy,rfl⟩,inc_mul E β x y⟩

theorem separator (g : Vec b ≃ₗ[ℂ] Vec b)
    (hg : ∀ x y, g (extend E β x y) = extend E γ (g x) (g y)) :
    ∃ l : Vec b →ₗ[ℂ] ℂ, l (extra E) ≠ 0 ∧ l (g (extra E)) ≠ 0 ∧
      ∀ x y, l (extend E γ x y) = 0 := by
  let a := last E
  let c := (last E).comp g.symm.toLinearMap
  have ha : a (extra E) = 1 := last_extra E
  have hc : c (g (extra E)) = 1 := by simp [c]
  have h1 (x y) : a (extend E γ x y) = 0 := last_include E _
  have h2 (x y) : c (extend E γ x y) = 0 := by
    obtain ⟨x,rfl⟩ := g.surjective x
    obtain ⟨y,rfl⟩ := g.surjective y
    rw [← hg]
    simp [c,ext_mul]
  by_cases h : a (g (extra E)) = 0
  · by_cases h' : c (extra E) = 0
    · exact ⟨a+c, by simp [ha,h'], by simp [h,hc], by simp [h1,h2]⟩
    exact ⟨c,h',hc.symm ▸ one_ne_zero,h2⟩
  exact ⟨a,ha.symm ▸ one_ne_zero,h,h1⟩

theorem cancel (h : extend E γ ∈ lawOrbit (extend E β)) : γ ∈ lawOrbit β := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨l,hl,hl',hm⟩ := separator E g hg
  let G := g.toLinearMap.comp (includeVec E)
  let k := (l (g (extra E)))⁻¹ • (l.comp G)
  let F := G - k.smulRight (g (extra E))
  have hF (x) : F x = g (includeVec E x) - k x • g (extra E) := rfl
  have hL (x) : l (F x) = 0 := by
    rw [hF,map_sub,map_smul,smul_eq_mul]
    change l (G x) - ((l (g (extra E)))⁻¹ * l (G x)) * l (g (extra E)) = 0
    rw [mul_comm _ (l (g (extra E))),← mul_assoc,mul_inv_cancel₀ hl',one_mul,sub_self]
  let f := (forget E).comp F
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_
    have he := ker_forget E (x := F x) hx
    have hz := hL x
    rw [he,map_smul,smul_eq_mul] at hz
    rw [(mul_eq_zero.mp hz).resolve_right hl,zero_smul] at he
    rw [hF,sub_eq_zero,← map_smul] at he
    have hh := congrArg (forget E) (g.injective he)
    simpa using hh
  refine ⟨LinearEquiv.ofBijective f ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩, ?_⟩
  have hmul (x y) : F (β x y) = extend E γ (F x) (F y) := by
    have hz : k (β x y) = 0 := by
      change _ * l (g (includeVec E (β x y))) = 0
      rw [inc_mul,hg,hm,mul_zero]
    rw [hF,hz,zero_smul,sub_zero,inc_mul,hg]
    conv_rhs => rw [hF,hF,← map_smul,← map_smul,← map_sub,← map_sub,← hg]
    rw [← hg]
    simp [ext_mul]
  intro x y
  change forget E (F (β x y)) = γ (forget E (F x)) (forget E (F y))
  rw [hmul,ext_mul,forget_include]

end HilbertModality.Socle

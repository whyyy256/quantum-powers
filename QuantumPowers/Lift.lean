module

public import QuantumPowers.Singular
public import QuantumPowers.Stopping

@[expose] public section

/-! Realization without extracting roots in the coefficient algebra. -/
namespace QuantumPowers.Lift
open Module Submodule
open scoped Fin.NatCast
variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]
variable {q : K} {k r : ℕ} [NeZero r]

abbrev Grid (k r : ℕ) := Fin k → Fin r

def move (s : Grid k r) (i : Fin k) (n : ℕ) :=
  Function.update s i (s i + (n : Fin r))

theorem move_self (s : Grid k r) (i : Fin k) (n : ℕ) :
    (move s i n i).val = ((s i).val+n)%r := by
  simp only [move,Function.update_self,Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]

theorem move_other (s : Grid k r) {i j : Fin k} (h : j ≠ i) (n : ℕ) :
    move s i n j = s j := Function.update_of_ne h _ _

theorem moves (s : Grid k r) {i j : Fin k} (h : i ≠ j) :
    move (move s i 1) j 1 = move (move s j 1) i 1 := by
  unfold move
  rw [Function.update_of_ne h.symm,Function.update_of_ne h,Function.update_comm h]

noncomputable def phase (q : K) (s : Grid k r) (i : Fin k) :=
  ∏ j ∈ Finset.Ioi i, q^(s j).val

theorem phase_unchanged (q : K) (s : Grid k r) {i j : Fin k} (h : i ≤ j) (n : ℕ) :
    phase q (move s i n) j = phase q s j := by
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [move_other s (ne_of_gt (lt_of_le_of_lt h (Finset.mem_Ioi.mp hl)))]

theorem phase_step (hq : IsPrimitiveRoot q r) (s : Grid k r) {i j : Fin k} (h : i < j) :
    phase q (move s j 1) i = q * phase q s i := by
  have mem := Finset.mem_Ioi.mpr h
  have powmod (n : ℕ) : q^(n%r) = q^n := by rw [hq.eq_orderOf,pow_mod_orderOf]
  unfold phase
  rw [← Finset.mul_prod_erase _ _ mem,← Finset.mul_prod_erase _ (fun l => q^(s l).val) mem,
    move_self,powmod,pow_succ',mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [move_other s (Finset.mem_erase.mp hl).1]

noncomputable def op (r : ℕ) [NeZero r] (q : K) (b : Fin k → B) (i : Fin k) :
    Module.End K (Grid k r → B) where
  toFun f s := phase q s i • (b i ^ (if r ∣ (s i).val+1 then 1 else 0 : ℕ) * f (move s i 1))
  map_add' f g := by ext s; simp [mul_add,smul_add]
  map_smul' c f := by ext s; simp [smul_comm c]

theorem op_apply (q : K) (b : Fin k → B) (i : Fin k) (f : Grid k r → B) (s : Grid k r) :
    op r q b i f s =
      phase q s i • (b i ^ (if r ∣ (s i).val+1 then 1 else 0 : ℕ) * f (move s i 1)) := rfl

theorem exchange (hq : IsPrimitiveRoot q r) (b : Fin k → B) {i j : Fin k} (h : i < j) :
    op r q b j * op r q b i = q • (op r q b i * op r q b j) := by
  apply LinearMap.ext
  intro f
  funext s
  simp only [mul_apply_eq_comp,LinearMap.smul_apply,Pi.smul_apply,op_apply]
  rw [phase_step hq s h,phase_unchanged q s h.le,move_other s h.ne,move_other s h.ne',
    moves s h.ne,mul_smul_comm,mul_smul_comm,smul_smul,smul_smul,smul_smul,
    mul_left_comm (b j ^ _)]
  congr 1
  ring

theorem iter (q : K) (b : Fin k → B) (i : Fin k) (f : Grid k r → B) (s : Grid k r) (n : ℕ) :
    (op r q b i ^ n) f s =
      phase q s i ^ n • (b i ^ (((s i).val+n)/r) * f (move s i n)) := by
  induction n generalizing f with
  | zero => simp [move,Nat.div_eq_of_lt (s i).isLt]
  | succ n ih =>
    have ms : move (move s i n) i 1 = move s i (n+1) := by
      simp [move,add_assoc]
    rw [pow_succ,mul_apply_eq_comp,ih,op_apply,ms,phase_unchanged q s le_rfl,
      move_self,mul_smul_comm,smul_smul,← mul_assoc,← pow_add,← Nat.add_assoc,
      Nat.succ_div,pow_succ]
    simp only [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]

noncomputable def diag (K : Type*) [Field K] [Algebra K B] (k r : ℕ) :
    B →ₐ[K] Module.End K (Grid k r → B) :=
  (Algebra.lmul K _).comp (Pi.constAlgHom K (Grid k r) B)

theorem full_turn (hq : IsPrimitiveRoot q r) (b : Fin k → B) (i : Fin k) :
    op r q b i ^ r = diag K k r (b i) := by
  apply LinearMap.ext
  intro f
  funext s
  have h : phase q s i ^ r = 1 := by
    unfold phase
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← pow_mul,mul_comm, pow_mul,hq.pow_eq_one,one_pow]
  have turn : move s i r = s := by simp [move]
  rw [iter,h,one_smul,turn,Nat.add_div_right _ (NeZero.pos r),
      Nat.div_eq_of_lt (s i).isLt,zero_add,pow_one]
  rfl

theorem faithful (k r : ℕ) [NeZero r] : Function.Injective (diag (B := B) K k r).toLinearMap := by
  intro u v h
  have e : u * 1 = v * 1 := congrArg
    (fun g : Module.End K (Grid k r → B) => g (fun _ => 1) (fun _ => 0)) h
  simpa using e

theorem map_gens {D : Type*} [Ring D] [Algebra K D] (f : B →ₐ[K] D) (bs : List B) :
    gens K (bs.map f) = (gens K bs).map f.toLinearMap := by
  induction bs with
  | nil => simp [gens]
  | cons y bs ih =>
    rw [List.map_cons,gens,gens,ih,Submodule.map_sup,Submodule.map_span,Set.image_singleton]
    rfl

/-- Lift arbitrary units from a commutative algebra to a quantum family.
No algebraic closure or choice of r-th roots is needed. -/
theorem realize (hq : IsPrimitiveRoot q r) (bs : List B) (units : ∀ b ∈ bs, IsUnit b) :
    ∃ xs : List (Module.End K (Grid bs.length r → B)),
      xs.length = bs.length ∧ family q xs ∧ (∀ x ∈ xs, IsUnit x) ∧
      ∀ t, centerDims K xs r t = finrank K ↥(gens K bs ^ t) := by
  let F := diag (B := B) K bs.length r
  refine ⟨List.ofFn (op r q bs.get), List.length_ofFn, ?_, ?_, ?_⟩
  · exact List.pairwise_ofFn.mpr fun _ _ h => exchange hq bs.get h
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    apply (isUnit_pow_iff (NeZero.ne r)).mp
    rw [full_turn hq]
    exact (units _ (bs.get_mem i)).map F
  · intro t
    have e : (List.ofFn (op r q bs.get)).map (·^r) = bs.map F := by
      rw [List.map_ofFn,show (fun x => x^r) ∘ op r q bs.get = F ∘ bs.get from
        funext (fun i => full_turn hq bs.get i),← List.map_ofFn,List.ofFn_get]
    rw [centerDims,e,map_gens,← Submodule.map_pow,map_rank _ (faithful _ _)]

theorem size [FiniteDimensional K B] (k r : ℕ) :
    finrank K (Grid k r → B) = r^k * finrank K B := by
  rw [finrank_pi_fintype]
  simp [Grid]

end QuantumPowers.Lift

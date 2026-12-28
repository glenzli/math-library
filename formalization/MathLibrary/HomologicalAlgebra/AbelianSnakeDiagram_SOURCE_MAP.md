# HA chapter 1: four exact Mathlib reuses and concrete snake input adapter



Fixed Git revision: `83557766cc91383beb8d514e1de88083b5494b33`; independent audit R02 `a8eb2c963e9919fe82d1f8d7f753b37198a88932`. Entire chapter exact HEAD/R02/worktree bytes, SHA256 `777880ed1e591d8d65db023d306fc09e0cb853a05cd377effc61ee2a93b29502`. Five separate previously unindexed objects; no source edits or answer records (these are textbook theorem statements, not exercises).



## 命题 1.4 (mathlib)

Exact source lines 62–66, SHA256 `277c26cef0568bd6e7c83808312f896174eb3338c92a6e9ddaa6972c7625b99e`, id `ha-ch01-proposition-04`.

命题1.4五项结论均直接复用 Mathlib：单/满与核/余核零对象的充要条件、单态射是余核的核、满态射是核的余核、同时单满则同构。

整个第一章固定 Git base 83557766cc91383beb8d514e1de88083b5494b33、独立审校 R02 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 HEAD、工作树逐字完全一致；任意 [Abelian C]，两条 Preadditive iff 与原文准确对应；Abelian.monoIsKernelOfCokernel 与 epiIsCokernelOfKernel 分别给出保留原态射和实际 cokernel.π/kernel.ι 的 IsLimit/IsColimit，不只对象同构。Balanced 由 Abelian 的标准实例链提供，isIso_of_mono_of_epi 真正导出同构。匿名例逐项实际 pinned Lean 编译，无重写已有声明。



## 引理 1.6 (mathlib)

Exact source lines 76–80, SHA256 `db0bce6cade856c283abdd8980b3c8dac5ce72df39d8de31e0ba045b7b222b29`, id `ha-ch01-lemma-06`.

任意阿贝尔范畴中满态射沿任意态射的拉回存在，第二投影为满态射；完全 Mathlib 直接复用。

整个第一章固定 Git base 83557766cc91383beb8d514e1de88083b5494b33、独立审校 R02 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 HEAD、工作树逐字完全一致；Abelian.hasPullbacks 提供实际 HasPullback p x，Abelian.epi_pullback_of_epi_f 在 [Epi p] 下产生 Epi (pullback.snd p x)，对象与投影方向严格对应原文。匿名例核验，无新定义。不额外认领第82行短正合基变与对偶推论。



## 引理 1.7 (mathlib)

Exact source lines 84–86, SHA256 `d98dda968749b2f6599584770a026fb477d8abb04aaf13b36cd59dcfeb95a501`, id `ha-ch01-lemma-07`.

经过实际 Abelian.image 与沿某满态射换基后提升的充要条件，复用 Mathlib 余核 refinement 定理和核泛性质。

整个第一章固定 Git base 83557766cc91383beb8d514e1de88083b5494b33、独立审校 R02 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 HEAD、工作树逐字完全一致；Abelian.image f 字面是 kernel (cokernel.π f)，image.ι 为实际核箭头。存在 z 使 z≫image.ι f=x 等价 x≫cokernel.π f=0（kernel.condition/kernel.lift_ι），后者通过 CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements 精确等价 ∃ T′ e [Epi e] y, e≫x=y≫f。匿名完整等价 Lean 例核验，只有 Mathlib 既有核心声明，不新增重复引理。不另计第88行正合检测推论。



## 定理 1.8 (mathlib)

Exact source lines 90–100, SHA256 `a3f17f679841958c7c9648e5bb10192799d2cf3706f03757b581cafac028e0e4`, id `ha-ch01-theorem-08`.

任意阿贝尔范畴的短五引理，两端同构则中间同构；直接 Mathlib 复用。

整个第一章固定 Git base 83557766cc91383beb8d514e1de88083b5494b33、独立审校 R02 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 HEAD、工作树逐字完全一致；真实 ShortComplex morphism φ 的三个分量及两行 ShortExact 精确表达任意给定两条短正合列和交换图。isIso₂_of_shortExact_of_isIso₁₃ 不要求多余条件，Balanced 由 Abelian 实例链提供；两端 [IsIso] 即获得中间 [IsIso]。完整匿名例编译。与先前练习1.2证明两端 Mono 或 Epi 蕴含相应中间性质是不同的教材源对象。



## 定理 1.9 (proved)

Exact source lines 106–149, SHA256 `7db767cdea2124b4ad06f25557d68d1026b16bd37e6c592c4637b273654d5aef`, id `ha-ch01-theorem-09`.

一般两条短正合行、任意竖直交换图，实际逐分量核/余核以及自然连接态射和首尾零的正合序列，完整适配 Mathlib SnakeInput；不重复蛇引理核心证明。

整个第一章固定 Git base 83557766cc91383beb8d514e1de88083b5494b33、独立审校 R02 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 HEAD、工作树逐字完全一致；AbelianSnakeDiagram.kernelRow/cokernelRow 直接以原三个实际 kernel/cokernel 及 kernel.map/cokernel.map 组成横行，逐箭头复合原包含/商及消去证平方零。snakeInput 从任意 φ:S→T、S/T.ShortExact 具体构造所有四行及三个竖直图箭头，通过 Mathlib isLimitOfIsLimitπ/isColimitOfIsColimitπ 与实际分量泛性质得到整个核、余核，不假设已存在连接态射。connecting 是 Mathlib SnakeInput.δ 在该精确输入上的实际 map；leftMono/rightEpi 对应两端补零的正合，snakeExact 通过真实 SnakeInput.snake_lemma 得内四处 exact。connectingPullbackFormula 真正给出 r≫δ=s≫q_u，其中 r 是原 P=B×_C K_w 的第二投影，s 为真实 SnakeInput.φ₁；connectingFormula 对任意测试对象及两次兼容提升给真实同一公式，包含模范畴代表元公式及其无关性。任意两个交换图之间 u、v 的兼容面 φ≫v=u≫φ′ 诱导逐项实际 kernel.map/cokernel.map，kernelRowMap/cokernelRowMap 验证横箭头自然性，snakeInputMap 验证四行全部交换，connectingNatural 由 Mathlib naturality_δ 得真实 δ≫t_Q=t_K≫δ′。完整源结论及自然性，不重复 Mathlib 蛇引理算法；此新模块只是把源中的任意两行精确接入标准库。



## Exact temporary Lean check for the four direct reuses



These are anonymous examples only; no new declarations are added for already standardized results.



```lean

import MathLibrary.HomologicalAlgebra.AbelianSnakeDiagram
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y T : C} (f : X ⟶ Y)

-- Proposition 1.4: all five clauses use existing library declarations
example : Mono f ↔ IsZero (kernel f) := Preadditive.mono_iff_isZero_kernel f
example : Epi f ↔ IsZero (cokernel f) := Preadditive.epi_iff_isZero_cokernel f
example [Mono f] : IsLimit (KernelFork.ofι f (cokernel.condition f)) :=
  Abelian.monoIsKernelOfCokernel (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)) (cokernelIsCokernel f)
example [Epi f] : IsColimit (CokernelCofork.ofπ f (kernel.condition f)) :=
  Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι f) (kernel.condition f)) (kernelIsKernel f)
example [Mono f] [Epi f] : IsIso f := isIso_of_mono_of_epi _

-- Lemma 1.6
example (p : X ⟶ Y) [Epi p] (x : T ⟶ Y) : HasPullback p x :=
  inferInstance
example (p : X ⟶ Y) [Epi p] (x : T ⟶ Y) : Epi (pullback.snd p x) :=
  Abelian.epi_pullback_of_epi_f p x

-- Lemma 1.7: literal Abelian.image f = kernel (cokernel.π f).
example (x : T ⟶ Y) :
    (∃ z : T ⟶ Abelian.image f, z ≫ Abelian.image.ι f = x) ↔
      ∃ (T' : C) (e : T' ⟶ T) (_ : Epi e) (y : T' ⟶ X), e ≫ x = y ≫ f := by
  have h : (∃ z : T ⟶ Abelian.image f, z ≫ Abelian.image.ι f = x) ↔ x ≫ cokernel.π f = 0 := by
    constructor
    · rintro ⟨z,rfl⟩
      simp [Abelian.image.ι]
    · intro hz
      exact ⟨kernel.lift _ x hz,kernel.lift_ι _ _ _⟩
  exact h.trans ((CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements (cokernelIsCokernel f) x))

-- Theorem 1.8
variable {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂)
example (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)
    [IsIso φ.τ₁] [IsIso φ.τ₃] : IsIso φ.τ₂ :=
  ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ h₁ h₂

```



## Validation



Pinned Lean 4.29.1, Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual independent module compilation and anonymous examples passed. 31 unique axiom reports (15 new adapter declarations, 16 existing declarations) standard only propext, Classical.choice, Quot.sound or none. Four sources status mathlib, one source status proved for the concrete natural snake adapter reusing Mathlib. No new axioms, holes, textbook edits, Git index, refs, commit or push.

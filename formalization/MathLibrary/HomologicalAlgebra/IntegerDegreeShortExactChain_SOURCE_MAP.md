# HA chapter 2: two exact Mathlib reuses and integer-degree short-exact contraction



Fixed Git revision: `83557766cc91383beb8d514e1de88083b5494b33`; independent audit R02 `a8eb2c963e9919fe82d1f8d7f753b37198a88932`. Entire chapter exact HEAD/R02/worktree, SHA256 `2936605fe63b55d422cefdbc451bc1dab7818a3f75566625ece6ba158096fe52`. Three previously unindexed正文 propositions. Published ShortExactChainContraction.lean exact dependency SHA256 `e92a87bd722c64704bc78159073b08cac7620d67c7fb034bc81718adc52cb10b`. No exercise record duplicated.



## 命题 2.4 (mathlib)

Exact source lines 44–53, SHA256 `4c1d51ee59003b1444d8bb82e29fa66e2cd8499e08708f3132a0c024691a238e`, id `ha-ch02-proposition-04`.

实际整数次数链映射诱导实际同调态射且保恒等与复合，完整 Mathlib 复用。

整个第二章固定 Git base 83557766cc91383beb8d514e1de88083b5494b33、独立审校 R02 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 HEAD、工作树逐字完全一致；Mathlib homologyFunctor 在任意 [Abelian A] 的 ChainComplex A ℤ 上，map 字面是 homologyMap；homologyMap_id、homologyMap_comp 给出两条精确等式，homologyπ_naturality 给出真实循环到同调的商箭头交换，核证原文诱导映射，不把抽象函子当代替。匿名例编译，无新增重写标准定理。



## 命题 2.6 (mathlib)

Exact source lines 71–80, SHA256 `74573d8a6485e8c3ca6c4dd6d3b54494fc031e30f76d8774cc950f92b9ee28a5`, id `ha-ch02-proposition-06`.

真实链同伦连接两个整数次数链映射时其所有同调态射完全相同；直接 Mathlib 复用。

整个第二章固定 Git base 83557766cc91383beb8d514e1de88083b5494b33、独立审校 R02 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 HEAD、工作树逐字完全一致；Mathlib Homotopy 是真实 down ℤ 形状的链同伦结构，homologyMap_eq 对任意 n 给精确真实同调态射相等。从任意 [Abelian A]、任意 C,D:ChainComplex A ℤ、f,g 与 h:Homotopy f g 实际匿名核验。不是此前特定循环整数练习，同样不额外认领第86行同伦等价/可缩推论。



## 命题 2.8 (proved)

Exact source lines 92–96, SHA256 `a7da11c7a53eb3933b70b1d9c4327afc6cc21d8a4c5b3e6d0d524dc8eed3bccc`, id `ha-ch02-proposition-08`.

原文整数次数三项短正合链全次无环、可缩当且仅当实际末箭头有右逆：由已验证自然次数三项链精确延拓，复用真实 Mathlib ExtendHomotopy 双向等价。

整个第二章固定 Git base 83557766cc91383beb8d514e1de88083b5494b33、独立审校 R02 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 HEAD、工作树逐字完全一致；教材定义2.1 明确索引 ℤ，因此不能只引用原先练习9.3证明的 ℕ 链就直接称完全形式化。nonnegativeEmbedding 构造 down ℕ→down ℤ 的真实关系充要嵌入 n↦n；intChain 是真实原 natChain 的逐次零延拓。termIso 在每个自然次数 n 给真实项的同构，intChainDifferential 验证 d(n+1,n) 通过这些项同构确实是已有实际 differential（0 为 p、1 为 i、其余零），negativeZero 与 aboveTwoZero 证明正负两侧所有未列次数为零。已有固定 ShortExactChainContraction 模块的 chain_acyclic 对实际 ℕ 三项链逐次正合、contractible_iff_section 对真实恒等→零收缩同伦与末满射截面给双向完整等价；本模块以 intChainAcyclic 用真实 extend_exactAt_iff 保留自然次数正合及 extend_exactAt 得负次正合，构成全整数次数无环。contractionEquiv 是 Mathlib Homotopy.extendEquiv 在同一对恒等与零链映射上的实际双射（extendMap_id/zero），非仅单向保持；intContractibleIffSection 利用此等价与原 Nat 链的真实 iff，精确证明原 ℤ 命题的双向可缩分裂判据。依赖模块已发布字节 SHA256 e92a87bd722c64704bc78159073b08cac7620d67c7fb034bc81718adc52cb10b；没有重新证明旧练习中自然次数链的结论，没有把自然次数链直接冒充整数链，不重复认领旧题。



## Exact anonymous Lean reuses



```lean

import MathLibrary.HomologicalAlgebra.IntegerDegreeShortExactChain
open CategoryTheory HomologicalComplex
noncomputable section
variable {A : Type*} [Category A] [Abelian A]
variable {C D E : ChainComplex A ℤ} (f g : C ⟶ D) (k : D ⟶ E) (n : ℤ)
-- Proposition 2.4: actual homology functor with the canonical quotient relation.
example : (homologyFunctor A (ComplexShape.down ℤ) n).map f = homologyMap f n := rfl
example : homologyMap (𝟙 C) n = 𝟙 _ := homologyMap_id C n
example : homologyMap (f ≫ k) n = homologyMap f n ≫ homologyMap k n := homologyMap_comp f k n
example : C.homologyπ n ≫ homologyMap f n = cyclesMap f n ≫ D.homologyπ n :=
  homologyπ_naturality f n
-- Proposition 2.6: actual homotopy gives equality of actual homology maps.
example (h : Homotopy f g) : homologyMap f n = homologyMap g n :=
  h.homologyMap_eq n

```



## Validation



Pinned Lean 4.29.1, Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual independent module and anonymous exact examples compiled; 22 distinct axioms reports (11 new declarations, 11 existing declarations) all standard only. Source verifier replayed all three exact source records and axiom reports. No new axioms, admitted proofs, textbook edits, shared index, Git refs/index, commit or push.

# 张量代数的实际正规化 bar 零次同调

来源：《同调代数》第 26 章第 26.2 节 [切口合上以后，边界只旋转一个字母](../../../books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md)，推论 26.2 的零次同调断言（固定修订 249ad7078c02f10018d18a209937d21e722cb67f，25–44 行）；该章与历史审校结果 laplace-audit-s4-homological-ch25-36-20261227（树 073b282e641563457cc9cb02eb5a400fa84bf726）相同。章节哈希 d38f6030ca16d02a790f306db1d75e8fac2498c36fd4a26a8f035eeb3823ffbc。正规化链的数学定义参照同一固定修订的第 24.1 节；没有修改第 24 章或其他教材内容。

[Lean 源码](TensorAlgebraHochschildZero.lean) · [局部来源索引](TensorAlgebraHochschildZero_SOURCE_INDEX.jsonl)

## 已证明的真实零次同调

- 对任意域上的结合含幺代数，构造正规化 bar 的 degree 1 张量项和 degree 0 项，分别是 A⊗(A/k1) 与 A。交换子因与单位的交换子为零而下降到第二变量的商，使用 Mathlib 张量泛性质构造线性边界；normalized_boundary_tmul 对任意 a、c 验证 b(a[c])=ac−ca。因此 HH0 定义为此实际正规化 bar 边界的余核，而非另取未经比较的小复形的余核。
- 利用已发表的实际张量代数词基（FreeAlgebraWordCutResolution）与 Mathlib.TensorAlgebra.equivFreeAlgebra，tensor_word_basis_nil、tensor_word_basis_cons 验证空词与实字母乘法，避免把无关系的抽象基当成教材的词基。Mathlib 的 List.IsRotated 与 Cycle α 精确定义了循环词的轨道，包括重复字母。词到旋转类的线性映射杀掉任意交换子，而逆映射取任意轨道代表的同调类。两个线性映射确切互逆。
- tensor_hh0_cycle_equiv_class 给出每个词的实际同调类在轨道基中的坐标；tensor_hh0_degree_basis 和 tensor_hh0_degree_basis_class 在按长度定义的实际同调子空间上证明基及其基向量确为相应词的商类。tensor_hh0_degree_zero_equiv 和 tensor_hh0_degree_zero_unit 给出长度零同调同构于 k 且单位空词送到 1。任意域、任意选定基（包含教材有限维的情况、任意特征）均成立，无除以轨道大小。
- **覆盖界限：** 这是推论 26.2 的完整 HH₀ 子结论，原推论整体记录为 partial。未完成 HH₁ 和高阶 HHᵢ 消失的 Lean 证明，未重证正规化 bar 与非交换包络代数 Tor 比较定理，未把前一模块的投射分解证明冒充已经完成 Hochschild 计算。此前 WordCut 模块的源码与索引均未修改。所有索引证据仅含允许的 propext、Classical.choice、Quot.sound。

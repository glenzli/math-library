# 单祖先分支过程的真实总人数

对象：[第四章命题 4.1、4.2](../../../../books/branching-processes/04_total_progeny_and_cyclic_lemma.md)。
教材修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`；全章 SHA-256 `ba85fee0848c2a448179d15a42afc34c5694e0dd096bc1d54ef843b7942d33ad`，与独立审查结果 `review-s3-branching-processes-01-12-result` 的树 `083c09d9b60ecfa0da121702cf13f266519eb53b` 及当前章节字节相同。索引记录固定版本、精确行范围和全文、片段摘要；使用书籍章 ID 加对象编号定位，未声称存在未核实的 Math Workspace 锚点。

## 命题 4.1（次临界总人数的均值与方差）：proved

- `cumulative_size` 依照真实存在的标号家系累计代人数，`total_progeny` 取递增上确界，包含祖先。证明其等于各代人数的非负级数且有限当且仅当某代已空。随机量 `total_progeny_random` 由原始可测独立同分布标号子代数获得。
- `generation_extended_mean_eq_pow` 从根子代人数的自然数分割、实际独立子树积分推得各代均值为 m^n；`total_progeny_extended_mean` 由非负积分与几何级数计算（扩展非负实数意义下亦涵盖超临界及临界的无穷均值）。`subcritical_total_progeny_mean` 给出几乎必然有限和通常实数均值 1/(1−m)。
- `cumulative_extended_second_succ` 严格分离根各子树的平方与所有有序非对角乘积，得到未中心化矩递推 B_(n+1)=1+2m A_n+m B_n+c A_n²，其中 A_n、B_n 是真实有限截断的一、二阶矩，c=E[ξ(ξ−1)]。`offspring_second_moment_decomposition` 处理子代二阶矩与阶乘矩；`offspring_evariance_finite_iff_second_moment_finite` 连接实际 Mathlib 扩展方差。
- `subcritical_total_progeny_variance` 先统一控制所有有限深度二阶矩，再由单调收敛证明总人数平方可积，最后通过矩递推取极限和方差等式得到 σ²/(1−m)^3。没有预先假设总人数平方可积，采用等价的未中心化矩证明而不逐式复写原文的条件方差论证。`total_progeny_second_infinite_of_offspring_variance_infinite` 证明原文的无穷方差边界，因为总人数支配祖先子代数。

## 命题 4.2（有限总人数的生成函数）：proved

- `cut_total_weight` 仅对第 r 代已空的树计实际有限累计人数权重；`finite_total_weight` 作为递增极限，在有限树恰等于 z^V，在无穷树等于零，不赋值 z^∞。
- `root_subtree_product_lintegral` 证明任意有限个不同根子树的可测非负权重在给定根计数事件中的联合积分因子化。由此从实际家系而不是给定递推推出 `cut_total_pgf_succ`，即 H_(r+1)=z f(H_r)，且 H_0=0。
- `total_pgf_eq_positive_count_sum` 表明实数 H(z) 等于有限的正整数计数质量级数，`total_pgf_at_one` 表明 H(1) 为实际最终灭绝概率。
- `total_pgf_least_fixed_point` 对 0≤z≤1 证明 H(z) 等于从零开始迭代的极限，并为映射 y↦z f(y) 的最小不动点。`pgf_difference_le_mean` 从非负级数及幂差界建立有限均值 Lipschitz 界，`total_pgf_unique_subcritical` 由此证明次临界唯一性。允许超临界无穷树有正概率。

两条命题均完整映射至真实家系；不包含本章引理 4.3、定理 4.4、例 4.5 或习题。没有把分支递推当作假设。

## 复核

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。已直接内核编译模块，在隔离缓存中仅使用先前验证的分支模块；57 个新公开声明（45 定理、12 定义）逐一 `#check` 和 `#print axioms`，全部只依赖 `propext`、`Classical.choice`、`Quot.sound`。精确验证两个源对象及 57 个不同公开声明；共同引理在两个记录中复用，不重复统计。未修改共享聚合入口或之前释放的模块。

聚合维护者集成后可运行：

```sh
cd formalization
lake build MathLibrary.Probability.BranchingProcesses.TotalProgeny
python3 verify_sources.py --index MathLibrary/Probability/BranchingProcesses/TotalProgeny_SOURCE_INDEX.jsonl
```

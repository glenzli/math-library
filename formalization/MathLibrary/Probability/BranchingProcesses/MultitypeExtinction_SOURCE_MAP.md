# 多型分支过程：真实灭绝向量及最小不动点

对象：[第五章命题 5.1](../../../../books/branching-processes/05_multitype_extinction_and_mean_matrix.md)。
教材修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`；全章 SHA-256 `0e31f6d045ac4b24278befba4c801121d77d70b8e000371636cdb2151f149fdd`，与独立审查结果 `review-s3-branching-processes-01-12-result` 的树 `083c09d9b60ecfa0da121702cf13f266519eb53b` 及当前章节字节相同。索引记录固定版本、精确行范围及哈希，以书籍章 ID、对象编号定位；未声明未经验证的 Math Workspace 稳定锚点。

## 命题 5.1：proved

- `TypeCounts` 是完整的各型子代数向量。父顶点的子代向量整体采样于该类型的联合分布；不同类型分量可任意相关，不额外假定向量内部独立。采用类型和同型子序号联合标号的真实多型祖先树。`typed_generation_count`、`typed_generation_size` 为实际各型代人数及总人数；`typed_empty_generation_iff_all_zero` 证明真实空代事件恰等于各型人数均为零。
- `typed_tree_measure` 为每个潜在顶点取它实际类型的联合律的无穷乘积概率测度。证明原标号向量独立、边缘正确；`typed_whole_family_law` 证明所有具有这些原标号独立性和边缘律的任意概率空间上的实现具有相同整族律。所有空代与最终灭绝事件在这些实现中具有相同的真实概率，不限定在一个数值递推。
- `independent_typed_offspring_blocks` 将原坐标分成互不重叠的根单坐标和每个可能子树整块，证明实际根与各子树块独立；`typed_child_block_law` 证明各子树块恰服从其实际根类型的整族律。
- `measure_typed_root_and_empty_children` 证明固定根计数向量 k 与其全部真实子树下一层空代事件联合概率的乘积表达。对所有可数向量 k 的不交事件测度求和，`typed_extinction_at_succ` 得到实际 q^(n+1)=F(q^n)，并证明 q^(0)=0 以及从零迭代关系。没有把递推或给定类型后子树独立性当作额外假设。
- `typed_offspring_pgf` 是多元幂乘积对完整联合计数律的非负积分；`typed_offspring_pgf_eq_tsum` 给出精确联合质量级数。`typed_real_offspring_pgf_eq_toReal` 连接实际概率的实数形式；`typed_real_offspring_pgf_continuousOn` 利用联合质量一致可和上界给出闭实单位立方连续性，包含 0^0=1 的边界。
- `typed_eventual_extinction_eq_iSup`、`typed_extinction_at_tendsto` 从空代事件递增和测度从下连续证明各实际空代概率递增至最终灭绝概率。`typed_offspring_pgf_iSup` 以有限个单调幂/乘积的同步上确界和单调收敛给出 PGF 对递增上确界的保持，进而由递推导出实际 q 为不动点。任一其他不动点从零开始比较即给最小性。
- `typed_real_extinction_at_iterate`、`typed_real_extinction_at_tendsto`、`typed_real_eventual_extinction_least_fixed_point` 给出教材原命题的实数全向量表述：q^(n) 为 F 的 n 次零迭代，趋至实际最终灭绝向量，后者是实单位立方的逐分量最小不动点。证明不使用有限均值或不可约性，因此也适用于这两个条件不成立的更一般型律。

不包含原命题之前的条件均值矩阵公式、后续 Perron 引理 5.2、灭绝谱半径阈值定理 5.3、总人数推论 5.4 或练习。

## 复核

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。真实模块在隔离缓存中直接编译，复用已核验分支模块。54 个新公开声明（34 定理、16 定义、3 类型缩写、1 概率测度实例）逐一 `#check`/`#print axioms`，只依赖许可标准公理。精确验证一个完整源对象；未修改共享聚合入口或已释放模块。

聚合维护者集成后可运行：

```sh
cd formalization
lake build MathLibrary.Probability.BranchingProcesses.MultitypeExtinction
python3 verify_sources.py --index MathLibrary/Probability/BranchingProcesses/MultitypeExtinction_SOURCE_INDEX.jsonl
```

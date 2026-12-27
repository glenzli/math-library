# 分支过程：给定终极灭绝时的完整条件家系律

对象：[第二章练习 2.5](../../../../books/branching-processes/02_supercritical_branching_growth.md)，及其[配对题解](../../../../books/branching-processes/SOLUTIONS.md#第二章)。固定来源修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`，且本题教材及答案区间与历史独立证明审阅 `review-s3-branching-processes-01-12-result`（树 `083c09d9b60ecfa0da121702cf13f266519eb53b`）和当前文件完全一致。索引以原有 Markdown Book 习题与题解标识定位；未制造新 h-*。没有修改教材。

模块 [ConditionalExtinction.lean](ConditionalExtinction.lean) 复用已形式化且同字节的 IID 标签家系和概率生成函数，保留子代数任意自然数、无统一有限支撑上界的假设。实质新增如下。

1. `eventual_empty_family_iff`：终极灭绝恰等于根所生的有限棵子树各自终极灭绝。反向用有限多棵子树各自空代代数的共同上界，其中无子代情形用空交；绝不把有限代的结论无证明地交换为终极灭绝。
2. `root_and_subtree_event_product`：给定根计数，对任意可测的完整子树标签事件，联合概率为根质量乘有限积；独立性来自原始 IID 全体标签与已验证的独立块，子树自身的联合律已经与原过程匹配。
3. `root_and_eventual_extinction_mass`、`conditional_root_offspring_mass_zpow`：根计数交灭绝事件的质量为 pₖqᵏ；在正灭绝概率下使用 Mathlib 的条件概率测度得 pₖqᵏ⁻¹（整数幂，k=0 不发生自然数截断错误）。
4. `conditioned_subtree_event_product`、`child_conditioned_event_eq_whole`、`conditioned_subtrees_joint_law`：当 pₖ>0、q>0，给定根计数和终极灭绝后，整个有限族 k 个无限标签空间的联合条件分布恰为 k 份原单祖先过程条件灭绝分布的积测度。后一个定理直接给出完整条件联合律；不限于子树灭绝指示量。假定 q<1 的教材当然包含在更宽的正概率范围内。k=0 的条件联合积为平凡空积。
5. `conditional_zero_or_two_mean`：原例 p₀=1/3,p₂=2/3，调用前批真实灭绝概率 q=1/2 的定理得条件质量 p̃₀=2/3,p̃₂=1/3，其余零，由真正的条件测度与非负随机变量 Lebesgue 积分得条件平均 2/3（因此有限）。

源记录为一个新 `proved` 对象、一个 `conclusions_matched` 配对题解，没有重复此前第一章八个对象。第二章其他命题、增长极限和鞅论并未被本结果覆盖。Mathlib 已有条件测度、有限独立乘积、无限积与可测空间工具，直接复用；项目新增的是上述分支模型对应和条件联合律。本批没有为 Mathlib 已有标准定理作冗余包装。

## 验证

Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。独立目标编译无警告；任务私有 olean 中导入前两个准确字节的模块以及新模块，重放本批全部 18 个公开声明（3 个定义、15 个定理）的 `#check` 与 `#print axioms`，均只用 `propext`、`Classical.choice`、`Quot.sound`。源字节区间、稳定题号、配对题解及索引由现有 `verify_sources.verify_index` 独立核验。无自定义公理、占位符或 unsafe。仅本模块和独立索引/说明，未改当前共享入口。

待共享维护者集成后，复核入口：

```sh
cd formalization
lake build MathLibrary.Probability.BranchingProcesses.ConditionalExtinction
python3 verify_sources.py --index MathLibrary/Probability/BranchingProcesses/ConditionalExtinction_SOURCE_INDEX.jsonl
```

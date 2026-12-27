# 循环引理与真实分支家系的 Dwass 公式

对象：[第四章引理 4.3、定理 4.4](../../../../books/branching-processes/04_total_progeny_and_cyclic_lemma.md)。
教材修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`；全章 SHA-256 `ba85fee0848c2a448179d15a42afc34c5694e0dd096bc1d54ef843b7942d33ad`，与独立审查结果 `review-s3-branching-processes-01-12-result` 的树 `083c09d9b60ecfa0da121702cf13f266519eb53b` 及当前章节字节相同。索引记录固定版本、精确行范围及哈希，以书籍章 ID 和对象编号定位；未声称存在未核实的 Math Workspace 稳定锚点。

## 引理 4.3：proved

- `cyclic_prefix`、`cyclic_rotated_prefix` 为任意正长度整数词的普通与循环前缀和，起点按 `Fin n` 位置计数。
- `cyclic_good_start_iff_first_minimum` 用无绕回/绕回的差公式证明合法起点恰为普通前缀值在 S(0), …, S(n−1) 中第一次取最小值者；绕回要求严格大于，正是利用整数性及总和 −1。
- `cyclic_lemma_unique_good_start` 通过有限集合最小值和最早位置证明存在与唯一。允许任意整数项（不假设每项≥−1）、包括 n=1。

## 定理 4.4：proved

- `total_progeny_root_split` 从真实累计代数人数的递增上确界证明全家系人数的根子树分解，涵盖无穷。实际队列按头部读一个计数、尾部追加其全部子标签推进；`queue_population_step` 证明待处理子树总人数每次消去一个当前顶点贡献。`total_progeny_eq_count_iff_first_empty` 真正连接实际总人数 n 与队列第 n 步首次清空。
- `queue_clearance_word_iff_first_empty` 证明由固定有限计数词驱动的队列清空条件精确等价于总数 n−1 及所有真前缀的位移和非负。
- `prescribed_labels_injective` 证明每个有效固定计数词访问的全部原始标号两两不同：使用已访问和待处理标号合并无重复、每个非根标号的父标号已访问之不变量。每次追加的新孩子的父标号恰为尚未访问的当前头部，所以不可能与已访问或待处理旧标号相同。没有使用“随机选择坐标后仍独立”的未证假设。
- `prescribed_cylinder_iff_actual_word` 将固定计数词的原始标号柱事件与实际探索观察到该词严格等同。`total_progeny_word_partition` 将 V=n 表达成唯一的有效词及对应柱事件。`total_progeny_queue_probability` 对这些可数不交事件分别求质量：每个固定词的确定且不同原始标号满足有限 IID 乘积律，故两边的质量完全相同。得到真实总人数 n 的概率等于任意同律独立有限词的首次清空概率，且该词可独立在不同概率空间上构造。
- `iid_queue_clearance_probability` 用引理 4.3、各循环移位词的同一联合测度（由同律与独立性推导）以及互斥事件测度可加性，证明首次清空概率为总和 n−1 的概率除以 n。
- `dwass_total_progeny_formula` 组合两侧，给出实际随机变量总人数的完整 Dwass 公式。形式化在 Mathlib 的非负扩展实数测度中表达概率；概率测度下取值有限、n 正有限，因此与原文通常实概率等价。

未预设真实家系与 IID 计数队列的分布相同；不包含本章例 4.5 或练习。

## 复核

固定 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。在隔离缓存中直接编译本模块（复用已核验分支模块）；28 个新公开声明（16 定理、12 定义）均逐一 `#check`/`#print axioms`，只依赖许可的标准公理。两条不同源记录全部对应；共有声明去重计数。未修改共享聚合入口或之前释放的模块。

聚合维护者集成后可运行：

```sh
cd formalization
lake build MathLibrary.Probability.BranchingProcesses.CyclicLemma
python3 verify_sources.py --index MathLibrary/Probability/BranchingProcesses/CyclicLemma_SOURCE_INDEX.jsonl
```

# 分支过程：有限代标签构造与真实灭绝递推

本批使用与概率生成函数模块完全相同的教材修订 `60824fdc9169614e9c27d38686b90b4f7387a47f`，对应 [分支过程第一章](../../../../books/branching-processes/01_introduction_to_branching_processes.md)。历史独立证明审阅是已释放的 `review-s3-branching-processes-01-12-result`，树 `083c09d9b60ecfa0da121702cf13f266519eb53b`；当前第一章及练习 1.3 配对题解和该审阅版本一致。没有修改原文。

[LabeledGeneration.lean](LabeledGeneration.lean) 在前批 [ProbabilityGeneratingFunction.lean](ProbabilityGeneratingFunction.lean) 上补齐原随机标签家系。对给定任意概率空间及 IID 可测自然数计数变量，用空列表标根、子代下标从 0 开始（与教材每个正整数下标减一等价）。`label_present_append_child` 给出父标签与子代下标关系。`generation_labels` 真正构造每一代的有限标签集；`mem_generation_labels` 给出长度及出现性的精确成员刻画，`card_generation_labels` 证明其实际基数等于 `generation_size` 数值递推，后者可测。`branching_empty_event` 是该基数为零的事件，证明其可测及递增。没有假设共同有限支撑界或子代数有限均值。

关键概率步骤在 `independent_offspring_blocks`：根标签和每一支子树的坐标族是不同可数标签块。复用 Mathlib 的 IID 联合律等于无限积测度定理及依赖积 currying，证明根与全部子树块相互独立，同时各子树联合律和整个原始标签族联合律相同。`measure_root_count_and_empty_children` 和 `branching_extinction_mass_succ` 把真实下一代空事件拆成按根计数的可测不交并，有限独立乘积给概率 ν{k}·qₙᵏ；k=0 是空乘积，所有自然数 k 的求和无截断。转成实概率并用真正归一的质量序列，得到教材命题 1.5 的完整递推及迭代结论。原 IID 条件是输入，概率递推不是输入。后两条概率结论复用前批已有精确定理，因此定理 1.6 的前置条件已在实际家系中支付。练习 1.3 的所有结论及指定方法已核对，未解三次固定点方程。例题 1.7 的固定根、最小根、补事件、第二代和第二代之后才灭绝的概率及从一开始迭代的错误也全部核对。

## 来源状态及合并要求

新片段 `LabeledGeneration_SOURCE_INDEX.jsonl` 独立保存 6 个完整对应记录：新增定义 1.1、定义 1.2 两个原对象；升级之前的四个 partial（命题 1.5、定理 1.6、例题 1.7、练习 1.3），其中练习题解状态升级为 conclusions_matched。前批定义 1.3、命题 1.4 两个 proved 不变。按源对象去重后，两批合并共有 8 个不同 proved 源对象，不是 12 个记录全数相加。

升级记录显式包含 supersedes（旧索引、原 Git 修订与原对象 ID）；必须替换旧索引对应四行，或在聚合验证入口按同一源定位选用升级记录。不得把两份 JSONL 未去重直接拼接、也不得为规避重复改变修订号或 locator。本批不触碰前批公开的文件和共享入口。未生成虚假 h-*（前批 Math Workspace 0.16.0 对临时原样章节 prepare 无发现对象）；沿用既有精确源字节位置、哈希和 Markdown Book 标识。

## 验证

Lean 4.29.1、Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。独立模块准确编译至任务私有 olean，使用前批同字节依赖的私有 olean；导入后重放 34 个新公开声明（含类型表示共 10 个定义、24 个定理）及引用的前批 2 个公开定理的 `#check` 与 `#print axioms`。全部 36 个真公理报告与新索引逐项一致且仅使用允许的 propext、Classical.choice、Quot.sound（部分定义无需公理）。工程 `verify_sources.verify_index` 独立核验 6 个精确源位置，配对题解哈希按命名修订重放。无占位符、自定义公理或 unsafe。本批未改共享聚合入口或发起共享全工程构建。待聚合维护者纳入后可执行：

```sh
lake build MathLibrary.Probability.BranchingProcesses.LabeledGeneration
python3 verify_sources.py --index MathLibrary/Probability/BranchingProcesses/LabeledGeneration_SOURCE_INDEX.jsonl
```

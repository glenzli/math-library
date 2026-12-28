# 《点集拓扑》Polish 紧开函数空间

固定教材对象为第167章推论167.3（第45–47行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核成果
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整文件逐字一致。
整文件 SHA-256 `ba258d5531dfd8418c1ac3d6edccc160d9fb306ccf422706ae52e5edc711b5d7`；
原推论与证明45–47行 SHA-256
`2a3bf9b4c75ca5b71a39c71ba8a19e44fae15cc29cfe8dcc96d34da35c1b88c9`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-b6c12e763b1fe1bd](../../../source-anchors/book-point-set-topology/16703-compact-open-polish.md)。

## 完整数学语义

[Lean 模块](../CompactOpenPolish.lean) 的 `compactOpen_isPolish`
在只给原拓扑的局部紧 Hausdorff 第二可数 X 和 Polish Y 上，证明真正的
`PolishSpace C(X,Y)`，其实际拓扑是 Mathlib 原紧开拓扑。

* 先使用 `upgradeIsCompletelyMetrizable Y` 赋予目标空间一个与原拓扑
  定义性相同的真实完全 MetricSpace，未假定指定距离已经完全。
* Mathlib 局部紧第二可数的 σ 紧性、弱局部紧的 compactly coherent
  性以及真实紧集一致收敛均匀结构的完整性和可数生成性直接复用；
  `CompleteSpace C(X,Y)` 和该均匀结构的
  `IsCountablyGenerated` 均真实构造。函数空间 T0 性由目标给出。
* `UniformSpace.metricSpace C(X,Y)` 给真正 MetricSpace，和原紧开拓扑
  的相等由 `rfl` 核实，`CompleteSpace` 真正成立，构造出
  `IsCompletelyMetrizableSpace C(X,Y)`；不是只给伪度量或别的拓扑。
* 直接复用 Mathlib 的 `ContinuousMap.instSecondCountableTopology`
  （第167.2已有精确复用索引），从而得到真实 PolishSpace。

这是与教材利用显式加权级数度量不同但完整等价的证明，使用 Mathlib 已有
均匀结构与度量化成果，不重复实现；不额外声称形式化了第165章特定公式。
未找到现存 Mathlib 或本库给整个函数空间原紧开拓扑的直接 PolishSpace 定理。
原文 X、Y 非空条件不需要，Mathlib PolishSpace 允许空空间；原非空情形
也由外部例明确核验。此处1独立编号对象，1公开锚证明，无额外命名支持。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
实际隔离1690 jobs构建成功；四个外部真实例验证原文非空结论、真实相容完全
MetricSpace及其拓扑等式与完备见证、可分以及 C(ℝ,ℝ) 实际 Polish。
verify_sources.py 核验精确源码及稳定锚、1公开声明真实传递公理，仅标准三公理。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 全通过，
1匹配/current/build-passed、1声明、0未知/漂移。正式页 bookKey=
book-point-set-topology、chapter=16703、issueCount=0；16701–16703联合正式页
投影零错误警告、两具名匹配锚、各页issueCount=0（16702为直接Mathlib复用）。
第167章三个编号对象均已覆盖（167.1与167.3完整项目证明，167.2标准复用）。
仅独立本地四工件，不修改教材、共享入口、旧页、保护范围，不提交推送。

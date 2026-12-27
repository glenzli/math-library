# 《点集拓扑》紧拓扑群任意子群的预紧性

固定教材对象：第192章命题192.2（第40–44行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
严格第二轮独审 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）。
固定整文件 SHA-256 `a05e6a9e5b6cc75f32a130c17f1ea778abd35f67677a2c6e57f68f7568650b96`，
独审/当前整文件 SHA-256 `01cd4d7a5a6b3eca258dbbf4c64944b48e36bfd8f916fa314c078bd7c24f7a41`。
此前已记录整文件差异仅在后续习题192.4第91行。本对象与预紧定义逐字相同：
定义7–14行 SHA-256 `0335c4d2a97d462ac076b6afc7c5593a3605377db6957adf3a80498eebeef71e`；
上下文38–45行 SHA-256 `523c85fcf7a290b0f7f73befb59581c1d5a2a7dd24a0041e1334f0b08d0ab685`；
命题40–44行 SHA-256 `9dfea25c539b9b99fe2e76046f4f94c4acb63cbc14c2f86abf8b9b1a25686f38`。

[真实 Lean 模块](../CompactSubgroupPrecompact.lean) 对应
[稳定锚 h-39dd92c50fea7e69](../../../source-anchors/book-point-set-topology/19202-compact-subgroup-precompact.md)。
实际独立书域页 book-point-set-topology/19202。

## 数学语义与实现

真实任意非交换拓扑群 K 和其 Subgroup S，采用 Mathlib 实际继承拓扑。
不要求 S 闭。对 S 内每个含单位元开邻域 U，证明存在**实际属于 S** 的
有限中心集合 F、H，满足真实点乘集合等式 FU=univ、UH=univ。
不是只给 ambient K 中的有限中心，也不是仅给一个方向或无关的均匀空间代理结论。
Mathlib 有基础紧性、均匀群和全有界性的结果，未发现这一原句的拓扑群
任意子群左右有限覆盖等式直接命名定理。

私有 left_cover 用 isOpen_induced_iff 从真实继承拓扑邻域取环境开集，
取对称开邻域 V=W∩W⁻¹。在实际 closure S 中任一点 x 的开邻域 xV
由 mem_closure_iff 与 S 相交，因此存在真正属于 S 的中心 g 使 x∈gV。
实际 closure S 为紧 K 的闭集，isCompact.elim_finite_subcover 给实际
有限子群中心；由 V⊆W 及继承拓扑的原邻域等式得到真实左覆盖。
公开 subgroup_precompact 将其改写为真实点乘集合等式，并对 U⁻¹
同样应用 left_cover 后逐项取逆，得到真实右覆盖。
事实上不需 Hausdorff 假设，原文的 Hausdorff 情形当然包含。

## 验收

固定 Lean 4.29.1（f72c35b3f637c8c6571d353742168ab66cc22c00），
Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6；
实际隔离 Lake build 1246 jobs 成功。两个外部导入语义例编译通过，
验证任意紧 Hausdorff 拓扑群真实子群有限左右覆盖及无Hausdorff、无闭性、
无交换假设的更强范围。1个公开锚定定理、1个私有支持证明，均实际只依赖
propext、Classical.choice、Quot.sound。source verifier 实际重放1个公开声明、
精确原文/片段哈希、正式稳定锚。

实际 Math Workspace prepare、lean verify/capture/build/coverage/dependencies：
1匹配且 current + BuildPassed，0 unknown；正式书域19202 issueCount=0，
独立 prepare 零错误警告；与前一实际18601页联合扫描仅一个跨章编号间距
chapter-gap 警告，零错误。192.1的既有源锚保持原路径，未修改任何旧批、
共享入口、教材或配置。

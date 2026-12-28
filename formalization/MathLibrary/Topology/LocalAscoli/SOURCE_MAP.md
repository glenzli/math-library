# 《点集拓扑》局部 Arzelà–Ascoli 定理

固定教材对象为第166章定理166.2（第36–53行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格独立第二轮审核成果
`math1227-audit-point-set-topology-second-pass-157-168-done`
（结果树 `8ef7aa0796b60b14d6d6e907f56359c0bc508f54`）及当前稿整文件逐字一致。
整文件 SHA-256 `aab8d1ea9fad6da8de58d0632be48ba21d666293e1b7f3649162106608796c49`；
原定理与完整证明36–53行 SHA-256
`8ebe9410e60404196cd60758bc07aaffd21feb647cf92f204177d72141a36165`。
[精确来源索引](SOURCE_INDEX.jsonl)；
[稳定锚 h-8ef40e08b970d4e2](../../../source-anchors/book-point-set-topology/16602-local-ascoli.md)。

## 完整数学语义

[Lean模块](../LocalAscoli.lean) 实际复用已严格验收并释放的独立模块：
[165.1](../CompactOpenUniformNeighborhood.lean) SHA-256
`d411c170cbd74c4d3bacd52dd947478960c61781e3c671ef607b9cecd1904c84`、
[165.2](../CompactOpenSeriesMetric.lean) SHA-256
`067103db34c0596430c59ecf0e97881342122f8f2bd66086e505081fc9c195c4`、
[166.1](../LocalAscoliNecessity.lean) SHA-256
`340d1821280aa95c238b6b688052db439560ea9b333d7e6e59fc52f444c756ee`。
实际依赖及原锚页按字节匹配并隔离编译。

充分性恰当复用 Mathlib 一般 Arzelà–Ascoli，不重复定义或证明：

1. `closedEmbedding_compactConvergence` 证明真实连续映射空间到所有函数的
   实际紧集一致收敛空间的映射是闭嵌入：标准 uniform embedding 给实际
   embedding，标准 range 等式识别像为全部连续函数；局部紧保证
   compactly coherent，从而直接复用 `UniformOnFun.isClosed_setOf_continuous`
   得闭像。
2. `compactClosure_of_conditions` 对任实际等度连续族 A，限制到每个实际紧集
   仍等度连续，任意点的紧闭包值集满足 Mathlib 一般
   `ArzelaAscoli.isCompact_closure_of_isClosedEmbedding` 的逐点相对紧条件。
   以所有实际紧集及上面真实闭嵌入应用该定理，得到原紧开拓扑的实际闭包紧。
3. `compactClosure_iff` 反方向直接引用已独立完成的166.1必要性；
   完整合成原断言的充要条件，等度连续的教材显式开邻域条件已在166.1建立等价。
4. `seriesMetric_compactClosure_iff` 对规定的真实165.2级数度量成立，
   使用原拓扑的定义性相等，而不更换为其他度量。

该证明用已有一般 Ascoli 的闭嵌入路径，避免重复教材限制族、有限覆盖与尾项估计，
是完整等价的充分性证明，不只是闭包相对紧的条件接口。
原文目标完全、源Σ紧、Hausdorff、源非空条件并非必要；本证明保留局部紧源，
因此准确覆盖原假设且更一般。只计1个完整编号定理、2主锚与2公开支持。
至此第166章两个编号结果均已真实完整覆盖；未编号的对角法及反例不额外计数。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离实际1801 jobs构建通过，无源警告；四外部实义例验证真实原显式开邻域
条件的iff、指定原级数度量的iff、实际闭嵌入、实值函数充分性。
verify_sources.py 核验精确源与锚、4公开声明实际传递公理，均仅标准三公理。
Math Workspace依赖完整 lean verify/capture/build/coverage/dependencies 全通过，
4匹配/current/build-passed、7锚声明（含3实际依赖）、0未知/漂移。
完整联合16501/16502/16601/16602扫描0错误1既有跨章gap警告，落在16601；
新16602实际 bookKey=book-point-set-topology、chapter=16602、issueCount=0。
单独16601/16602相邻正式页投影零错误警告、两页issueCount=0。
如实保留旧结构警告，不改旧页、共享配置或保护范围。

仅独立本地四工件，未提交推送。

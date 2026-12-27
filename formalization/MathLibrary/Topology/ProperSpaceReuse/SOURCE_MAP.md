# 《点集拓扑》真度量空间四基础性质：Mathlib 直接复用

固定教材对象：第177章命题177.1（第20–22行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git、严格第二轮独立审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致。
整文件 SHA-256 `2be5e79267db3bd290451b651be57d9b80317d49a227b1b851a013451fe950fd`；
真度量定义及命题第7–22行 SHA-256 `0612b5ef9d17b5fdfabc9f07701a747a7fff5a03542e5134cbd2f53508ee82f2`；
命题第20–22行 SHA-256 `fc93289f235bfb3535b3d064806391be4dbd216bc13e6389efb99b1df53c73a9`。

[匿名 Lean 语义复核模块](../ProperSpaceReuse.lean) 对应
[稳定锚 h-1efffbb554fe505b](../../../source-anchors/book-point-set-topology/17701-proper-space-reuse.md)。
独立书域页 `book-point-set-topology/17701`，补齐177章前半编号。

## 直接标准复用

原文四性质全部为 Mathlib 已存在的标准实例，由真 ProperSpace（所有实际闭球紧）直接推出。
索引 `status: mathlib`，不新增任何命名同义定理。
[语义复核模块](../ProperSpaceReuse.lean) 仅五个匿名 example：

1. 实际四性质合取：`locallyCompact_of_proper` 给真实局部紧，
   `secondCountable_of_proper` 给第二可数，结合 `sigmaCompactSpace_of_locallyCompact_secondCountable`
   得真实 sigma 紧；`complete_of_proper` 给真实完备；
   `TopologicalSpace.SecondCountableTopology.to_separableSpace` 与第二可数给真实可分。
2. 固定原点的明确整数半径紧闭球覆盖：真实 `ProperSpace.isCompact_closedBall`
   及 `Metric.iUnion_closedBall_nat` 直接覆盖原文紧覆盖证明的数学结论。
3. `SigmaCompactSpace.exists_compact_covering` 给实际一般可数紧覆盖见证。
4. `cauchySeq_tendsto_of_complete` 给真实任 CauchySeq 的实际极限。
5. `TopologicalSpace.exists_countable_dense` 给真实可数且稠密集。

以上十个实际标准声明的准确 import 模块及真实公理集合已列于来源索引。
本次1个 Mathlib 复用编号对象、0个命名新增声明；无需重复证明。
177章四个编号对象现在为2个真实项目证明（177.2、177.4）
和2个标准直接复用（177.1、177.3），不可把后两者混入新增证明数。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.ProperSpaceReuse` 通过（1214 jobs），
五个匿名语义验收例全部编译。十已有 Mathlib 声明的公理真实打印并经共享
verify_sources.py 重放（7标准三公理，2仅propext/Quot.sound，1无公理）。
固定教材整文件/片段哈希、实际稳定锚均通过，另逐字核对独审稿。

未添加命名定理伪装本地Lean锚；按来源索引与匿名内核构建证明直接复用。
Math Workspace 独立 prepare/lean verify/capture/build/coverage/dependencies 正常结束，
实际正式页 bookKey=book-point-set-topology、chapter=17701、issueCount=0；独立prepare零错误/警告。
0本地命名声明故0本地Lean匹配，coverage列该命题无本地具名Lean锚，按实际Mathlib复用
源索引统计，不混作本地BuildPassed形式对象。
临时联合17701–17704及17801页结构扫描，177章内无gap，仅17801跨章分组编号间距
一 chapter-gap 警告（零错误）。未修改教材、旧批、共享入口或配置。

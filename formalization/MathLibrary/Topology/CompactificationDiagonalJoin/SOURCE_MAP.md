# 《点集拓扑》紧化族的积空间对角闭包上确界

固定教材对象：第174章定理174.1（第35–37行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件、独立严格第二轮数学审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致，
整文件 SHA-256 `db4420a42231382279bc17b7dbdbbc5f25fca77fee8733f482c2e10683967356`。
含真实紧化比较方向、对角构造和完整证明第7–37行 SHA-256
`fbf5a9b55ca465fffd49a2f5f843cd6e886d542b15992ca72a708b23a71ef041`，
本定理第35–37行 SHA-256 `d89ed62d1ecb6b54a44bb86f5fa2414083e134462728987b3bafeb49ca9172b9`。

[Lean 模块](../CompactificationDiagonalJoin.lean) 对应
[稳定锚 h-1ec578cab4595f09](../../../source-anchors/book-point-set-topology/17401-compactification-diagonal-join.md)。
新一章第一独立书域正式页 `book-point-set-topology/17401`（唯一编号，
原教材仍是174.1），官方隔离扫描归入该独立书域无冲突，不改共享配置。
本模块只依赖固定 Mathlib。

## 数学内容

查 pinned Mathlib 和本库，未见此依赖积的实际对角闭包紧化上确界及真正泛性质定理。
已存在 Tychonoff 依赖积紧性、Hausdorff 积、坐标连续性、嵌入复合反映、
闭包子空间的范围稠密性、闭包极小性等，直接复用。

定义 `Comparison i j` 为存在从 j 的目标到 i 的目标的连续映射，
且对所有源点 x 保持 i(x)。这精确对应教材 K≤L 的方向。
`diagonal j` 是实际依赖积映射 x↦(j_i(x))，`JoinSpace j` 是该实际值域闭包的
子类型，`joinUnit j` 为实际标准源映射至该闭包（绝非整个积空间）。

四条公开锚定定理：

1. `diagonalJoin_compactification`：当指标 I 非空，族中每个目标紧 Hausdorff，
   各 j_i 均为实际稠密嵌入时，联合对角连续；与任意固定一个坐标投影复合
   恰为原真实嵌入 j_i，故对角映射本身是真嵌入。
   在实际闭包子类型中的标准映射亦为嵌入，范围在真实闭包中稠密，
   由 Tychonoff 的依赖积紧性、闭子类型紧性及 Hausdorff 子空间，
   得实际 JoinSpace 紧 Hausdorff 和真实标准稠密嵌入。
2. `diagonalJoin_upper_bound`：各真实坐标投影限制到 JoinSpace 连续，
   在标准原点恰为该 j_i，所以逐项 K_i≤J。
3. `diagonalJoin_lift`：对任意 L 中稠密原像 k，若有逐指标保持源的实际连续
   映射 p_i，则其合并 P:L→∏K_i 连续，P∘k 恰为真实对角映射。
   由实际闭包极小性，实际 P 反像包含稠密像且闭，所以为全 L。
   因此 P 因子化为真实 q:L→JoinSpace 连续，且 q 保留每个源点、
   逐坐标恰为给定 p_i。子类型相等以及逐坐标的函数外延性给这样的映射真正 ∃!。
4. `diagonalJoin_isLub`：先证每个 K_i≤J；对任意实际共同上界 L，
   选择所有比较映射并调用上面的因子映射，得 J≤L。
   所以以真实 Comparison 关系表达的 J 精确为最小上界。
   泛性质甚至允许任意稠密源像的目标空间而无需目标紧 Hausdorff，
   当目标确为紧化时完全得到原文偏序结论。

无需额外假设 X 非紧局部紧来完成非空族上确界证明；准确包含原文假设。
外部四例真实验证：非空依赖积紧化、任意共同上界给 J 比较映射、
单指标时 J 与原 K 双向比较且真为紧化、具有指定坐标的真实存在唯一映射。
本次只计定理174.1一个编号数学对象，四条公开锚定声明，
另四支持定义（含一个 abbrev 和 Comparison）与两私有支持证明，共十声明。
不声称定理174.2、空指标上确界或整章完备格均完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.CompactificationDiagonalJoin` 通过（897 jobs），
外部四实际例通过；十新声明实际公理检查：Comparison 和 diagonal 定义无公理，
其余八声明传递依赖仅 `propext`、`Classical.choice`、`Quot.sound`；
无新增公理、占位证明。共享 `verify_sources.py` 校验固定原文整文件及片段双哈希、
稳定锚、四公开定理和真实标准公理；额外逐字对比独审稿。
Math Workspace 独立 prepare、lean verify/capture/build/coverage/dependencies 均通过；
1书域锚、4公开锚定声明，零未知、零漂移、实际内核构建通过。
未修改教材、旧锚、前批、共享入口或配置。

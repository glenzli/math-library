# Cohen 条件、有限片段、树避让、投影与非开性：形式化来源

- [稳定锚文稿](../../source-anchors/book-logic-and-set-theory/21-cohen-examples.md) 与 [独立来源索引](../../source-anchors/book-logic-and-set-theory/cohen-examples.jsonl)。
- 固定源修订 dea445f3a2bc0b0ee7af880891724509c0231dc1。第21章 SHA256 0444af81453e5c103ad62da057d094ae939875d4e4c3ccbddba09d1c9b2a05fb；五题答案聚合 SHA256 0f318ae5a49095de51d192cd4b320327797b49a6eb53e5697aba62df767e13ab，与独立严格审核冻结记录完全匹配。仅读取固定Git旧版配对题解，不读取或修改活动共享SOLUTIONS。
- 复用已冻结真实有限部分函数 CohenReal (tree 3d91b301987da401676cd1af55c98e7e4f3fbc8f) 的实际 Condition/Holds/Stronger/Generic/Fragment/Meets 及单泛型对应与真对角稠密，CohenProduct (tree 49117bbe9df78c4da76d7952d8bcab8ca102634c) 的实际产品滤子、真实不同坐标稠密集及重复对排除，CohenCategory (tree 31b12c164025ae51e55b711c50b6d1f57f81fbd3) 的真实Cantor空间稠密Gδ和任意柱集泛型延长。Mathlib有限自然数域包含于初始区间、真实有限区间、积拓扑的有限坐标基等直接复用，未重复实现通用拓扑/一般泛型。
- `initial_suborder_example` 对应练习21.1、固定题解1088–1092。真实初始区间条件子类型、真实零填加强与全部原已定位条件保留，证明稠密。实际 D' 为存在原D条件被其加强，证明在真实Q稠密；不是直接假定D∩Q稠密。给定旧D'要求属于实际子序旧族，用真正 H 弱闭、有向、非空、遇稠密构造其全序弱闭包，证明全域实际滤子且泛型，限回Q就是H。
- `block_occurrence_example` 对应练习21.2、固定题解1094–1098。给真正非空有限字符串 s，明确 D_N 为某 m≥N 各真实坐标 m+j 都写 s_j 的实际有限条件。任意 p 选含域的 n，m=max(n,N)，实际定义域range(m+ℓ)，保留原位且给所有新块位赋 s，证明 D_N 稠密。假定每个真实 D_N 是旧要求，则实际完整满足序列在任意靠后 m 逐位完全读出 s。
- `tree_avoidance_example` 对应练习21.3、固定题解1100–1104。实际有限初始字符串子类型 T 对任一字符串有逃离延长。真实 D 为含有某个不属于 T 的初始片段的条件；先延长到初始片段再到树外，证明真实稠密。在明确旧族含此要求时，完整满足序列延长树外某实际片段；其实际定义域=range n，逐点证明等于c的真实长度n前缀，故不为无限支。结果仅需逃离性质，不额外假定前缀闭性。
- `product_projection_example` 对应练习21.4、固定题解1106–1110。真实坐标投影逐项证明非空、向弱闭、有向，D×全体或全体×D 由实际坐标加强证真稠密；在旧产品族包含这些实际提升的局部事实下，真实乘积泛型给出两单域泛型。重复对两投影精确等于c的真实片段滤子，由实际空条件见证；在单族含坐标要求且产品族含真实Different要求下，复用单对应和已证重复对排除（不重计已证异位稠密）。
- `cohen_nonopen_example` 对应练习21.5、固定题解1112–1116。显式给外部可数旧族、坐标要求、旧真实序列族O包含每个有限条件真实零填完整序列、每个O成员的实际对角排除要求在旧族。直接复用稠密Gδ及每个柱集泛型延长并实际对应滤子；真实对角稠密排除全部O，故每柱集也含其零填旧非泛型序列。由任意非空开集的真实积拓扑有限坐标基构造条件及零填旧序列仍在其中，反证泛型集合非开。证明每个指定柱集有两种实际见证，并未假定非开或旧模型外泛型存在。
- 五个明确原练习的外部局部数学步骤和全配对答案在显式旧集合族闭包假设下验证；没有构造传递旧模型本身 M⊨ZFC、机械推导这些旧集合闭包，也不声称内部 forcing 扩张、独立性。计五个外部练习对象，五个锚定声明，不重计先前一般泛型对应、偶奇乘积、稠密 Gδ 结论。
- 实际书域 book-logic-and-set-theory 唯一编号21页；不动旧模块/锚及共享聚合。复现：formalization 中 `lake build MathLibrary.Logic.CohenExamples`、`python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/cohen-examples.jsonl`。

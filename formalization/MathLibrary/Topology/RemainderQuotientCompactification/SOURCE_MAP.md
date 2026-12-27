# 《点集拓扑》只合并余部点构造紧化商

固定教材对象：第173章定理173.2（第38–47行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件、独立严格第二轮数学审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致，
整文件 SHA-256 `27439950047601ac26683359554f4d94df8f0ab8c0ef0c6495d4ae9eb6592509`。
含紧化约定、前置开放紧化、闭关系商、及本定理完整证明第7–47行 SHA-256
`7c9f7ec171d8ea66ace6dc6a51f5b03378906d60652c8c8cff25210e9f6d0f14`，
本定理第38–47行 SHA-256 `939f83f932dde85f3faa339f4a7216d1b7e3b8f8ab77cc216f919ae108b34b8f`。

[Lean 模块](../RemainderQuotientCompactification.lean) 对应
[稳定锚 h-cdd088dc14438ce7](../../../source-anchors/book-point-set-topology/17302-remainder-relation-compactification.md)。
唯一独立书域正式编号 `book-point-set-topology/17302` 与同章已验收17301相邻；
编号为锚页序号而教材源仍是定理173.2。不改共享配置。
只读依赖前批 [LocallyCompactDenseOpen.lean](../LocallyCompactDenseOpen.lean)
（SHA-256 `782d2acbbc86fc30819dbff2092f630c898e8bedf3b5aa1ec61ecf0a2f1e6c01`），
提供局部紧稠密嵌入为开嵌入的真实数学定理，逐字复制隔离核验。

## 数学内容

查 pinned Mathlib 与本库，未见本闭余部等价关系构造紧化商及保留原空间的完整结果。
直接复用实际 Setoid 与 Quotient 商拓扑、紧因子投影闭映射、紧 Hausdorff 空间正规、
正规分离、紧性的连续满射保持、实际开嵌入与连续单射开映射刻画、连续稠密映射复合等。

定义真实 `remainderSetoid S r`，在整个 K 上的关系为 x=y 或存在 S 补集子类型的实际点
a,b，其包含像分别为 x,y 且满足原 r。直接证明三条等价律。
两个无公理的公开定理 `remainderSetoid_eq_of_mem` 和 `remainderSetoid_restrict` 分别证明
S 中每个原空间点的等价类只含自身，以及该真实关系限制在余部精确等于原等价关系，
不额外合并任何点。

`remainderSetoid_isClosed`：S 开使实际余部闭且紧，余部的积紧。
实际关系闭图因此紧，其经连续包含的 Prod.map 映射后在 Hausdorff 目标积中闭。
真实扩展图等于该像和实际对角线的并，因此闭。这完整实现原文公式(173.1)。

支持定理 `closedRelation_quotient_isClosedMap` 证明任意紧空间中，任意实际闭等价关系商映射闭：
闭集的实际饱和集等于闭图与第二坐标属于该闭集之交的第一投影，紧因子投影为闭映射；
商拓扑真实闭反像刻画使商像闭。
支持定理 `closedRelation_quotient_t2`：
对于紧 Hausdorff K，异商点的单点为闭映射的单点像，故闭，纤维亦闭而不交。
正规性给两纤维不交开邻域 U,V；实际商点分别落在 U、V 补集的闭商像补集中，
由商的满射性证明这两个商开邻域不交，得到真正 T2Space。
这实现原文17–34行使用的闭关系紧商事实，而不额外计编号对象。

最终 `remainderQuotient_compactification`：
由前批173.1，原实际稠密嵌入 e 为开嵌入。上述真实扩展图闭和闭关系紧商结论给实际商
Quotient (remainderSetoid (range e) r) 为 T2；其紧性由 Mathlib 已有实际商实例。
对任意原空间开集 U，e(U) 开，所含每点的等价类为真实单点，故
q⁻¹(q(e(U)))=e(U)，由商拓扑定义 q(e(U)) 开。
实际复合 q∘e 连续、单射且开，成为 IsOpenEmbedding；
商 q 连续满射，原 e 稠密，故该复合 DenseRange，从真实嵌入和稠密性得 IsDenseEmbedding。
这完整得到原真实紧化在闭余部关系下的新紧 Hausdorff 紧化，并保留原空间拓扑。
证明不需要额外 ¬CompactSpace X（空余部时退化为对角线关系），准确包含原非紧条件。
外部3例验证原非紧紧化全部结论、任意两个余部点在全等价关系商中真正相同、
及全余部关系的实际紧空间商 Hausdorff。
本次仅计定理173.2一个编号对象、四条公开锚定声明，另有一支持定义和两个支持定理；
未声称173.3完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.RemainderQuotientCompactification` 通过（903 jobs），
外部三个实际例通过；全部七新声明核验：实际关系定义及其两个限制证明无公理，
余下四声明传递依赖仅 `propext`、`Classical.choice`、`Quot.sound`。
无新增公理或占位证明。共享 `verify_sources.py` 实际校验固定原文整文件及片段双哈希、
实际锚、四条锚定声明和各自精确公理；额外逐字对比独审稿。
Math Workspace 独立投影 prepare、lean verify/capture/build/coverage/dependencies 均通过，
2锚6公开锚定声明含前批，均在实际 `book-point-set-topology` 域相邻编号17301、17302，
零冲突、零未知、零漂移、真实内核构建通过。
未修改教材、旧锚、旧批模块、共享入口配置。

# 《点集拓扑》Stone–Čech 余部闭关系的紧化分类

固定教材对象：第173章定理173.3（第57–61行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件、独立严格第二轮数学审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致，
整文件 SHA-256 `27439950047601ac26683359554f4d94df8f0ab8c0ef0c6495d4ae9eb6592509`。
全部前置紧化开放、闭关系商、余部等价关系紧化及本定理第7–61行 SHA-256
`408762c2cbf7e2f003ea38bfc78ae38c2a23b3e4ae178d6e34ce6ced27490b87`；
直接紧化比较与分类第53–61行 SHA-256
`0e1d53f3589159dc96df95c59f8134b33af4a7ad1deecee0e0588205eeec3bb2`；
本定理第57–61行 SHA-256 `fe30e5aca70b69488bd3b58408f46910225f60c277bc0c55cfb464bad244ac4b`。

[Lean 模块](../StoneCechRemainderClassification.lean) 对应
[稳定锚 h-0eec3158f3a73574](../../../source-anchors/book-point-set-topology/17303-stone-cech-remainder-classification.md)。
唯一正式书域锚页 `book-point-set-topology/17303` 与17301、17302相邻；
编号为锚页序号，真实原教材仍为定理173.3。不改共享配置。
只读的已验收本库模块及实际 SHA-256（逐字复制隔离）：

- [LocallyCompactDenseOpen.lean](../LocallyCompactDenseOpen.lean)，`782d2acbbc86fc30819dbff2092f630c898e8bedf3b5aa1ec61ecf0a2f1e6c01`
- [RemainderQuotientCompactification.lean](../RemainderQuotientCompactification.lean)，`9cbe5cef2d431dad0f2a6edddc99075b1e6ef244619ddef1235d6103b828dfcb`
- [CompactificationComparison.lean](../CompactificationComparison.lean)，`7e01eebcb8cb3fd91eb7397d442ae5efdf4d6b1ed2c512aafd2339afe462ed61`（只读复用已验收定理185.1单点纤维与满射，不触其他旧对象）。

## 数学内容

查 pinned Mathlib 和本库，已有真实局部紧 Hausdorff 空间向其 OnePoint 紧 Hausdorff
空间的开嵌入、嵌入导出完全正则 Hausdorff、实际 Stone–Čech 单位稠密嵌入、
连续延拓、紧 Hausdorff 间连续满射为商映射、实际核商与目标的同胚、
连续映射在稠密集相等而处处相等等，直接复用；
未见本真实 Stone–Čech 余部闭关系的紧化同胚类完整分类定理。
定义实际余部 `Remainder X` 为实际 Stone–Čech 单位像的补集子类型，
`remainderRelation` 为此前定义的余部实际关系加对角线扩展的真实 Setoid。

第一条公开定理 `stoneCech_remainder_quotient_compactification`：
借助真实 OnePoint 嵌入导出源 T35，得到标准 Stone–Čech 单位稠密嵌入。
对每个真实余部闭关系直接调用173.2，得到实际商 T2Space、CompactSpace，
及单位映射和商映射的真实复合为 IsOpenEmbedding 与 IsDenseEmbedding。
这覆盖分类反向的全部实际构造。

第二条 `stoneCech_remainder_classification` 给真正 ∃! 关系：
任给实际紧 Hausdorff L 和稠密嵌入 j，由 Stone–Čech 延拓得到真实连续
p : StoneCech X→L，满足 p∘i=j；利用旧批比较定理得 p 满射及原有点纤维为单点。
定义 r 为 p 在真实余部子类型限制的实际核关系。
其关系图是两个连续坐标相等的闭集。证明 r 的真实对角线扩展恰等于 p 的核：
正向由扩展公式，反向若任一对应点属于原空间像，单点纤维定理强制两点相等；
若两点均在实际余部，则属于真实 r。于是利用现有紧到 Hausdorff 连续满射商映射定理、
及真实 IsQuotientMap.homeomorph 得实际扩展关系商与 L 同胚，
定义上保持每个原空间点。
若另一个关系 t 也给保持 X 的同胚，将该同胚与真实商映射复合，
由原像稠密和连续、目标 Hausdorff 性得处处等于 p。
同胚单射性和前批真实余部关系限制等式给 t 的关系逐对等价于 p 的限制核 r，
因而实际 Setoid.ext 得 t=r。这是对关系的真正唯一性，而非只给某存在证明。

第三条 `stoneCech_remainder_homeomorph_iff` 对任意两个真实闭余部关系，
证明其实际紧化商之间存在保持全部原点的同胚当且仅当两个 Setoid 相同。
正向将两个商视为同一真实目标紧化并调用已证唯一性，反向相等关系的恒等同胚即可。
因此原文所有紧化同胚类和真实闭余部关系的分类两个方向及唯一性都完成。

无需单列原非紧假设而完整涵盖原文非紧情况。外部4例实际检验非紧 X 的 OnePoint 紧化
有唯一闭关系、真实 Stone–Čech 自身对应唯一闭关系、保持所有原点的商同胚推出实际
Setoid 相等、以及全余部等价关系给真实稠密嵌入。
本次只计定理173.3一个编号对象、三条公开锚定声明；
另有两个支持 abbrev 和一条私有稠密嵌入证明。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.StoneCechRemainderClassification` 通过（1742 jobs），
外部四实际例通过；全部六新声明含支持及私有定理公理仅
`propext`、`Classical.choice`、`Quot.sound`，无新增公理或占位证明。
共享 `verify_sources.py` 校验固定原文整文件及片段双哈希、实际锚、
三公开声明的真实签名和公理；额外逐字对比独审稿。
Math Workspace 独立投影 prepare、lean verify/capture/build/coverage/dependencies 均通过；
4锚13公开锚定声明含三个既有模块，
新书域中相邻17301、17302、17303官方扫描均无冲突、零未知、零漂移、真实内核构建通过。
既有比较映射锚保留其原路径，未改旧源锚或全局配置。

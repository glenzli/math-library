# 《点集拓扑》伪紧拓扑群预紧

固定教材对象：第192章定理192.1（第18–34行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件 SHA-256 `a05e6a9e5b6cc75f32a130c17f1ea778abd35f67677a2c6e57f68f7568650b96`。
独立第二轮严格数学审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）及当前稿源整文件 SHA-256
`01cd4d7a5a6b3eca258dbbf4c64944b48e36bfd8f916fa314c078bd7c24f7a41`，唯一差异是无关习题192.4第91行进一步明示对称单位元邻域为开集。
预紧定义、定理及完整证明第7–34行完全逐字一致，SHA-256
`df1fb5b30fd610ac0336b7bb54f29829b69ce93314313439d034f4772e800dcb`；本定理精确片段 SHA-256 `11c43023cd5f2b17ce8dc36c1fe7257d9e4561342fea3efaa1612aa442a62c51`。
固定整文件差异与实际独审数学对象的字节一致性分别记录。

[Lean 模块](../PseudocompactGroupPrecompact.lean) 对应
[稳定锚 h-5c54762f9cbe2a0b](../../../source-anchors/topology-pseudocompact-group-precompact/01-pseudocompact-group-precompact.md)。
只读复用已发布伪紧定义所在模块及其直接传递依赖，精确固定：
- [PseudocompactGDelta.lean](../PseudocompactGDelta.lean)：SHA-256 `28ab68035156c29db8ae5f6994e46e3658a7dccfa06e447f582842251a04e90e`。
- [GDeltaZeroSet.lean](../GDeltaZeroSet.lean)：SHA-256 `18ae48a2d776b784d4600ab6c6c5a97a959ef3f56b54986ff7fbaddfcc09d152`。

## 数学内容

采用真实 Mathlib 任意 `Group G`、`IsTopologicalGroup G`、`CompletelyRegularSpace G`。
既有本库 `Pseudocompact G` 是所有连续实值函数绝对值有界；本次不另定义伪紧。
Mathlib已有小单位元开邻域乘积包含、点乘集合、局部有限性、完全正则连续分离函数及局部有限求和；
查验没有现成伪紧拓扑群有限平移覆盖的结论，本次复用这些基础。
先在 `left_cover` 中反设某个含单位元开邻域 U 没有任何有限左平移覆盖。
确切递归定义 S(n) 为过去有限选择的集合，选择 x(n) 排除 S(n) 中各点的左平移；
证明 S 单调且之前选的点属于后续 S，推出 i<j 时相对群元素不属于 U。
两次连续乘法给出单位元开邻域 W,P，使 W²⊆U、P²⊆W；取 V=P∩P⁻¹
实际验证对称以及 V²⊆W。
平移邻域 N(g) 为 g 的左平移 V，显式连续逆像为开。
若固定 N(g) 命中 N(x(i)) 与 N(x(j))，直接使用非交换群的相对乘法计算
证明 x(i)⁻¹g 和 g⁻¹x(j) 都属于 W，因此 x(i)⁻¹x(j)∈U，和分离条件矛盾。
故对各点 g，N(g) 是真正开邻域且至多命中一个候选开集，得到实际局部有限性，
并非只以两两不交代替局部有限。

完全正则性在单位元取得一个 [0,1] 连续分离函数 b（单位元为0、V 外为1）。
借助群的平移而不是再证一遍完全正则空间的一般局部有限判据，
构造 `f n y=(n+1)(1-b((x n)⁻¹*y))`。
实际证明每项连续且非负、支持包含对应 N(x n)。
借助已证局部有限性，Mathlib `continuous_finsum` 证明实值和 T 连续；
T(x n) 至少 n+1，于是真实伪紧有界假设产生矛盾。
公开定理 `pseudocompact_group_precompact` 将左覆盖见证表达成实际集合乘积
(F: Set G)*U=univ，再对 U⁻¹ 取有限左覆盖逐项反演，给出右覆盖 U*(H: Set G)=univ。
两边均为真实 Finset 存在式和集合等式，允许一般非交换群，不需共轭不变邻域。
原文完全正则 Hausdorff 条件在实际证明中可以少要求单独 Hausdorff，但完全正则
和拓扑群条件未移除。外部导入例在原 T35Space 假设下实际编译，
并验证 Fin 3 的置换群（非交换），赋予离散拓扑，从有限紧性证明伪紧后调用真正结果。
只计原文定理192.1一个编号对象、一个公开锚定定理和一个私有定理，
不计依赖旧成果，不声称定理192.2/3已完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.PseudocompactGroupPrecompact` 通过（1737 jobs），
真实外部导入例通过。两个新定理的公理均仅
`propext`、`Classical.choice`、`Quot.sound`，无新增公理与占位证明。
共享 `verify_sources.py` 检验固定教材一个源对象整文件/片段双哈希、真实稳定锚、
公开定理真实声明和传递公理；额外逐字回比实际独审版本。
Math Workspace 隔离 prepare、lean verify/capture/build/coverage/dependencies 通过；
本次与2只读依赖共3锚3公开锚定声明，零未知、零漂移、实际构建通过。
本次仅增加1锚1锚定定理，隔离依赖锚复制时仅重命名。
未改教材、旧模块或共享导出入口。

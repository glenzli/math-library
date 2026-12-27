# 《点集拓扑》完美满射双向保持 Čech 完备性

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 188 章定理 188.2（第 53–65 行；前置定义及纤维和余部关系见第 7–49 行）。
固定 Git 文件 SHA-256
`74172ab40c440e4bb2d770114c5f7a7091a7c94d7ad47b0d6d62a902a9d1b656`；
独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48` 与当前稿源整文件 SHA-256 均为
`45c0dce61966b62d8153590a99ba014f4bbda5b3d817a461cff5bf828d7fe108`。
唯一差异是无关习题 188.3 添加非空完全正则 Hausdorff 假设。
本次定理以及前置定义、先前证明所需原文的全部第 7–65 行逐字一致，
SHA-256 `84cfae6cc578a810e783fd7c773225b59771d282b1bcc1beca430e276fdb4d39`；
固定数学对象与实际审核对象的精确一致性已经验证，整文件版本差异单独记录。
[精确来源索引](SOURCE_INDEX.jsonl)。

主体 [PerfectCechCompleteness.lean](../PerfectCechCompleteness.lean)
对应 [稳定锚 h-dee2962b0d2e43ea](../../../source-anchors/topology-perfect-cech-completeness/01-perfect-cech-completeness.md)。
采用 Mathlib 已有的 `IsProperMap`（等价于连续、闭且紧纤维）与实际满射条件，
精确表示原文完美满射。直接复用已发布
[PerfectStoneCech.lean](../PerfectStoneCech.lean) 中真实 Stone–Čech 延拓及已证明
定理 188.1 的原空间逆像等式（成果 `math1228-topo-perfect-stone-cech-validated`，
模块 SHA-256 `734b9f2aa8513e6f9cfdb0e9d1c17626009e4aa728fb5a3eae8106b0c5b402a2`）。
此外，直接复用以下已独立核验释放的对象：

- [GDeltaCompleteCovers.lean](../GDeltaCompleteCovers.lean)：定理 187.2，
  任意紧化的 Gδ 像见证得到完备开覆盖序列，
  SHA-256 `6ddbecb4f81ce7998f0883c44f7383e28c0f9a0df019daff96026ccf61ad9656`。
- [CompleteCoversGDelta.lean](../CompleteCoversGDelta.lean)：定理 187.3，
  完备开覆盖序列给出实际 Stone–Čech 中的 Gδ 像见证，
  SHA-256 `e5bbcdf95cd7150ff6d5f62edfd2ba1768136344d122a5e1856aece101fc5a53`。
- [CompleteBallCovers.lean](../CompleteBallCovers.lean)：二者所依赖的实际覆盖序列定义，
  SHA-256 `9ae8bd99074fd578870a030325580e38a81a503ebf4e35ff7aa5b8ccb3f551ce`。

查验 pinned Mathlib 及本库无现成的完美满射 Čech 双向保持定理。
核心公开定理 `stoneCech_gdelta_iff_of_proper_surjective`
直接证明两侧实际 Stone–Čech 紧化中的原空间像 Gδ 等价。
逆像方向复用定理 188.1 的原空间完整逆像及连续逆像保持 Gδ。
正像方向真实证明延拓满射（连续像紧闭含目标稠密像）。将原空间像开集列之交的
各开集补看为闭紧集，取各延拓像之补构造目标开集列，
利用实际满射和前述完整逆像等式证明这些开集之交恰为原目标空间像。
这是原文通过余部闭集列之并的证明，直接以开集交来表示，未假设连续像普遍保持 Gδ。

为完整对应教材的 Čech 完备性定义（存在具体紧化 Gδ 见证），另两个公开定理
`stoneCech_gdelta_target_of_source_witness` 和
`stoneCech_gdelta_source_of_target_witness` 分别从任意一侧的实际紧化 Gδ
见证出发，调用已证明 187.2、187.3 获得同侧的实际 Stone–Čech Gδ 像，
再应用核心双向定理，得到另一侧实际 Stone–Čech Gδ 见证。
此路线没有直接调用或修改第 185 章定理 185.2。
另外，真实编译外部导入例：给定教材的两侧非空完全正则 Hausdorff 假设、显式连续闭满射
与紧纤维假设、两侧任意紧 Hausdorff 稠密嵌入，组合前述定理得到两侧 Gδ 像等价。
因此原定义下的双向保持全部落实，而不是仅在附加假设下证明部分命题。
只计原文定理 188.2 一个教材对象、三个公开 Lean 定理与一个私有支持定理，
不将所依赖的前批成果或外部实例重复计数。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离项目逐字复制四个已验收释放的模块作为只读依赖，
真实 `lake build MathLibrary.Topology.PerfectCechCompleteness` 通过（1739 jobs）。
分别打印三个公开声明及私有支持定理的公理，均仅依赖
`propext`、`Classical.choice`、`Quot.sound`，无 `sorry`、`admit` 或新增公理。
共享 `verify_sources.py` 验证固定 Git 一个实际原文对象双哈希及三个公开声明具体类型和传递公理，
且额外对照实际独审树和当前稿源验证相关前置定义与全部证明逐字一致。
Math Workspace 隔离 prepare、lean verify、lean capture、lean build、
lean coverage、lean dependencies 通过；本次和四个只读依赖共五个锚九条公开声明，
全部匹配、零未知锚、零漂移、实际构建通过。
仅在临时隔离目录重命名依赖锚文件以防章号重复，内容同仓库原件逐字一致。
未修改原文、前批成果或共享导出入口。

# 《点集拓扑》Samuel 紧化与一致连续标量延拓

固定教材对象：第195章定理195.1（第35–41行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
整文件 SHA-256 `a92c6af1318e702b1414bbbf96656c4268b8a3a5cedadf76817f5911fda9811f`；
原文定理片段 SHA-256 `51936b136729843232562f9854f24c3c666e6a3c57cf21f3cf1c1ea863b744dd`；
包含紧化前置构造和定理证明的第7–41行 SHA-256 `acea2230e896b0e1126496bb8a5f8eae5a481eb54751ccfcb8d7d3ab50619682`。
独立严格第二轮审核193–196章基准版本
`084d74a79e7e64dd80d77ee0eb3a00630ffeca20`（本章独审记录 `084d74a-second-pass-base`，
独审清单 SHA-256 `392c65e664944f11b1111cca2b6a973548cbfcd5a69954be4636126548869c44`）、
固定 Git、实际当前稿源的整文件及上述片段逐字一致。

[Lean 模块](../SamuelCompactification.lean) 对应
[稳定锚 h-ab0c9556c1dc6c07](../../../source-anchors/topology-samuel-compactification/01-samuel-compactification.md)。

## 数学内容

查验 pinned Mathlib 及本库：已有实际单位区间、Tychonoff 积空间紧性、
积均匀结构的逐坐标一致连续判据、闭子空间、Heine–Cantor 定理和稠密映射相关结果，
本次直接复用这些基础，却无现成 Samuel 紧化及标量延拓充要性。
本模块的 Coordinates 是所有一致连续 X 到 [0,1] 函数组成的真实子类型，
evaluation 为逐坐标实际求值 X 到单位区间之积，Samuel 是真实求值像闭包的子类型；
保留该积空间的实际拓扑和均匀结构。
标准映射 samuelUnit 是实际求值映射的闭包值版本，逐坐标一致连续及子类型一致连续得到其一致连续性。
由 Mathlib 积空间紧、闭包闭，真实构造 CompactSpace 实例，并继承 Hausdorff 性；
稠密性由求值的范围因子满射和范围在其闭包中的标准稠密包含证明。
并没有将待证的连续延拓泛性质作为定义或额外假设。

公开锚定定理 `samuelUnit_isDenseEmbedding` 使用截断距离坐标 min(1,d(y,x))；
直接调用距离函数1-Lipschitz及 min 裁剪保持1-Lipschitz 得其一致连续，
取值在[0,1]。这一坐标给出原文反向截断/缩放函数的等价证明变体，
在点 x 处取0；对于半径小于1，值严格小于半径的逆像恰为原开球。
实际证明各点可由坐标分离，任意原点邻域包含小半径原球，
该坐标条件构造闭包中开邻域使标准映射的逆像落在原邻域。
故真正得到原空间到实际 Samuel 紧化的稠密拓扑嵌入。

公开锚定定理 `samuel_extension_iff` 证明单位区间值函数有连续延拓
当且仅当一致连续。一致连续时它本身为实际坐标，直接选闭包内的坐标投影作为延拓。
若有连续延拓，利用实际 Samuel 的紧性及其继承的均匀结构，
Heine–Cantor 定理给延拓的一致连续性，然后与标准映射的一致连续性复合，
等式在所有原空间点逐点成立，因而原函数一致连续。
这是原文紧空间有限柱集论证的均匀空间证明形式。
原文预设 g 连续，本次去掉该不必要的前提，因为两边任一均已蕴含它；
原文非空 X 也包含于结论的适用范围。
外部导入例验证 Samuel 空间真实紧 Hausdorff 与稠密嵌入，
在原非空及连续 g 条件下的充要性，以及利用稠密性推出此标量延拓唯一。
只计定理195.1一个原文编号对象、两条公开锚定定理（实际紧化构造与延拓充要性）。
另有4公开类型/定义、2公开一致连续支撑定理1紧性实例、2私有支撑定理1私有定义。
不声称后续195.2已完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.SamuelCompactification` 通过（1390 jobs），
真实外部导入例通过。12项新声明（含类型、实例、定义和公开/私有定理）公理
均仅依赖 `propext`、`Classical.choice`、`Quot.sound`，无占位证明或新增公理。
共享 `verify_sources.py` 校验固定一个原文对象的整文件/片段双哈希及真实稳定锚、
两条公开锚定声明与传递公理。Math Workspace 隔离 prepare、
lean verify/capture/build/coverage/dependencies 通过，本次1锚2公开锚定声明
零未知、零漂移、实际构建通过。
未改教材、旧模块或共享入口。

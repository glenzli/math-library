# 《点集拓扑》Samuel 紧化到紧度量目标的唯一延拓

固定教材对象：第195章定理195.2（第47–54行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
整文件 SHA-256 `a92c6af1318e702b1414bbbf96656c4268b8a3a5cedadf76817f5911fda9811f`；
定理精确片段 SHA-256 `ec75bbbfb5825d0cf513a9cbacfdbd38a42d5504f0adda149529f86bc590d836`；
定理及紧随的反向附述第47–56行 SHA-256
`f075e6b2c4ebc58a42273f15b8719e20d1bd56e14fa8171e068c4f246895202d`；
含前置求值闭包及定理195.1的第7–56行 SHA-256
`e0573b9c9d0b16c37d8466bb130cb8e7b4f21c03a1770b91c3bb7e57cb3f90e9`。
独立第二轮严格数学审核193–196章基准版本
`084d74a79e7e64dd80d77ee0eb3a00630ffeca20`（本章记录 `084d74a-second-pass-base`，
审核清单 SHA-256 `392c65e664944f11b1111cca2b6a973548cbfcd5a69954be4636126548869c44`）、
固定 Git、实际当前稿源均逐字相同。

[Lean 模块](../SamuelCompactTarget.lean) 对应
[稳定锚 h-e4fbc71c07940853](../../../source-anchors/topology-samuel-compact-target/01-samuel-compact-target.md)。
唯一只读前批依赖 [SamuelCompactification.lean](../SamuelCompactification.lean)，
已验收释放 `math1228-topo-samuel-compactification-validated`，精确模块 SHA-256
`ff6beb17045d787338dbc054e517557e939d9384749514067829f37630352261`，本次逐字复制依赖并不修改。

## 数学内容

实际复用195.1的全部一致连续单位区间坐标、真实乘积求值闭包、
以及真正一致连续稠密嵌入。Mathlib 及本库原无 Samuel 到任何紧度量目标的该泛性质。
直接采用 Mathlib 真实乘积中逐坐标连续性、闭包最小性、
紧集连续像闭、诱导拓扑和同胚、稠密等化及 Heine–Cantor，不重复标准事实。
私有 `cubeMap` 构造实际积空间之间的重取坐标连续映射：
目标上每个一致连续单位区间值函数 f 与 p 的复合是原空间的真正一致连续坐标。
这和教材用所有连续目标坐标相同，因为目标紧，其连续标量函数皆一致连续。
对真实原求值点逐坐标相等于 p(x) 的求值像。
目标求值像闭包闭，故其连续逆像包含原空间求值像，那么包含其闭包。
由此构造真实 `samuelMap p hp : Samuel X → Samuel K`，
证明其连续及它与标准嵌入和 p 的精确交换关系，而非将闭包值性设为前提。

当 K 紧时，标准嵌入的像紧闭，且由前批证明它稠密，故真正满射；
显式构造 `compactSamuelHomeomorph`，证明其就是原标准嵌入。
因此实际逆映射给出目标 K 值的连续延拓，而非仅进入某个外部积空间。
公开锚定定理 `samuel_unique_extension_compact_iff` 给出真正的唯一存在式：
取该同胚逆与上述连续闭包映射复合，连续且精确逐点延拓 p，稠密及 K Hausdorff
保证所有连续延拓相等。反向由任一真实延拓存在、实际 Samuel 空间紧的
Heine–Cantor、以及标准映射的一致连续性推出原函数一致连续，
含教材定理195.2和紧随第56行的反向结论。
没有借用待证泛性质，没有限制为标量目标。原文非空要求可以放宽，但其情形全部涵盖。
外部导入例实际编译：原双侧非空/紧目标假设下唯一存在；
非标量紧目标 [0,1]×[0,1] 情形；实际紧度量空间到其 Samuel 紧化的同胚逆在原像的逐点等式；
以及任一连续延拓与标准嵌入复合一致连续。
本次只计定理195.2一个原文编号对象、一个公开锚定定理，
另有2公开定义3支撑公开定理及1私有定义3私有定理。
不重复计前批成果；结合第34批，195章两个编号定理均已严格形式化验收。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.SamuelCompactTarget` 通过（1391 jobs），
上述真实外部导入例通过。全部10项新声明的公理均仅依赖
`propext`、`Classical.choice`、`Quot.sound`，无新增公理及占位证明。
共享 `verify_sources.py` 检验固定一个源对象整文件/片段双哈希、实际稳定锚
和公开定理真实声明及传递公理。Math Workspace 隔离 prepare、lean verify/capture/build/coverage/dependencies
通过；本次及只读前批依赖合计2锚3公开锚定声明，零未知、零漂移、实际构建通过。
本次仅增1锚1公开锚定定理，隔离前批依赖锚复制时仅改文件名。
未改原教材、前批成果或共享入口。

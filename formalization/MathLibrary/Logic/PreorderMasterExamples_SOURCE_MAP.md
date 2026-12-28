# 一般预序主条件的预稠密转换和可数闭构造

- [同书实际补充锚（非新增教材章）](../../source-anchors/book-logic-and-set-theory/appendix-j-preorder-master-examples.md)、[精确冻结来源索引](../../source-anchors/book-logic-and-set-theory/preorder-master-examples.jsonl)。固定 dea445f3a2bc0b0ee7af880891724509c0231dc1，第28章 SHA256 6d795c801056ecdb01f6fb5dce693ad2c896a9b821ded929bd28895ea8beac95 与五配对答案独审聚合 SHA256 bad5e369386bd91b5cf17296e7f35aefa8f9598c05a16934342338e7c7ab6bb4 精确一致；题面41–45、47–51，固定对应答案1329–1333、1335–1339，未读取活动共享答案。
- 直接复用已有 AtomicForcingTruth.Dense 与 ForcingMaximum.Compatible/Predense 的真实一般偏序定义，非重复其定理。此前 ClubShootingMaster 只给具体末端条件特化；本批处理一般真实任意预序 P。Mathlib 真实预序、小基数可数满枚举、自然数递归直接复用；未发现真实一般主条件及局部稠密序列的本教材配对结果现成。
- 28.1：Master(H,R,q) 的每个 R 中真实稠密要求 D 的 D∩H 在 q 下真正预稠密。任 r≤q 后任 s≤r 也≤q，沿用见证证保持；若 q 加强各 D∩H 的一个真实 d，则 s 自身为共同加强，证充分。Fin2 真实二点链，H全域、唯一稠密集{0}、q=1，任 s 实际与0相容，故主条件真；却1不≤0，充分不必要确凿。
- 28.2：**原内部 properness 部分保持 partial**，外部实际组合命题已完整。LocalEnumeration 明确真实稠密要求的枚举、覆盖每个实际要求、壳条件内每项一步加强存在性。对可数要求取实际稠密子族；非空用自然数满枚举，空以univ填充。Nat.rec 在 H 子类型取实际见证，从p起记录全部实际成员、下降及逐稠密要求命中；给真实可数闭性得到一个共同下界，逐真实见证本身即得 Master。ClosedOver(oldChains) 明确仅对真正可用序列的闭包；若该特定实际递归已被旧集合接纳且旧闭包成立，给真实共同下界与主条件；未从外部可数性推断旧模型产生整列，也不假断 q 或整列属于H。未整体编码内部初等壳/替代，否则不能说完整 properness。
- 1 已完成一般预序配对、1 原内部 partial（外部组合及明确旧闭包条件下完整），3 个锚声明，其中2 个对应同一原 partial 项；不重复计数，28.3–5未覆盖。已发布特化主条件及旧模块/共享入口不改。
- 复现：formalization 内 `lake build MathLibrary.Logic.PreorderMasterExamples`、`python3 verify_sources.py --index source-anchors/book-logic-and-set-theory/preorder-master-examples.jsonl`。

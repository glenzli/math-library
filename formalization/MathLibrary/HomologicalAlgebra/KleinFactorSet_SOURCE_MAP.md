# Klein four-group factor set

- Exact source: [books/homological-algebra/16_group_extensions_and_second_cohomology.md:89–93](../../../books/homological-algebra/16_group_extensions_and_second_cohomology.md#L89-L93), SHA256 `d73744ebf5ef10eef99bbd681bb6eb7d3311dbd752d3a727a42113a50803a35b`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:500–506](../../../books/homological-algebra/SOLUTIONS.md#L500-L506), SHA256 `29c82a7ad3592a10de4b2a4534f179b78294afd4d772e1da96195f1002bd340d`.
- Fixed Git revision: `65f7825473833b85a2d018daa5848c03af5b826f`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: 5–32: `d84b3c5f941c471364a439407b465b60bd12667b9644d24ab4e1eb17af33e171`, 34–47: `dd23484ab79b64b6a8011afdb173337e40dd9df7c4195407f0ea83e7a4118c6a`.
- Published direct/transitive dependencies exact SHA: GroupExtensionH2 `4d720a9994829b4e56959759bf2f6dd8a48fb3ab32aa494dd900c22c3a125aef`, CyclicExtensionPowers `7dbfab2a475af0470a86ca672ff856ee89ac72ff8c23e1d53fd4d09d82fa2d90`, CyclicExtensionPullback `6e380b9c817d9cfc81c8b2ec6f6c6c7c21651f362667faaa05953edbf2e281ef`.

## Mathematical scope

原题89–93、题解500–506及实际需要的5–32群扩张固定作用、二阶闭链和规范化，以及34–47实际扭曲乘法与扩张分类，在固定 Git base、独立 R02 审核树 a8eb2c963e9919fe82d1f8d7f753b37198a88932 与当前工作树逐字一致。V=Multiplicative(ZMod 2 × ZMod 2)，N=Multiplicative(ZMod 2)，即将原题加法写作乘法而不改变群本身。复用已发表 CyclicExtensionPullback.trivialAction 的真正 MulDistribMulAction 和 GroupExtensionH2 的真实 H²/群扩张分类结构。form 是确切 c((x,y),(x′,y′))=xy′，form_cocycle 将真正 Mathlib IsMulCocycle₂ 等式翻为 ZMod 2 中的分配律等式，由 ring 完整核验；form_left_one、form_right_one 核验规范化。v=(1,0)、w=(0,1) 的两次 factor set 值在实际 ZMod 2 为1、0，coboundary_symmetric 证明任意一阶上链而不只是有限几种映射的实际 coboundary 对称，所以 form_not_coboundary 推出真正非余边界；classH2 是实际 Mathlib 群上同调 H² 对象中的真实元素，classH2_ne_zero 由已经发表的 cohomologyClass_eq_iff 精确等价证明非零。E 是前述已验证正常因子集实际 Twisted group 类型，而非预设抽象表；extension 为实际 GroupExtension N E V，extension_class 认定其真实群上同调类，extension_nonsplit 复用已验证分类得到实际不分裂。U,W 是群内真正提升 (0,v),(0,w)，U_lifts/W_lifts 检查商映射；UW_kernel/WU_kernel 与 UW_base/WU_base 给出实际乘积坐标，UW_ne_WU 直接证明中间群不交换。U_sq、W_sq、U_ne_one、W_ne_one 通过实际二元模算术与群运算证明两个提升的平方是单位、各自非单位，U_order/W_order 得实际阶2。product_sq 验证乘积平方恰为 extension.inl 非零核元，product_sq_ne_one 证明不等于群单位，kernel_nonzero_sq 与 product_fourth 证明其四次方等于单位，product_order 用 Mathlib 已证阶数正规定理推出实际阶4。所有具体有限 ZMod 数值判断仅用 Lean decide 核验，未代替任意元的闭链或任意一阶链对称性证明。完整原题及题解，未宣称其他群扩张分类新定理或未建立的应用。

## Verification

42 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.

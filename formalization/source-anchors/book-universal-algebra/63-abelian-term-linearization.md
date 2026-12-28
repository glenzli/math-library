# #h-520bdfd8c20f6acd 阿贝尔群项的整数线性化与生成

教材来源：固定 Git 修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 books/universal-algebra/05_equational_classes_and_hsp.md 第87–91行练习5.2及 books/universal-algebra/SOLUTIONS.md 第347–357行完整题解；固定源、独立严审树、当前源全文及配对块字节相同。

命题 #h-b53d0f37c8c456c5（练习5.2：阿贝尔群项的整数线性化、整数模型判据与真实生成表示）：在真实 (+,-,0) 阿贝尔群语言中，每个项 t 的整数系数是有限支撑函数 c_t:X→₀ℤ；在任意阿贝尔群及赋值 q 上，实际求值 t(q)=∑_i c_t(i)·q(i)。两项在整数 ℤ 所有赋值处等值当且仅当 c_s=c_t；这正等价于它们在全部阿贝尔群上成立的恒等式。任意阿贝尔群 A 还可作为 ℤ^A 的真正有限支撑子代数的满同态像，赋值是有限整数线性组合。

证明：沿用 @h-8bc740bc3ee00115 的真实 FirstOrder.Language 的零元、二元加及一元逆以及在实际 Mathlib AddCommGroup 上的解释。对任意 Mathlib AddMonoidHom 证明其保持这三个真实语言函数符号，构造实际 Language.Hom。取真实阿贝尔群 X→₀ℤ（Mathlib Finsupp），变量 i 赋单点系数 Finsupp.single i 1，定义 c_t 为该真实赋值处项的求值。逐个真实项构造核验系数公式：变量是该单位向量，零元系数为0，二元加逐点相加，一元逆逐点取负。因 Finsupp 是真正有限支撑函数，这正是对任意项的结构递归所得整数线性组合，并不另设一个语义公式。

对任意阿贝尔群 A 及 q:X→A，直接使用 Mathlib Finsupp.liftAddHom 把每个坐标整数到 A 的同态 n↦n•q(i) 延成真实加法同态 finiteLinearEvaluation，其确切值是 c.sum (i,n↦n•q(i))，即原文有限和；且在单点 c=single i n 取 n•q(i)。转为真实语言同态，单点系数1的像即 q(i)，由 Mathlib HomClass.realize_term 严格得到 t.realize q 等于该同态作用在 c_t 上，亦即指定有限整数线性组合，对任意变量集和任意宇宙的阿贝尔群成立。

在 ℤ 上，对每个 i 定义真实赋值 integerProbe i j=Finsupp.single j 1 i，明确证明 i 处1、其余0。Mathlib Finsupp.applyAddHom 是实际整数求坐标同态，转成真正语言同态后由项求值保留得到 t.realize(integerProbe i)=c_t(i)。若整数模型中两项恒等，逐坐标用此赋值并以 Finsupp 外延得两系数全相等。反之系数相等，通过前述任意阿贝尔群的真实求值公式得到所有赋值的恒等式。正向迁移定理对任意类型宇宙的阿贝尔群成立；反向因 ℤ 本身就是阿贝尔群。这里复用 @h-6983920b598f5f10 的真正 IdentityHolds，非仅比较符号表示。

最后对任意 A，直接利用 Mathlib Finsupp.coeFnAddHom 和单射性将 A→₀ℤ 真实嵌入 A→ℤ 的逐坐标加法群（零、加和负的解释正是逐坐标运算）；实际 Embedding.toHom.range 是 Language.Substructure，并证明其成员恰是函数支撑有限者（Mathlib Finsupp.hasFiniteSupport、ofSupportFinite）。零元给其非空性，实际 Embedding.equivRange 给有限支撑底集与真实像子结构的语言同构。将此语言同构的逆与 finiteLinearEvaluation(id:A→A) 对应的实际语言同态复合，得到真正子代数至 A 的同态。明确给出任意有限支撑系数 c 的映值为 c.sum(a,n↦n•a)，且 single a 1 对应的实际子结构元素映到 a，故确实满射。得到原题所要求的实际有限支撑子代数和满同态的直接构造，无需循环依赖 Birkhoff 定理。Mathlib 已有 Finsupp 和自由阿贝尔群通用工具全直接复用，本次新增的是原教材真实项语义到有限系数、整数测试模型和实际 Language.Substructure/Hom 的完整桥接，不重复库标准结论。

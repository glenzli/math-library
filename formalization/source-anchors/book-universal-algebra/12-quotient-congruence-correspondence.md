# #h-f3aedc3ee00348f7 商代数的同余序同构

教材来源：Git 修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 books/universal-algebra/07_subdirectly_irreducible_algebras_and_representation.md 第9–15行引理7.1。

引理 #h-4591c33002b969f2（商的同余对应）：若 $\theta$ 是实际有限元语言代数 $\mathbf A$ 的真实同余，则 $\mathbf A/\theta$ 的真同余格与 $\mathbf A$ 的所有包含 $\theta$ 的真同余组成的上区间之间存在一个真实保序双射及其保序逆。具体从商上的同余 $\bar\eta$ 拉回
$$
a\,\eta\,b\quad\Longleftrightarrow\quad [a]_\theta\,\bar\eta\,[b]_\theta ;
$$
逆向对于任何包含 $\theta$ 的同余 $\eta$，在商上有
$$
[a]_\theta\,\bar\eta\,[b]_\theta\quad\Longleftrightarrow\quad a\,\eta\,b .
$$
特别地，商上的相等关系（其同余格底元）对应原代数中的 $\theta$。

证明：采用 @h-5a5717608783d8a5 中真正的语言相容 Setoid 同余定义、已存在的 AlgebraCongruence 实际完全格（历史默认书域源锚 h-ae14579d173e8ef6）和 @h-eaccc62f80d3dcc0 中真实 Mathlib Quotient 原商结构及按代表运算公式。Mathlib 已提供所有 Setoid 的标准 Setoid.correspondence $\{s\mid\theta\le s\}\simeq_o \operatorname{Setoid}(A/\theta)$，其方向为从原等价关系到商上等价关系，反方向正是真实商映射的 Setoid.comap。我们直接使用这个既有序同构，不重新证明一般等价关系对应；本引理需要额外严格证明限制到真实同余后仍双向封闭。

从商的真实同余 $\bar\eta$ 拉回。标准对应给出的真实 Setoid 已包含 $\theta$。对任一原基本运算及实际两组输入，若每个位置按拉回关系相关，则两组原代表在商中的类逐位置 $\bar\eta$ 相关。因为实际商运算公式保证先原运算再取类等于先取类再商运算，且 $\bar\eta$ 对每个真实商函数相容，故原运算输出按拉回关系相关；因此确实是原代数相容 Setoid，即包含 $\theta$ 的真同余。

逆向，取某个包含 $\theta$ 的真实原同余 $\eta$。使用 Mathlib 的这个标准对应产生真实商上等价关系。要证明它对真实商中每个基本函数都保持，任取若干对相关商类，从每个类取实际 Quotient.out 代表。标准等价关系对应在代表上的判断定义就是 $\eta$ 相关；商类与代表的等价由 Quotient.out_eq 严格验证。因为 $\eta$ 与实际原基本运算相容，代表元组应用基本运算后的两结果仍 $\eta$ 相关；由真实商运算按代表计算公式，商运算的两个输出也在新关系中。故下降关系仍是实际同余，包含零元函数的情况。

上述两张映射在底层 Setoid 上就是标准序同构及其逆。用真实子类型相等性，将标准对应的左右逆和保序反射直接限制到这两个实际同余子类型，得到原文要求的真实 Mathlib OrderIso，并对两方向代表元关系公式逐一提供定理。最后，实际商同余格底的成员公式是等号：其拉回等价于两商类相等，真实 Quotient.exact 与 Quotient.sound 正给出 $\theta(a,b)$。于是底元的拉回在真实原 Setoid 上恰为 $\theta$，而非仅某个包含它的关系。

本页完整覆盖引理7.1。已有完全格底成员等式来自旧默认书域 h-ae14579d173e8ef6 的真实证明，实际 Lean 直接复用；全局跨书显式链接未开启，故在此准确记录引用而不修改旧模块、旧页或共享配置。未计后续次直不可约判据及表示定理。

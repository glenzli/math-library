# #h-3cbdd2856d22afe8 有限积 HSP 的空签名障碍

教材来源：固定 Git 修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 books/universal-algebra/05_equational_classes_and_hsp.md 第99–103行练习5.4及 books/universal-algebra/SOLUTIONS.md 第367–373行完整题解；固定源、独立严审树、当前源全文及配对块字节相同。

命题 #h-9b8cde972d9debde（练习5.4：空签名中的有限积与任意积不同）：从空签名的二元素代数出发，只允许有限积、非空子代数和满同态像（可任意重复）绝不产生无限代数；其全部共同等式的模型却为所有非空集合。实际可数无限集合按单点特征序列嵌入二元素代数的可数积；因此有限积的 HSP 最小封闭类严格小于允许任意集合指标积的 HSP 最小封闭类。

证明：直接复用 @h-6983920b598f5f10 的非空 AlgebraObject、真实积和子结构及 HSPClosed，以及 @h-34441ca0836e7f22 的真正任意集合指标的 HSPClosure。定义 FiniteHSPClosed 仅将 P 限制为有限指标，其余 H/S 仍用实际满 Language.Hom 和实际 Language.Embedding（同构复制的子代数）；FiniteHSPClosure 是包含给定类且满足这三种操作的所有类的交。证明其确含生成类且自身对三种操作封闭，故包括任意有限次数重复操作以及最小闭包的整体语义。任意真实有限代数的满同态像仍有限（Mathlib Finite.of_surjective），嵌入有限代数的非空子代数仍有限（Finite.of_injective），有限指标的一族有限底集的真实依赖积仍有限（Mathlib Finite 的 Pi 实例），包括空积。故全部有限底集的类是这样的封闭类，任何有限生成对象类的有限积 HSP 闭包均有限。取实际 Bool 空语言结构作为二元素代表，在同一层 AlgebraObject 的真实单成员类应用此定理。任意二元素空签名代数与 Bool 相同至语言同构（空语言下任意底集双射保持全部运算，此为 Mathlib 的 empty.nonempty_equiv_iff）；故选择代表没有丢内容。

直接复用 @h-25aaf3bc2612ce73 的真实空语言项必为变量、Bool 上真实共同等式当且仅当两项相同的定理，以及已经定义的 twoPointEquationalTheory。将 @h-3933f0ac7c67ad53 的真正 classIdentities 作用于 Bool 的实际单成员类，逐条展开证明精确等于该全等式理论；对应 ModelsClass 中，任何非空原始空语言结构均为模型，因每个共同等式都是语法同一项的自反等式。没有先把这一结论写成假设。

对 n∈ℕ 定义 singletonSequence(n)(m)=decide(n=m)，在 m=n 取 true，在其他坐标 false；若两个序列相同，代入 n 坐标即得到 n=m。因此底函数真实单射，并构造实际空语言 Embedding naturalEmptyEmbedding : ℕ ↪[empty] (ℕ→Bool)，其实际 Hom.range 是非空子结构，实际 Embedding.equivRange 给其与 ℕ 的语言同构。对任意给出可数无限集 X≃ℕ 及二元素代表 D≃Bool，复合实际标签同构同样得到语言嵌入 X↪[empty](ℕ→D)，底函数精确为对应单点序列，覆盖一般题目。特别地，ℕ 空代数通过实际可数积的一次 P 及此次真实 S 属于完整 HSPClosure，同时由于 ℕ 无限绝不在 FiniteHSPClosure 中。再证明对任意生成类前者包含后者（任意指标封闭必有限指标封闭），得到所要求的严格区别。精确匹配题解全部结论，复用 Mathlib 有限性/空签名通用工具和已有共同等式结论，不重复先前证明。

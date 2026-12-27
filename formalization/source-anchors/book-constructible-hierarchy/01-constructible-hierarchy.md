# #h-6f416555c95da093 构造层的传递性和序数刻度

对应《逻辑与集合论》第十七章已独立审核的构造层定理。以此前真实定义的集合论可定义子集运算 $\operatorname{Def}(M)$ 为后继步（公式使用实际层内参数与层内量词），对任意序数采用递归 $L_0=\varnothing$、$L_{\alpha+1}=\operatorname{Def}(L_\alpha)$、非零极限处 $L_\lambda=\bigcup_{\alpha<\lambda}L_\alpha$。这个真正的全超限层级与前面初始阶段的有限、$\omega$、$\omega+1$ 定义也精确一致。

定理 #h-c5ec6ac8e874de40（传递性和序数刻度）：对每个序数 $\alpha$，$L_\alpha$ 传递；若 $\alpha\le\beta$，则 $L_\alpha\subseteq L_\beta$；并且 $L_\alpha\subseteq V_\alpha$，$L_\alpha\cap\operatorname{Ord}=\alpha$。后一式的含义是 $x\in L_\alpha$ 且 $x$ 是真实序数，恰当且仅当 $x\in\alpha$（视 $\alpha$ 为 von Neumann 序数）。

证明：对于传递 $M$，每个 $a\in M$ 可用实际参数 $a$ 及公式 $z\in a$ 从 $M$ 定义，故 $M\subseteq\operatorname{Def}(M)$。每个可定义子集的元素均已在 $M$ 中，故 $\operatorname{Def}(M)$ 传递。由超限归纳，后继保留此前层、极限取全部此前层的并，得到传递性及单调性；幂集包含可定义子集且极限取并，故同层 $L_\alpha\subseteq V_\alpha$。

对于序数刻度，可采用等价定义“传递集且每个元素传递”。传递性可写作有界量词公式 $\forall y\in x\,\forall z\in y\,(z\in x)$，每个元素传递同样是有界量词组合。因此在传递层内实际求值认出的恰好是本层的真实序数：对内部公式的各有界候选集合逐项利用传递性，得到其外部实际集合论性质。零层序数刻度显然。若 $L_\alpha$ 的真实序数部分恰为 $\alpha$，上述有界公式无参数地在本层定义这个子集，所以 $\alpha\in L_{\alpha+1}$；旧序数仍在。反之，任何后继层序数都是 $L_\alpha$ 子集，且其成员全为序数，因而它是 $\alpha$ 的子集，只能属于 $\alpha$ 或等于 $\alpha$。于是后继层序数部分恰为 $\alpha+1$。在非零极限处，序数部分随层并取并；每个低于极限的序数都已经属于某个严格较低层（例如其后继层），故得到精确刻度。由超限归纳证明全部结论。

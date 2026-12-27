# #h-3003f04b5233b0f7 可构造层与累积层的首次严格差异

对应《逻辑与集合论》第十七章已独立审核的初始可构造层定理。使用实际 $\operatorname{Def}(M)$：从 $M$ 的幂集中取以 $M$ 中有限个真实参数及集合论一阶公式在 $M$ 内定义的子集。公式采用经典完备基 $\neg,\land,\exists$，与前章的集合论求值相同。空域的这一定义得到 $\{\varnothing\}$，符合原文约定。以下只构造所需的初始阶段 $L_0=\varnothing,L_{n+1}=\operatorname{Def}(L_n),L_\omega=\bigcup_n L_n,L_{\omega+1}=\operatorname{Def}(L_\omega)$；不主张已经构造一般 $L_\alpha$。

命题 #h-80cf48624e38bf3f（首次严格差异）：对每个自然数 $n$，$L_n=V_n$；并且 $L_\omega=V_\omega$，但 $L_{\omega+1}\subsetneq V_{\omega+1}$。

证明：当 $M$ 有限时，每个 $X\subseteq M$ 的元素可由一个有限参数元组枚举。一条有限析取公式 $z=a_1\lor\cdots\lor z=a_j$ 恰选出 $X$；空子集用矛盾式。因此 $\operatorname{Def}(M)=\mathcal P(M)$。每个 $V_n$ 有限，自然数归纳得 $L_n=V_n$；在第一极限处取并得到 $L_\omega=V_\omega$。已知 $V_\omega$ 的基数为 $\aleph_0$。对可数集合 $M$，公式可编码为保留全部构造和自然数变元索引的有限树；固定上下文大小的公式到这类树的编码是单射，故其可数。对每个固定有限参数元组长度，公式与 $M$ 的有限乘积的组合仍可数；对全部自然数长度取并，仍可数。每个 $\operatorname{Def}(M)$ 成员来自一个这样的实际代码，故 $\operatorname{Def}(M)$ 至多可数。另一方面 $V_{\omega+1}=\mathcal P(V_\omega)$ 的基数由 Cantor 定理严格超过 $\aleph_0$，不等于 $\operatorname{Def}(L_\omega)$。后者本已是前者的子集，故为严格包含。

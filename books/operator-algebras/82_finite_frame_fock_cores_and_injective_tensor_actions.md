# 第八十二章　忠实左作用怎样使 Fock 商的核代数成为递增极限

Fock 商代数中的规范作用把所有字按产生与湮灭的次数差分类，而固定点代数只留下次数差为零的部分。为了用这些同次词表示一串递增的小代数，我们首先需要知道，将一个模算子张量上更多对应因子时会不会把非零算子变为零。如果左作用忠实，这个危险可以排除。再利用有限框架保证每个次数层的恒等都是模紧算子，就能比较相邻次数层的作用，并将它们在商中拼成一个忠实的递增极限。

## 82.1　忠实左作用保证张量算子不丢失

设 $\mathcal A$ 为非零含幺 $C^*$ 代数，$E$ 为含幺对应模，左作用 $\varphi:\mathcal A\to\mathcal L(E)$ 忠实。本章还假设 $E$ 有有限 Parseval 框架 $(\eta_i)_{i=1}^r$。忠实性排除 $E=0$。沿用第八十章及八十一章中的 Fock 模、具体 Toeplitz 代数和模紧商 $\mathcal Q_F(E)$。

**命题 82.1（忠实的内张量放大）。** 更一般地，若 $X$ 为 Hilbert $B$ 模，$Y$ 为从 $B$ 到 $C$ 的对应模，其左表示 $\sigma:B\to\mathcal L(Y)$ 忠实，则
$$
\mathcal L(X)\to\mathcal L(X\otimes_B Y),\qquad S\mapsto S\otimes1
$$
是等距星同态。

**证明。** 命题 79.2 已给出星同态。若 $S\otimes1=0$，则任取 $x\in X,y\in Y$，
$$
0=\langle Sx\otimes y,Sx\otimes y\rangle
=\langle y,\sigma(\langle Sx,Sx\rangle_B)y\rangle.
$$
记 $b=\langle Sx,Sx\rangle_B$，它为正元。因为 $\sigma(b)\ge0$，上式说明 $\sigma(b)^{1/2}y$ 的自内积为零，故 $\sigma(b)^{1/2}y=0$ 对每个 $y$ 成立，即 $\sigma(b)=0$。忠实性给出 $b=0$，从而 $Sx=0$。任取 $x$ 得 $S=0$，因此星同态单射，并由 $C^*$ 代数的单射星同态等距性得到范数保持。$X=0$ 时结论平凡。

特别地，从 $E$ 的左作用忠实出发，经结合酉同构可以利用命题逐次张量 $E$，得每个高次 $E^{\otimes n}$ 的左作用 $\varphi_n$ 忠实；零次的标准模左作用也忠实。所有这些层非零。

## 82.2　有限框架的张量与层间嵌入

**命题 82.2（张量框架）。** 若 $(x_i)$ 是 $X$ 的有限 Parseval 框架，$(y_j)$ 是对应模 $Y$ 的有限 Parseval 框架，则 $(x_i\otimes y_j)_{i,j}$ 是 $X\otimes_B Y$ 的有限 Parseval 框架。

**证明。** 任取纯张量 $x\otimes y$，使用内张量积的半内积公式，
$$
\begin{aligned}
\sum_{i,j}(x_i\otimes y_j)\langle x_i\otimes y_j,x\otimes y\rangle
&=\sum_i x_i\otimes
\sum_j y_j\langle y_j,\sigma(\langle x_i,x\rangle)y\rangle\\
&=\sum_i x_i\otimes \sigma(\langle x_i,x\rangle)y\\
&=\left(\sum_i x_i\langle x_i,x\rangle\right)\otimes y
=x\otimes y .
\end{aligned}
$$
第一步是定义，第二步为 $Y$ 的框架关系，第三步为平衡关系，最后为 $X$ 的框架关系。有限秩一和有界，由纯张量有限和稠密，此式延拓为全模恒等算子。

于是每个 $E^{\otimes n}$ 都有有限框架（$n=0$ 为标准模的单位向量），且 $\mathcal K(E^{\otimes n})=\mathcal L(E^{\otimes n})$。记这一代数为 $K_n$；定义
$$
\alpha_n:K_n\to K_{n+1},\qquad \alpha_n(S)=S\otimes1_E
$$
其中对 $n=0$ 用 $E^{\otimes0}\otimes E\cong E$，其映射正是左作用。命题 82.1 保证 $\alpha_n$ 等距且单射，并且含幺。

对 $S\in K_n$，在 $\mathcal F(E)$ 上定义 $j_n(S)$：在次数低于 $n$ 的各层为零，在次数 $n+k$ 的层上为 $S\otimes1_{E^{\otimes k}}$；当 $k=0$，就是 $S$ 本身。经结合酉同构识别这些层，并利用张量范数界及直和的正尾段估计，得到可伴随算子；伴随逐层为 $S^*$ 的对应作用。$j_n$ 是等距星同态（在第 $n$ 层已有完整作用，其他层均收缩），不一定在 Fock 模上含幺。对 $\theta_{x,y}\in K_n$，第八十章的高次产生公式给出
$$
j_n(\theta_{x,y})=T^{(n)}_x(T^{(n)}_y)^*.
$$
低于 $n$ 次的层上两边为零；在第 $n+k$ 层的 $z\otimes w$ 上，两边给 $x\otimes\varphi_k(\langle y,z\rangle)w$。而对 $n=0$，它对应普通左乘 $xy^*$。由于所有 $K_n$ 是秩一算子的闭线性张成，$j_n(K_n)\subset\mathcal T_F(E)$。

## 82.3　在商中消除相邻层的有限缺陷

令 $\overline j_n$ 为 $j_n$ 与商映射 $\mathcal T_F(E)\to\mathcal Q_F(E)$ 的合成。

**定理 82.3（商内的忠实递增系统）。** 对每个 $n$，$\overline j_n$ 为等距含幺星同态，并且
$$
\overline j_{n+1}\circ\alpha_n=\overline j_n.
$$

**证明。** 在 Fock 模上比较 $j_n(S)$ 与 $j_{n+1}(\alpha_n(S))$。它们在次数低于 $n$ 的层上均为零，在次数 $n+1+k$ 的层上由张量结合律作用完全一致，而在第 $n$ 层前者为 $S$、后者为零。故其差仅是作用于第 $n$ 层的 $S$。因为 $S\in K_n$，这个差是 Fock 模上的模紧算子：在秩一情况下就是把两个向量包含入该层得到的秩一算子，对一般元素用范数逼近。取商得到兼容式。

若 $\overline j_n(S)=0$，则 $j_n(S)$ 模紧。记 $P_{\le N}$ 为次数截断。由 81.2 节的尾段范数判据，对任何这样的 $j_n(S)$ 有 $\|(1-P_{\le N})j_n(S)\|\to0$。然而任取 $k$ 使 $n+k>N$，它在该层的限制为 $S\otimes1_{E^{\otimes k}}$，由命题 82.1 与左作用忠实，范数恰为 $\|S\|$。因而所有尾段算子范数都不小于 $\|S\|$，迫使 $S=0$。所以 $\overline j_n$ 单射且等距。最后 $1-j_n(1_{K_n})$ 是前 $n$ 个次数层的投影之和，由有限框架各自模紧，故此差为模紧，商中 $\overline j_n(1_{K_n})=1$。

若删掉忠实性，某些张量放大可能把非零算子变为零，于是“每个尾段仍看到同一范数”的论证失败，而不只是商中单位类略有不同。

## 82.4　不动点代数的全部生成元

**命题 82.4（生成词的正常形式）。** $\mathcal T_F(E)$ 是下面单项式的线性张成之范数闭包：
$$
T^{(n)}_x(T^{(m)}_y)^*,\qquad
x\in E^{\otimes n},\ y\in E^{\otimes m},\ n,m\ge0.
$$

**证明。** 先只取纯张量（零次取代数元素）。这类词的星伴随仍是同样形状。相乘时，中间会出现某个湮灭字乘产生字，在内侧先利用 $T_u^*T_v=\pi_\infty(\langle u,v\rangle)$，然后利用左右作用关系把代数系数吸收到相邻的产生算子或其伴随中。重复消去配对的首因子，直到中间只剩产生字、湮灭字或 $\pi_\infty(a)$；最后一个情形也可吸收到邻接的字中（若为空字，则当作 $T^{(0)}_a$）。所以乘积仍为这一形状，或在展开有限线性和时为其线性组合。该张成包含全部生成元，因为 $\pi_\infty(a)=T^{(0)}_a(T^{(0)}_1)^*$，产生算子可取 $m=0,y=1$。其闭包为所求代数。一般张量由纯张量有限和逼近，由第八十章的等距产生映射也可列入上述张成及闭包。

规范平均将这种单项式中 $n\ne m$ 的全部项消去，而对 $n=m$ 保持不变。因此固定点代数在商中等于所有同次单项式闭线性张成，原因是每个固定元素可以先被任意星多项式逼近、再使用收缩平均。根据 82.2 节的秩一关系，同次项就是 $\overline j_n$ 的秩一像。定理 82.3 给这些像递增、等距、兼容，得到
$$
\mathcal Q_F(E)^\gamma
=\overline{\bigcup_{n\ge0}\overline j_n(K_n)}
\cong\varinjlim(K_n,\alpha_n).
$$
这里的递增极限可以直接理解为等距嵌入后的并的范数闭包；不动点代数常称为核代数（core）。它不必是有限维代数的极限，因为每个 $K_n$ 已经含有基础代数的结构。

## 习题

[查看本章题解](SOLUTIONS.md#第八十二章)

<div data-mb-exercise="ch82-ex01">

**练习 82.1（不忠实作用可杀掉算子）。** 沿用练习 80.4 的 $\mathcal A=\mathbb C\oplus\mathbb C$ 对应模 $E$。取 $X=\mathcal A$ 标准模，说明哪个非零左乘投影经 $S\mapsto S\otimes1_E$ 变为零。

</div>

<div data-mb-exercise="ch82-ex02">

**练习 82.2（自由列的张量框架）。** 设 $E=\mathcal A^r$、$r\ge1$，左作用逐坐标左乘。证明长度 $n$ 的标准字构成 $E^{\otimes n}$ 的正交单位列族，并通过框架结论识别 $K_n$。

</div>

<div data-mb-exercise="ch82-ex03">

**练习 82.3（相邻次数的差）。** 在 $E=\mathcal A$ 的乘法对应模上，计算 $j_n(a)$ 的逐坐标作用和 $j_n(a)-j_{n+1}(a)$，验证后者模紧。

</div>

<div data-mb-exercise="ch82-ex04">

**练习 82.4（单产生元的核）。** 当 $E=\mathcal A$ 时，识别 $K_n,\alpha_n$ 及商 $\mathcal Q_F(E)$ 的不动点代数，说明每个同次产生字在商中的值。

</div>

<div data-mb-exercise="ch82-ex05">

**练习 82.5（消去中间词且保留次序）。** 对 $x,y,z,w\in E$，计算 $T_xT_y^*T_zT_w^*$，将它写为正常形式。

</div>

# 第十八章　张量幂的双中心化：酉群和位置置换

把同一个酉矩阵作用到每个张量因子上，和调换几个因子的次序，显然可以互换。较难的问题是，除了置换的线性组合，还有没有其他算子能与所有这些酉变换交换？答案是否定的，即使因子多于可选的基向量、不同置换之间已发生线性依赖，结论也不变。本章分别用极化、矩阵极分解和正交投影证明这对交换关系，并以低阶张量说明怎样从交换代数读出对称与反对称分量。

## 18.1 两种同时作用在一个空间上的操作

固定 \(n,r\ge1\)，令 \(V=\mathbb C^n,\ W=V^{\otimes r}\)。对 \(U\in \mathrm U(n)\)，在各位置同时实施 \(U\)，得 \(U^{\otimes r}\in\operatorname{End}(W)\)。对 \(\sigma\in S_r\)，定义
\[
 P_\sigma(v_1\otimes\cdots\otimes v_r)
   =v_{\sigma^{-1}(1)}\otimes\cdots\otimes v_{\sigma^{-1}(r)}.
\]
这样 \(P_\sigma P_\tau=P_{\sigma\tau}\)，而且 \(P_\sigma^*=P_{\sigma^{-1}}\)。记这两类算子的复线性张成为
\[
 \mathcal U=\operatorname{span}_{\mathbb C}\{U^{\otimes r}:U\in\mathrm U(n)\},
 \qquad
 \mathcal S=\operatorname{span}_{\mathbb C}\{P_\sigma:\sigma\in S_r\}.
\]
它们都是含单位且对伴随封闭的代数：乘积和伴随还来自同一群。对算子集合 \(\mathcal A\)，令 \(\mathcal A'\) 表示与其中每个成员交换的全体算子。直接在纯张量上比较先后次序即知 \(\mathcal U\subseteq\mathcal S'\)。

## 18.2 先算位置置换的交换代数

选矩阵单位可见，\(\operatorname{End}(W)\) 与 \(\operatorname{End}(V)^{\otimes r}\) 同构：后者的矩阵单位张量恰是前者的矩阵单位。用 \(P_\sigma\) 共轭，对应把 \(r\) 个矩阵位置按 \(\sigma\) 置换。一个与所有置换交换的算子，等于自己在这种共轭作用下的平均。故 \(\mathcal S'\) 由简单张量的轨道和线性张成。

**引理。** \(\mathcal S'=\operatorname{span}_{\mathbb C}\{X^{\otimes r}:X\in\operatorname{End}(V)\}\)，且其维数为 \(\binom{n^2+r-1}{r}\)。

**证明。** 每个 \(X^{\otimes r}\) 对位置置换不变。反过来，任取 \(X_1,\ldots,X_r\in\operatorname{End}(V)\)，有极化恒等式
\[
 \sum_{J\subseteq\{1,\ldots,r\}}(-1)^{r-|J|}
            \left(\sum_{j\in J}X_j\right)^{\otimes r}
   =\sum_{\sigma\in S_r}X_{\sigma(1)}\otimes\cdots\otimes X_{\sigma(r)}.
\]
展开左式后，某个索引若没有出现，则所有包含和不包含该索引的 \(J\) 项两两相消；要在 \(r\) 个位置上用全 \(r\) 个索引，只能每个出现一次。右式因此是轨道求和，若某些矩阵相同，一整条轨道仅多出统一的重复因子。平均任意矩阵单位张量即可证明张成。不同轨道和在矩阵单位张量基中的支撑互不相交，所以还线性无关。一个轨道恰由每种矩阵单位的重数确定，也就是把 \(r\) 分给 \(n^2\) 类的非负整数列，总数为所示二项式系数。

在右侧只用酉矩阵也足够。为此先令 \(K=K^*\in\operatorname{End}(V)\)。实参数 \(s\) 下 \((e^{isK})^{\otimes r}\in\mathcal U\)；在 \(s=0\) 求导再乘 \(1/i\)，得到
\[
 L_K=\sum_{h=1}^r I^{\otimes(h-1)}\otimes K\otimes I^{\otimes(r-h)}
 \in\mathcal U.
\]
这是因为有限维线性空间 \(\mathcal U\) 闭，差商属于它。各位置的加项两两交换，故 \(e^{L_K}=(e^K)^{\otimes r}\)；将指数级数放在这个封闭代数里可见它也属于 \(\mathcal U\)。每个可逆矩阵都可写成 \(Ue^K\)：取 \(H=(X^*X)^{1/2}>0\)，\(U=XH^{-1}\) 酉，且 \(K=\log H\) 自伴。于是 \(X^{\otimes r}=U^{\otimes r}e^{L_K}\in\mathcal U\)。奇异矩阵可用可逆矩阵逼近，例如取趋于零又避开有限多个坏值的 \(t\) 使 \(X+tI\) 可逆。取极限得到 \(\mathcal S'=\mathcal U\)。

## 18.3 换一边再取交换代数

**引理（有限维双交换）。** 若 \(\mathcal A\) 是有限维复内积空间 \(W\) 上包含单位并对伴随封闭的算子代数，则 \(\mathcal A''=\mathcal A\)。

**证明。** 设 \(w_1,\ldots,w_D\) 是 \(W\) 的一组基，在 \(W^{\oplus D}\) 中考虑
\[
 M=\{(Aw_1,\ldots,Aw_D):A\in\mathcal A\}.
\]
它是线性子空间，对每个 \(A^{\oplus D}\) 及其伴随都不变。因此 \(M^\perp\) 也不变，投影 \(F\) 到 \(M\) 与每个 \(A^{\oplus D}\) 交换。把 \(F\) 按副本分块，所有块 \(F_{ij}\) 都属于 \(\mathcal A'\)。若 \(B\in\mathcal A''\)，则 \(B^{\oplus D}\) 与 \(F\) 交换。由于 \((w_1,\ldots,w_D)\in M\)，其像 \((Bw_1,\ldots,Bw_D)\) 仍在 \(M\)，于是存在 \(A\in\mathcal A\) 在整组基上与 \(B\) 相同。故 \(B=A\)。反向包含来自交换关系的定义。

**定理（Schur–Weyl 的交换代数形式）。** 对任意 \(n,r\ge1\)，有
\[
 \mathcal S'=\mathcal U,\qquad \mathcal U'=\mathcal S.
\]

**证明。** 第一式由极化与极分解得到；对它再取交换代数，双交换引理把 \(\mathcal S''\) 还原为 \(\mathcal S\)。

注意这个结论只要求位置置换张成，不要求它们构成基。若 \(n\ge r\)，施于 \(e_1\otimes\cdots\otimes e_r\)，不同置换得到不同基张量，故线性无关。若 \(n<r\)，在每个基张量中总有一对相同的基向量。交换这两个位置固定原张量，而使置换的符号反转，所以
\[
 \sum_{\sigma\in S_r}\operatorname{sgn}(\sigma)P_\sigma=0.
\]
这也是下一章需要在 Gram 矩阵奇异时仍能计算平均的原因。

## 18.4 二阶的两个分量

令 \(r=2\)，置换算子只有 \(I\) 与翻转 \(F(v\otimes w)=w\otimes v\)。投影 \((I+F)/2\) 与 \((I-F)/2\) 分别得到对称和交替张量空间。对 \(n\ge2\) 两者都非零，且 \(\mathcal U'\) 在每一块上只给标量。若某块里还有真不变子空间，则其在 \(W\) 中的正交投影也与每个 \(U^{\otimes2}\) 交换（酉变换和逆都保该空间），但该投影在所在块上非标量，矛盾。若两块等价，非零交织映射延零到另一块，会给 \(\mathcal U'\) 增加一个非零的跨块算子，也矛盾。由此得到两个不等价的不可约表示，无需先写下所有权。

## 习题

<div data-mb-exercise="ch18-ex01">

取 \(n=2,r=3\)。计算 \(\dim\mathcal U\)，证明六个 \(P_\sigma\) 之间只有一条独立线性关系，进而求 \(\dim\mathcal S\)。

</div>

<div data-mb-exercise="ch18-ex02">

在 \(r=2\) 时求两个翻转特征空间的维数；当 \(n=2\) 时，说明交替块上的表示为何恰是行列式。

</div>

<div data-mb-exercise="ch18-ex03">

证明把 \(\mathrm U(n)\) 换成 \(\mathrm{SU}(n)\) 不改变它在固定纯张量幂 \(V^{\otimes r}\) 上的交换代数，也不改变张成代数。为何这不意味着两群的不变向量相同？给出 \(r=n\) 的例子。

</div>

<div data-mb-exercise="ch18-ex04">

令 \(V=\mathbb C^2\)。在 \(V^{\otimes3}\) 中，证明首两个位置反对称和末两个位置反对称的子空间分别等价于 \(\det\otimes V\)，而且它们的直和为全对称子空间的正交补。此处直和不要求两子空间正交。

</div>

<div data-mb-exercise="ch18-ex05">

令 \(r\ge2\)，对最后一个位置取部分迹 \(\operatorname{Tr}_{r}\)。若从 \(\sigma\) 的循环中删去 \(r\) 得到 \(\widehat\sigma\in S_{r-1}\)，证明当 \(\sigma(r)=r\) 时 \(\operatorname{Tr}_{r}(P_\sigma)=nP_{\widehat\sigma}\)，否则 \(\operatorname{Tr}_{r}(P_\sigma)=P_{\widehat\sigma}\)。

</div>

[查看本章题解](SOLUTIONS.md#第十八章)

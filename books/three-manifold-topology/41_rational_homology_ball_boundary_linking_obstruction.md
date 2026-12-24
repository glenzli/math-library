# 第四十一章　一个三维流形若能填成有理同调球，挠链环为何必须有半数方向相消

闭定向三维流形的某些一阶挠类在四维填充空间内部会消失，但并非任何有限群及其链环读数都允许这样的消失。若四维区域具有普通四球的有理同调，边界链环配对中存在一个恰等于自身正交补的子群。我们用 Bockstein 与 Poincaré–Lefschetz 对偶给出短而完整的证明，再用前章的奇素数判据制作阶数平方仍无法围填的具体例子。

## 41.1 四维有理同调球和边界消失子群

设 $W$ 为紧、连通、定向光滑四维流形，边界 $M=\partial W$ 非空且连通，定向取诱导边界定向。假设

$$
H_i(W;\mathbb Q)=
\begin{cases}\mathbb Q,&i=0,\\0,&i>0.\end{cases}
$$

称 $W$ 为有理同调四球。这不要求 $W$ 与标准四球同胚，甚至不要求 $H_1(W;\mathbb Z)$ 为零。由 Poincaré–Lefschetz 对偶和边界长正合列，$M$ 是有理同调三球：$H_0(M;\mathbb Q)=H_3(M;\mathbb Q)=\mathbb Q$，$H_1,H_2$ 的有理同调为零。因此 $T=H_1(M;\mathbb Z)$ 是有限阿贝尔群，全部为挠。

令 $i:M\hookrightarrow W$，以及消失子群

$$
K=\ker[i_*:H_1(M;\mathbb Z)\to H_1(W;\mathbb Z)].
\tag{41.1}
$$

边界长正合列给 $K=\operatorname{im}(\partial:H_2(W,M;\mathbb Z)\to H_1(M;\mathbb Z))$。目标是证明 $K$ 等于它对于挠链环配对的正交补，而不仅是证明 $\lambda_M(K,K)=0$。

## 41.2 Bockstein 与 Poincaré–Lefschetz 对偶的精确对齐

在 $W$ 与 $M$ 上均使用系数短正合列 $0\to\mathbb Z\to\mathbb Q\to\mathbb Q/\mathbb Z\to0$。因为 $H^1(W;\mathbb Q)=H^2(W;\mathbb Q)=0$，其 Bockstein 连接箭头

$$
\beta_W:H^1(W;\mathbb Q/\mathbb Z)
\xrightarrow{\ \cong\ }H^2(W;\mathbb Z)
$$

为同构。对 $M$ 同理 $\beta_M$ 也为同构。两者与包含诱导的上同调限制满足自然性

$$
\beta_M i^*=i^*\beta_W .
\tag{41.2}
$$

另一方面，四维 Poincaré–Lefschetz 对偶将 $H^2(W;\mathbb Z)$ 同构为 $H_2(W,M;\mathbb Z)$，三维 Poincaré 对偶将 $H^2(M;\mathbb Z)$ 同构为 $H_1(M;\mathbb Z)$。对偶及相应边界公式满足 $\partial(\eta\cap[W,M])=\pm (i^*\eta)\cap[M]$；由于这里只读像子群，定向约定可能带来的整体符号不影响这个像。于是 (41.1) 等价于

$$
K=\operatorname{PD}_M\big(\operatorname{im}
[i^*:H^2(W;\mathbb Z)\to H^2(M;\mathbb Z)]\big).
\tag{41.3}
$$

由[第 8 章](08_torsion_linking_pairings_and_duality.md)，在 $M$ 的有理同调球情形，挠链环配对诱导同构

$$
T\longrightarrow T^\vee,\qquad x\longmapsto\lambda_M(x,\cdot),
$$

它就是 $\operatorname{PD}_M^{-1}$、$\beta_M^{-1}$ 以及 $H^1(M;\mathbb Q/\mathbb Z)\cong\operatorname{Hom}(T,\mathbb Q/\mathbb Z)$ 的求值识别依次复合（关于整体方向的符号随原链环约定固定）。由 (41.2)、(41.3)，该同构恰将 $K$ 送到限制字符的像

$$
\operatorname{im}
\left[\operatorname{Hom}(H_1(W;\mathbb Z),\mathbb Q/\mathbb Z)
\xrightarrow{\ i_*^* \ }
\operatorname{Hom}(T,\mathbb Q/\mathbb Z)\right].
\tag{41.4}
$$

此处一次上同调用通用系数求值公式，$H_0$ 自由，所以没有额外的 $\operatorname{Ext}$ 项。我们没有假定 $i_*:T\to H_1(W)$ 为满射。

## 41.3 代谢子群定理

任何从 $H_1(W;\mathbb Z)$ 拉回的字符都在 $K=\ker i_*$ 上为零。反之若字符 $\chi:T\to\mathbb Q/\mathbb Z$ 杀掉 $K$，它先经过 $T/K\cong\operatorname{im}i_*$ 因子化，再由上一章 (40.2) 的有限群字符延拓论证延拓到 $H_1(W;\mathbb Z)$ 全群（后者因有理同调条件也是有限群）。所以 (41.4) 的像恰为 $K$ 的消去子群：

$$
\{\chi\in T^\vee:\chi(K)=0\}.
$$

在非奇异链环同构下，这正对应 $K^\perp$。结合 (41.3)，得到

$$
\boxed{
K=K^\perp,\qquad |H_1(M;\mathbb Z)|=|K|^2.
}
\tag{41.5}
$$

这就是有理同调球边界的代谢链环障碍。阶数平方是其直接推论，而不是全部信息。证明说明了为什么这里真正消失在内部的那一组边界类已经达到最大相消，而无需先构造四维内部中的相交圆盘来估计交数。

## 41.4 阶数为平方仍然可能不能围填

取任一闭定向三维有理同调球 $Y$，其一阶同调为 $C_p$，$p$ 是满足 $p\equiv3\pmod4$ 的奇素数。例如可取一份阶为 $p$ 的透镜空间（第 2、8 章）。在某个生成元上其配对为 $a/p$，$a$ 为模 $p$ 的单位。

令 $M=Y\#Y$，两个部分用相同取向。由 (8.3)，其主要链环形式对角化为

$$
\frac1p\begin{pmatrix}a&0\\0&a\end{pmatrix}.
$$

挠群的大小是 $p^2$，通过阶数平方检验；但按 (40.3)，一个二阶正交空间代谢必须有行列式分子平方类为 $-1$，而这里是 $a^2$，为平方。由于 $p\equiv3\pmod4$ 时 $-1$ 为非平方，两者矛盾。还可直接看出：非零全零一维子空间需要 $u^2+v^2=0$，若 $v\ne0$ 则 $-1=(u/v)^2$，不可能；若 $v=0$，则 $u=0$。所以这种 $M$ 绝不可能是四维有理同调球的边界。

若将其中一份反转取向，$Y\#(-Y)$ 的配对分子变为 $a,-a$，立刻有代谢子群；实际上它确实有一个有理同调球填充。取 $Y$ 挖去一个开三球所得 $Y^\circ$，它具有点的有理同调（由球边界粘回的长正合列，三次基本类在所移除球上局部度为一，得到挖球后不存在二次有理同调）。令 $W=Y^\circ\times[0,1]$，其有理同调仍为点，经过将角部圆滑化后成为有理同调四球；边界由两份挖球的 $Y$ 以相反定向沿球面筒粘合，正是 $Y\#(-Y)$（整体取向可按需要选择）。这是一个具体成功例，不意味着只要链环配对代谢就能构造有理同调球。

还有另一边界情形：若 $T$ 是阶为完全平方 $n^2$ 的循环群，非奇异配对形如 $a/n^2$，子群 $nT$ 始终是代谢子群。仅靠 (41.5) 无法继续区分这些循环平方阶流形能否真正围填。因此本章提供的是可明确应用的必要障碍，不是完整围填分类。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 设 $G$ 为有限阿贝尔群，$L$ 为子群。证明 $L$ 上任一到 $\mathbb Q/\mathbb Z$ 的字符都可延拓到 $G$；据此再证明 (41.4) 的像正是所有在 $K$ 上为零的字符。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 对循环群 $T=\mathbb Z/n^2$ 上的任意非奇异链环配对，证明 $K=nT$ 是代谢子群。此时能否由第 41.3 节推出对应三维流形一定是一个有理同调球的边界？

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 若 $Y$ 的一阶同调为 $\mathbb Z/7$，证明 $Y\#Y$ 不能围填为有理同调球，而 $Y\#(-Y)$ 的链环障碍通过。将七改为五后，相同取向的连通和是否仍能由这一障碍排除？

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 对有理同调三球 $Y$，构造 $Y\#(-Y)$ 的有理同调四球填充，并在挖球部分的基本同调识别下写出其边界一阶同调到填充空间的映射及核。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 如果一个有理同调三球的一阶链环配对为 $(\mathbb Z/5)^4$ 上 $\operatorname{diag}(1,1,1,2)/5$，能否成为有理同调四球的边界？逐条核对阶数平方及行列式平方类。

</div>

[查看本章题解](SOLUTIONS.md#第四十一章)

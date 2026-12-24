# 第二十九章　Clark 基、边界求积与压缩移位的酉补全

若 $B=z^n$，模型空间 $K_B$ 只是次数不超过 $n-1$ 的多项式。将它们在 $n$ 个等间距圆周点取值，可以精确恢复系数和范数，这正是离散 Fourier 变换。对一般有限 Blaschke 积，单项式不再是自然基，采样点也不再等间距；上一章的纤维节点和权恰好补上这两处变化。然后，同一批采样点又会成为一个酉矩阵的全部特征值。

## 29.1　用边界纤维替换一组内部坐标

设 $B$ 是次数 $n\ge1$ 的有限 Blaschke 积，$K_B=H^2\ominus BH^2$。保持 [第 25 章](25_hardy_model_spaces_and_finite_blaschke_compressions.md) 内积第一变量线性的约定。该章给出的有限正交基由有理函数组成，分母在闭盘不为零，故 $K_B$ 中每个函数都可在整个圆周取值。对 $\zeta\in\mathbb T$，点核 $k_\zeta^B$ 仍由
$$
k_\zeta^B(z)=\frac{1-\overline{B(\zeta)}B(z)}{1-\bar\zeta z}
$$
给出。这不是直接把无限维的 Hardy 核放到边界：先把盘内核在有限正交基 $h_j$ 下展开成 $\sum_j\overline{h_j(w)}h_j$，让 $w\to\zeta$，有限维的范数极限就存在。由此得到上式和 $\langle f,k_\zeta^B\rangle=f(\zeta)$。式中的 $z=\zeta$ 是可去点，取极限得 $k_\zeta^B(\zeta)=D_B(\zeta)$。

**定理 29.1（有限 Clark 基）。** 固定 $\alpha\in\mathbb T$，记 $\zeta_j$ 为 $B=\alpha$ 的圆周纤维，$w_j=1/D_B(\zeta_j)$。则 $e_j=\sqrt{w_j}\,k_{\zeta_j}^B$ 是 $K_B$ 的正交规范基。特别地，
$$
\langle f,g\rangle_{H^2}
=\sum_{j=1}^n w_j f(\zeta_j)\overline{g(\zeta_j)},\qquad
f(z)=(1-\bar\alpha B(z))\sum_{j=1}^n\frac{w_j f(\zeta_j)}{1-\bar\zeta_j z}.
\tag{29.1}
$$
反过来，任意 $n$ 项边界数据都由一个且仅一个 $K_B$ 函数实现。

**证明。** 若 $i\ne j$，$\langle k_{\zeta_j}^B,k_{\zeta_i}^B\rangle=k_{\zeta_j}^B(\zeta_i)=0$，因为分子中的两个 $B$ 值均为 $\alpha$ 而分母不为零。对角内积是 $D_B(\zeta_j)>0$。乘以平方根权即得 $n$ 个正交单位向量；空间维数是 $n$，故它们成基。基系数为 $\langle f,e_j\rangle=\sqrt{w_j}f(\zeta_j)$，给出两式。任给数据 $y_j$，取 $f=\sum_j w_j y_j k_{\zeta_j}^B$ 即在节点上逐一返回 $y_j$；基系数也给出唯一性。

这条求积恰好对 $f\bar g$（$f,g\in K_B$）精确，不能理解成有限点就能精确计算任何连续函数的圆周积分。比如连续非负函数 $\prod_j|\zeta-\zeta_j|^2$ 在采样点全零，圆周平均却严格正。反过来，对一个单独的 $K_B$ 函数，重建不是近似；取值矩阵在 **加权** 欧氏范数下就是等距同构。

## 29.2　压缩移位只在一个方向丢掉了信息

记 $T_B=P_B S|_{K_B}$，其中 $Sf=zf$。设 $c=B(0)$，引入两个向量
$$
v=S^*B=\frac{B-c}{z},\qquad k_0^B=1-\bar c B.
$$
两者都属于 $K_B$，且范数平方同为 $1-|c|^2$。对 $v$，这是由 $B$ 的 $H^2$ 单位范数和后移公式得出；而对任意 $h\in H^2$，$\langle v,Bh\rangle=\langle B,zBh\rangle=\langle1,zh\rangle=0$。对 $k_0^B$，用核的范数公式。

对 $f\in K_B$，$zf$ 在 $BH^2$ 方向的投影只会落在 $\mathbb C B$。事实上，$BH^2=\mathbb CB\oplus zBH^2$，且对于 $h\in H^2$，$\langle zf,zBh\rangle=\langle f,Bh\rangle=0$。丢掉的系数是 $\langle zf,B\rangle=\langle f,v\rangle$，所以
$$
T_B f=zf-\langle f,v\rangle B.
\tag{29.2}
$$
特别地，$T_B f=zf$ 对所有 $f\perp v$ 成立。这部分保持范数，且像落在 $\{g\in K_B:g(0)=0\}=(k_0^B)^\perp$，两个子空间同为 $n-1$ 维，故像等于整个 $(k_0^B)^\perp$。若要求在这部分上不改动，只须把剩下的一个方向 $v$ 送到 $k_0^B$ 的某个单位相位倍数，就能补成一个酉算子。

**定理 29.2（酉补全与纤维谱）。** 对 $\alpha\in\mathbb T$，令
$$
U_\alpha f=T_B f+
  \frac{\alpha}{1-\bar c\alpha}\langle f,v\rangle k_0^B.
\tag{29.3}
$$
$U_\alpha$ 是酉算子，且在 Clark 基中对角矩阵的对角恰为 $\zeta_1,\ldots,\zeta_n$。这些 $U_\alpha$ 恰为所有在 $v^\perp$ 上与 $T_B$ 相同的酉算子。

**证明。** 在节点上 $B(\zeta_j)=\alpha$、$k_0^B(\zeta_j)=1-\bar c\alpha$。由式（29.2）可见，式（29.3）中的修正项恰好把被减掉的量加回来，因此
$$
(U_\alpha f)(\zeta_j)=\zeta_j f(\zeta_j).
$$
结合式（29.1），在正交坐标下这是逐项乘以单位模数，故酉且给指定对角矩阵。另一方面 $T_B v=P_B(B-c)=-c k_0^B$；代入修正项得
$$
U_\alpha v=\frac{\alpha-c}{1-\bar c\alpha}k_0^B.
$$
系数随 $\alpha\in\mathbb T$ 恰遍历所有单位相位，因为 $\alpha\mapsto(\alpha-c)/(1-\bar c\alpha)$ 是圆盘自同构的边界限制。上一段的单方向补全描述说明没有遗漏。

## 29.3　为什么谱权有时多一个常数

酉矩阵的谱权取决于用哪个向量观测它。对 $k_0^B$，其 Clark 坐标为 $\sqrt{w_j}(1-\bar c\alpha)$，故对任意整数 $m$ 有
$$
\langle U_\alpha^m k_0^B,k_0^B\rangle
=|1-\bar c\alpha|^2\sum_{j=1}^n w_j\zeta_j^m.
\tag{29.4}
$$
这就是说 $k_0^B$ 的标量谱测度是 $|1-\bar c\alpha|^2\mu_\alpha$。当 $c=0$，$k_0^B=1$ 是单位向量，这两个测度对每个参数都直接相同；一般情形要保留式中的比例，并把谱权总质量和概率归一化区分开。

例如 $B=z^n$ 时，$v=z^{n-1}$、$k_0^B=1$。压缩移位使最后一个单项式变成零，$U_\alpha$ 把它改送到 $\alpha$，前 $n-1$ 步不变。因而走满 $n$ 步乘 $\alpha$，特征值正是 $\zeta^n=\alpha$ 的根。这里有限 Fourier 采样、均匀的纤维权和酉矩阵的周期移位，恰是同一个结构的三种写法。

## 习题

[本章习题解答](SOLUTIONS.md#第二十九章)

<div data-mb-exercise="ch29-ex01">

**练习 29.1。** 令 $B=z^n$、$\alpha=e^{i\theta}$。写出从多项式系数到 Clark 坐标的矩阵，直接用根的等比求和验证其酉性，并算出 $U_\alpha$ 的单项式基矩阵与 $n$ 次幂。

</div>

<div data-mb-exercise="ch29-ex02">

**练习 29.2。** 设 $B=z(z-a)/(1-az)$、$0<a<1$、$\alpha=1$。在 $K_B$ 中插出 $f(1)=1$、$f(-1)=0$。用幂级数再验 $\|f\|_{H^2}^2=(1-a)/2$。

</div>

<div data-mb-exercise="ch29-ex03">

**练习 29.3。** 对同一个二次积改用 $\alpha=-1$。求两个节点和权；用它们验证函数 $1$ 与 $z/(1-az)$ 在 $H^2$ 中确实正交，并给出后者的范数平方。

</div>

<div data-mb-exercise="ch29-ex04">

**练习 29.4。** 取一次积 $B(z)=(z-a)/(1-az)$、$0<a<1$。在 $K_B$ 的单位基下分别计算 $T_B$ 和 $U_1$。求 $\mu_1$ 的总质量、$k_0^B$ 的谱测度总质量与单位化后谱测度总质量。

</div>

<div data-mb-exercise="ch29-ex05">

**练习 29.5。** 对任意非常数有限 $B$，证明：若一个酉算子 $U$ 满足 $\operatorname{rank}(U-T_B)=1$，即便没有预先指定它在哪个子空间保持 $T_B$ 不变，也必有 $U=U_\alpha$。提示：在差算子的核上比较式（29.2）前后的范数。

</div>

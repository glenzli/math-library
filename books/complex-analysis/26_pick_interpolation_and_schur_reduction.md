# 第二十六章　圆盘里指定几处数值，怎样判断它们能由同一个有界函数实现

只在圆盘内固定一个值，总能用常数函数完成。固定两处，Schwarz–Pick 已开始限制它们相隔多远；固定三处或更多，只逐对比距离则未必能把所有要求对上。我们要从有限读数造出一张矩阵，并证明：把第一对点和值都移到原点后，除去的那个零点，恰好对应矩阵消去的一个行列方向。

## 26.1 把所有点值一起放进核矩阵

设 $z_1,\ldots,z_n\in\mathbb D$ 互异，目标 $w_1,\ldots,w_n\in\mathbb C$。一个 Schur 函数是圆盘内全纯且 $\sup_{\mathbb D}|f|\le1$ 的函数，允许模一常数。定义 Pick 矩阵
$$
P_{ij}=\frac{1-w_i\overline{w_j}}{1-z_i\overline{z_j}}\quad(1\le i,j\le n).
\tag{26.1}
$$

**命题 26.1（核的正性给必要条件）。** 若存在 Schur 函数满足 $f(z_i)=w_i$，则 $P$ 半正定。

**证明。** 在第二十五章的 Hardy 空间中，乘法算子 $M_f$ 是收缩：在每个半径的圆周上积分，$|fg|\le|g|$，再取径向平方均值上确界。再生核 $k_z(\zeta)=(1-\bar z\zeta)^{-1}$ 给 $M_f^*k_z=\overline{f(z)}k_z$。因此 $P_{ij}=\langle(I-M_fM_f^*)k_{z_j},k_{z_i}\rangle$。对任意系数向量，二次型就是把 $I-M_fM_f^*$ 用在一份有限核向量线性组合后的自配对；由收缩性非负。这一步证出的是整个矩阵正性，不只若干二阶小行列式非负。

## 26.2 删掉一个点，得到另一个同型问题

对 $a\in\mathbb D$ 写 $\phi_a(z)=(z-a)/(1-\bar a z)$；其逆为 $\phi_a^{-1}(\zeta)=(a+\zeta)/(1+\bar a\zeta)$。先限制为满足 $|w_i|\le1$ 的数据，否则不可能有解。若 $a=z_1,b=w_1$ 且 $|b|<1$，移动输入与输出后，令
$$
g(\zeta)=\frac{\phi_b(f(\phi_a^{-1}(\zeta)))}{\zeta}.
\tag{26.2}
$$
分子在零处为零，故商按全纯延拓取零处值。Schwarz 引理给 $g$ 也是 Schur 函数。反过来，对任意 Schur 函数 $g$，
$$
f(z)=\phi_b^{-1}\!\left(\phi_a(z)g(\phi_a(z))\right)
\tag{26.3}
$$
是 Schur 函数且取 $f(a)=b$，两构造互为逆。其余条件落在 $u_i=\phi_a(z_i)\ne0$、$g(u_i)=v_i/u_i$ 上，这里 $v_i=\phi_b(w_i)$。

**定理 26.2（有限 Pick 插值判据）。** 给定的有限读数可由 Schur 函数插值，当且仅当 $P$ 半正定。若 $P$ 半正定且 $|w_1|<1$，则上述约简的数据 Pick 矩阵 $\widehat P$ 半正定，并满足
$$
\operatorname{rank}P=1+\operatorname{rank}\widehat P.
\tag{26.4}
$$

**证明。** 必要性已证。设 $P$ 半正定，对角元给每个 $|w_i|\le1$。若某一 $|w_i|=1$，该行对角为零；任取它和另一行的二阶主块，半正定迫使该行所有非对角元为零。由式（26.1），全部 $w_j$ 都等于 $w_i$，故模一常数解可用，并由最大模原理唯一。

若 $|b|<1$，构造由 $u_i,v_i$ 得到的矩阵 $\widetilde P$。由
$$
1-\phi_a(z)\overline{\phi_a(y)}
=\frac{(1-|a|^2)(1-z\bar y)}{(1-\bar a z)(1-a\bar y)}
$$
及对于 $b,w_i$ 的同一恒等式，知 $\widetilde P=DPD^*$，其中 $D$ 的对角元是
$\sqrt{(1-|b|^2)/(1-|a|^2)}(1-\bar a z_i)/(1-\bar b w_i)$，都非零。$u_1=v_1=0$，故 $\widetilde P$ 的第一行第一列全是一。消去该条共同方向后的 Schur 补在 $i,j\ge2$ 处为
$$
\widetilde P_{ij}-1
=\frac{u_i\bar u_j-v_i\bar v_j}{1-u_i\bar u_j}
=u_i\bar u_j\,\widehat P_{ij}.
$$
首主元是一，初等合同变换将矩阵分成这个一和 Schur 补，因此后者半正定，秩减少一。对互异点而言所有剩余 $u_i$ 都非零，去掉其左右的可逆对角因子就得到 $\widehat P$ 及式（26.4）。归纳点的个数：无条件时任选 Schur 函数；模一情形已有常数解；若只剩内部数据，约简到更少点有解，再由式（26.3）还原。若原数据只有一点，约简矩阵为空，其秩取零。

因此 Schur 补不只是对必要条件做一轮测试；它真正保留了剩余选择，并给出从尾部函数反向重建整个插值的公式。

## 习题

[本章习题解答](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 对 $(z_1,z_2)=(0,1/2)$、$(w_1,w_2)=(0,1/4)$，计算 $P$ 与它的 Schur 补，给一个由常数尾函数生成的插值解。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 对 $(0,1/3)\mapsto(0,1/2)$，分别用 Schwarz 引理和 Pick 矩阵说明没有 Schur 插值。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** 按本章约简处理 $(1/2,0)\mapsto(1/3,0)$，先找新读数，再选常数尾函数并还原出 $f$。核对原来两处读数。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 若第一个目标是 $w_1=i$，另一个目标为 $w_2=0$，为什么即使两个节点无限接近也不能满足条件？若将所有目标改成 $i$，求 Pick 矩阵和所有解。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 对 $(0,1/2,-1/2)\mapsto(0,1/8,1/8)$，算第一次约简后的二阶矩阵，确定原矩阵秩，构造一份 Schur 插值。

</div>
